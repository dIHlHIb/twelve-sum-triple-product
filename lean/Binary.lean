import Std

/- A coefficient z on grid e denotes z * 2^e. Addends use a common grid,
and multiplication adds the exponents. No limits on e. All discarded
bits are on the integer grid, so rounding never needs a finer grid. -/
namespace Binary

structure Dyad where
  z : Int
  e : Int
  deriving Repr

def align (a : Dyad) (e : Int) := a.z * 2^(a.e - e).toNat

def add (a b : Dyad) : Dyad :=
  let e := min a.e b.e
  ⟨align a e + align b e, e⟩

def mul (a b : Dyad) : Dyad := ⟨a.z * b.z, a.e + b.e⟩

abbrev Tie := Int → Int → Bool -- argument and lower quotient, true rounds up
def even : Tie := fun _ q => q % 2 == 1

def grid (tie : Tie) (d : Nat) (x : Int) : Int :=
  let q := x / d
  let r := x % d
  if 2*r > d ∨ (2*r = d ∧ tie x q) then d * (q+1) else d*q

-- Structural recursion makes the numerical examples kernel-reducible.
def logAux : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n ≥ 2 then logAux k (n/2) + 1 else 0

def lg (n : Nat) := logAux n n

theorem lg_eq (n : Nat) : lg n = n.log2 := by
  suffices ∀ k m, m ≤ k → logAux k m = m.log2 from this n n (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro m h
    have : m = 0 := by omega
    simp [this, logAux]
  | succ k ih =>
    intro m h
    rw [logAux, Nat.log2]
    split
    · rw [ih _ (by omega)]
    · rfl

theorem abs_two (n : Nat) : (2^n:Int).natAbs = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih]; rfl

def shift (p : Nat) (x : Int) := lg x.natAbs + 1 - p
def rnWith (tie : Tie) (p : Nat) (x : Int) := grid tie (2^shift p x) x
abbrev rn := rnWith even
def round (p : Nat) (a : Dyad) : Dyad := ⟨rn p a.z, a.e⟩
def Word (p : Nat) (x : Int) : Prop := rn p x = x
instance (p : Nat) (x : Int) : Decidable (Word p x) := inferInstanceAs (Decidable (_ = x))
def strong (p : Nat) (a b : Int) := rn p (a+b) = a
def weak (p : Nat) (a b : Int) :=
  if a = 0 then b = 0 else b.natAbs * 2^p ≤ 2^lg a.natAbs
instance (p : Nat) (a b : Int) : Decidable (strong p a b) :=
  inferInstanceAs (Decidable (rn p (a+b) = a))
instance (p : Nat) (a b : Int) : Decidable (weak p a b) := by unfold weak; infer_instance

theorem grid_err (t : Tie) {d : Nat} (hd : 0 < d) (x : Int) :
    2 * (x - grid t d x).natAbs ≤ d := by
  have h : (0:Int) < d := by omega
  have := Int.ediv_add_emod x d
  have := Int.emod_nonneg x (Int.ne_of_gt h)
  have := Int.emod_lt_of_pos x h
  unfold grid
  dsimp only
  split
  · rw [Int.mul_add, Int.mul_one]; omega
  · omega

theorem grid_dvd (t : Tie) (d : Nat) (x : Int) : (d:Int) ∣ grid t d x := by
  unfold grid
  dsimp only
  split <;> exact ⟨_, rfl⟩

theorem grid_exact (t : Tie) {d : Nat} (hd : 0 < d) {x : Int} (hx : (d:Int) ∣ x) :
    grid t d x = x := by
  unfold grid
  dsimp only
  rw [Int.emod_eq_zero_of_dvd hx, if_neg (by omega), Int.mul_ediv_cancel_of_dvd hx]

theorem rn_small (t : Tie) {p : Nat} {x : Int} (hx : x.natAbs < 2^p) :
    rnWith t p x = x := by
  by_cases hz : x.natAbs = 0
  · apply grid_exact _ (Nat.pow_pos (by decide))
    have : x = 0 := by omega
    rw [this]; exact Int.dvd_zero _
  · have := (Nat.log2_lt hz).2 hx
    have hs : shift p x = 0 := by unfold shift; rw [lg_eq]; omega
    unfold rnWith
    rw [hs, Nat.pow_zero]
    exact grid_exact _ (by decide) (by simp)

theorem shift_binade {p k : Nat} {x : Int} (h : 2^(p+k) ≤ x.natAbs)
    (u : x.natAbs < 2^(p+k+1)) : shift p x = k+1 := by
  have hn : x.natAbs ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h)
  have := (Nat.le_log2 hn).2 h
  have := (Nat.log2_lt hn).2 u
  unfold shift; rw [lg_eq]; omega

theorem shift_lt {p k : Nat} (hp : 0 < p) {x : Int} (h : x.natAbs < 2^(p+k)) :
    shift p x ≤ k := by
  unfold shift; rw [lg_eq]
  by_cases hn : x.natAbs = 0
  · rw [hn, Nat.log2_zero]; omega
  · have := (Nat.log2_lt hn).2 h; omega

theorem rn_edge (t : Tie) {p k : Nat} (hp : 0 < p) {x : Int}
    (h : x.natAbs = 2^(p+k)) : rnWith t p x = x := by
  have hs : shift p x = k+1 := by unfold shift; rw [lg_eq]; rw [h, Nat.log2_two_pow]; omega
  unfold rnWith; rw [hs]
  apply grid_exact _ (Nat.pow_pos (by decide))
  have dv := Nat.pow_dvd_pow 2 (show k+1 ≤ p+k by omega)
  rw [← h] at dv
  exact Int.natAbs_dvd_natAbs.mp dv

theorem cap (t : Tie) {p k : Nat} (hp : 0 < p) {x : Int} (hx : x.natAbs ≤ 2^(p+k)) :
    2 * (x - rnWith t p x).natAbs ≤ 2^k ∧ (rnWith t p x).natAbs ≤ 2^(p+k) := by
  rcases Nat.eq_or_lt_of_le hx with he | hl
  · rw [rn_edge t hp he, Int.sub_self]; simp [he]
  have hs := shift_lt hp hl
  have ed := grid_err t (Nat.pow_pos (n:=shift p x) (by decide : 0 < 2)) x
  have bd := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  refine ⟨Nat.le_trans ed bd, ?_⟩
  let d := 2^shift p x
  have hd : 0 < d := Nat.pow_pos (by decide)
  have dv : d ∣ 2^(p+k) := Nat.pow_dvd_pow 2 (by omega)
  have dr : d ∣ (rnWith t p x).natAbs := by
    obtain ⟨m,hm⟩ := grid_dvd t d x
    change d ∣ (grid t d x).natAbs
    rw [hm, Int.natAbs_mul, Int.natAbs_ofNat]; exact Nat.dvd_mul_right _ _
  apply Nat.le_of_not_lt; intro bad
  have hg := Nat.le_of_dvd (show 0 < (rnWith t p x).natAbs - 2^(p+k) by omega)
    (Nat.dvd_sub dr dv)
  change 2 * (x - rnWith t p x).natAbs ≤ d at ed
  omega

#print axioms cap
end Binary

namespace Binary
theorem rn_zero (p : Nat) : rn p 0 = 0 :=
  rn_small _ (Nat.pow_pos (by decide))

theorem grid_twice {d : Nat} (hd : 0 < d) (x : Int) :
    grid even (d*2) (x*2) = grid even d x * 2 := by
  have pos : (0:Int) < d := by omega
  have h := Int.ediv_add_emod x d
  have := Int.emod_nonneg x (Int.ne_of_gt pos)
  have := Int.emod_lt_of_pos x pos
  have eq := (Int.ediv_emod_unique (a:=x*2) (b:=(d:Int)*2) (q:=x/d) (r:=x%d*2)
    (by omega)).2 (by rw [Int.mul_right_comm (d:Int) 2]; omega)
  unfold grid even
  dsimp only
  rw [Int.ofNat_mul, Int.ofNat_two, eq.1, eq.2]
  have hh : (2 * (x % d * 2) > (d:Int) * 2 ∨ 2 * (x % d * 2) = (d:Int) * 2 ∧ (x/d % 2 == 1) = true) ↔
      (2 * (x % d) > (d:Int) ∨ 2 * (x % d) = (d:Int) ∧ (x/d % 2 == 1) = true) := by
    exact or_congr (by omega) (and_congr_left fun _ => by omega)
  simp only [hh]
  split <;> exact Int.mul_right_comm ..

/-- Changing to a grid twice as fine gives the same value. -/
theorem rn_twice {p : Nat} (hp : 0 < p) (x : Int) : rn p (x*2) = rn p x * 2 := by
  by_cases h : x.natAbs < 2^p
  · have hh : (x*2).natAbs < 2^(p+1) := by rw [Int.natAbs_mul, Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right h (by decide)
    have h1 := shift_lt hp hh
    rw [show rn p x = x from rn_small _ h]
    apply grid_exact _ (Nat.pow_pos (by decide))
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_ofNat, Int.natAbs_mul]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h1) (Nat.dvd_mul_left _ _)
  · have hp' : 0 < 2^p := Nat.pow_pos (by decide)
    have hn : x.natAbs ≠ 0 := by omega
    have hm := (Nat.le_log2 hn).2 (Nat.le_of_not_gt h)
    have he : (x*2).natAbs = x.natAbs * 2 := by rw [Int.natAbs_mul]; rfl
    have hn' : (x*2).natAbs ≠ 0 := by omega
    have hl := (Nat.le_log2 hn').2 (show 2^(x.natAbs.log2+1) ≤ (x*2).natAbs from
      by rw [Nat.pow_succ, he]; exact Nat.mul_le_mul_right 2 (Nat.log2_self_le hn))
    have hu := (Nat.log2_lt hn').2 (show (x*2).natAbs < 2^(x.natAbs.log2+1+1) from
      by rw [Nat.pow_succ _ (x.natAbs.log2+1), he]
         exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by decide))
    have hs : shift p (x*2) = shift p x + 1 := by unfold shift; simp only [lg_eq]; omega
    unfold rn rnWith
    rw [hs, Nat.pow_succ]
    apply grid_twice (Nat.pow_pos (by decide))

theorem rn_scale {p : Nat} (hp : 0 < p) (x : Int) (k : Nat) :
    rn p (x*2^k) = rn p x * 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, ← Int.mul_assoc, rn_twice hp, ih, Int.mul_assoc]

#print axioms rn_scale
end Binary
