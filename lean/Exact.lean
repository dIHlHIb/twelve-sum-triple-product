import Binary
namespace Binary

variable {p k : Nat} {x y z : Int}

abbrev OnGrid (k : Nat) (x : Int) := (↑(2^k : Nat) : Int) ∣ x

theorem grid_weaken {j : Nat} (h : OnGrid k x) (le : j ≤ k) : OnGrid j x :=
  Int.dvd_trans (b:=(↑(2^k:Nat):Int)) (Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 le)) h

theorem rounded_grid (p : Nat) (x : Int) : OnGrid (shift p x) (rn p x) :=
  grid_dvd _ _ _

theorem word_grid (h : Word p x) : OnGrid (shift p x) x := by
  have t := rounded_grid p x
  rw [show rn p x = x from h] at t; exact t

theorem grid_preserved (p : Nat) (h : OnGrid k x) : OnGrid k (rn p x) := by
  rcases Nat.le_total k (shift p x) with s|s
  · exact grid_weaken (rounded_grid p x) s
  · have e : rn p x = x := grid_exact _ (Nat.pow_pos (by decide)) (grid_weaken h s)
    rw [e]; exact h

theorem fits (hp : 0 < p) (d : OnGrid k x) (b : x.natAbs ≤ 2^(p+k)) :
    Word p x := by
  rcases Nat.eq_or_lt_of_le b with e|l
  · exact rn_edge _ hp e
  · exact grid_exact _ (Nat.pow_pos (by decide)) (grid_weaken d (shift_lt hp l))

theorem ceiling (p : Nat) (x : Int) : x.natAbs < 2^(p+shift p x) := by
  apply Nat.lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  unfold shift; rw [lg_eq]; omega

theorem idempotent (hp : 0 < p) (x : Int) : Word p (rn p x) :=
  fits hp (rounded_grid p x) (cap even hp (Nat.le_of_lt (ceiling p x))).2

theorem finer (p : Nat) (l : x.natAbs ≤ y.natAbs) : shift p x ≤ shift p y := by
  unfold shift; simp only [lg_eq]
  by_cases z : x.natAbs = 0
  · rw [z,Nat.log2_zero]; omega
  · have h := (Nat.le_log2 (show y.natAbs ≠ 0 by omega)).2 (Nat.le_trans (Nat.log2_self_le z) l)
    omega

theorem mesh (p : Nat) (x : Int) : 2*(x-rn p x).natAbs ≤ 2^shift p x :=
  grid_err _ (Nat.pow_pos (by decide)) _

theorem grid_sep (d : OnGrid k x) (e : x ≠ 0) : 2^k ≤ x.natAbs :=
  Nat.le_of_dvd (by omega) (Int.natAbs_dvd_natAbs.mpr d)

theorem nearest_on_grid (d : OnGrid (shift p x) y) :
    (x-rn p x).natAbs ≤ (x-y).natAbs := by
  by_cases e : rn p x - y = 0
  · omega
  have := grid_sep (Int.dvd_sub (rounded_grid p x) d) e
  have := mesh p x
  omega

theorem rn_upper (h : Word p y) (l : x.natAbs ≤ y.natAbs) :
    (rn p x).natAbs ≤ y.natAbs := by
  have dy := grid_weaken (word_grid h) (finer p l)
  have r := Int.natAbs_dvd_natAbs.mpr (rounded_grid p x)
  have q := Int.natAbs_dvd_natAbs.mpr dy
  apply Nat.le_of_not_lt; intro bad
  have := Nat.le_of_dvd (show 0 < (rn p x).natAbs - y.natAbs by omega) (Nat.dvd_sub r q)
  rw [Int.natAbs_ofNat] at this
  have := mesh p x
  omega

theorem rn_floor (hp : 0 < p) (h : x.natAbs ≠ 0) :
    2^x.natAbs.log2 ≤ (rn p x).natAbs := by
  have b := Nat.log2_self_le h
  have d := Nat.pow_dvd_pow 2 (show shift p x ≤ x.natAbs.log2 by unfold shift; rw [lg_eq]; omega)
  have e := Int.natAbs_dvd_natAbs.mpr (rounded_grid p x)
  rw [Int.natAbs_ofNat] at e
  apply Nat.le_of_not_lt; intro bad
  have := Nat.le_of_dvd (show 0 < 2^x.natAbs.log2-(rn p x).natAbs by omega) (Nat.dvd_sub d e)
  have := mesh p x
  omega

theorem rn_lower (hp : 0 < p) (h : Word p y) (l : y.natAbs ≤ x.natAbs) :
    y.natAbs ≤ (rn p x).natAbs := by
  by_cases z : x.natAbs = 0
  · omega
  have f := rn_floor hp z
  by_cases b : y.natAbs < 2^x.natAbs.log2
  · omega
  have q := (Nat.le_log2 (show y.natAbs ≠ 0 by
    have : 0 < 2^x.natAbs.log2 := Nat.pow_pos (by decide)
    omega)).2 (Nat.le_of_not_gt b)
  have t : shift p x ≤ shift p y := by unfold shift; simp only [lg_eq]; omega
  have r := Int.natAbs_dvd_natAbs.mpr (rounded_grid p x)
  have s := Int.natAbs_dvd_natAbs.mpr (grid_weaken (word_grid h) t)
  apply Nat.le_of_not_lt; intro bad
  have := Nat.le_of_dvd (show 0 < y.natAbs-(rn p x).natAbs by omega) (Nat.dvd_sub s r)
  rw [Int.natAbs_ofNat] at this
  have := mesh p x
  omega

theorem nearest_word (hp : 0 < p) (h : Word p y) (x : Int) :
    (x-rn p x).natAbs ≤ (x-y).natAbs := by
  by_cases z : x.natAbs = 0
  · rw [show x=0 by omega, rn_zero]; simp
  by_cases b : y.natAbs < 2^x.natAbs.log2
  · have hl := Nat.log2_self_le z
    have one : OnGrid (shift p x) (↑(2^x.natAbs.log2:Nat)) :=
      Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2
        (show shift p x ≤ x.natAbs.log2 by unfold shift; rw [lg_eq]; omega))
    have a := nearest_on_grid (x:=x) (p:=p) one
    have c := nearest_on_grid (x:=x) (p:=p) (Int.dvd_neg.mpr one)
    omega
  have q := (Nat.le_log2 (show y.natAbs ≠ 0 by
    have : 0 < 2^x.natAbs.log2 := Nat.pow_pos (by decide)
    omega)).2 (Nat.le_of_not_gt b)
  exact nearest_on_grid (grid_weaken (word_grid h) (by unfold shift; simp only [lg_eq]; omega))

#print axioms nearest_word
end Binary

namespace Binary
variable {p : Nat} {a b : Int}

theorem difference (hp : 0 < p) (ha : Word p a) (hb : Word p b)
    (l : (a-b).natAbs ≤ a.natAbs) (u : (a-b).natAbs ≤ b.natAbs) :
    Word p (a-b) :=
  fits hp (Int.dvd_sub (grid_weaken (word_grid ha) (finer p l))
    (grid_weaken (word_grid hb) (finer p u))) (Nat.le_of_lt (ceiling p _))

theorem residual (hp : 0 < p) (ha : Word p a) (hb : Word p b) :
    Word p (a+b-rn p (a+b)) := by
  have x := nearest_word hp ha (a+b)
  have y := nearest_word hp hb (a+b)
  rw [show a+b-a=b by omega] at x
  rw [show a+b-b=a by omega] at y
  have da := grid_weaken (word_grid ha) (finer p y)
  have db := grid_weaken (word_grid hb) (finer p x)
  have d := Int.dvd_add da db
  exact grid_exact _ (Nat.pow_pos (by decide)) (Int.dvd_sub d (grid_preserved p d))

theorem fast_diff (hp : 0 < p) (ha : Word p a) (hb : Word p b)
    (ord : b.natAbs ≤ a.natAbs) : Word p (a-rn p (a+b)) := by
  by_cases short : (a+b).natAbs ≤ b.natAbs
  · have d := Int.dvd_add (grid_weaken (word_grid ha) (finer p (Nat.le_trans short ord)))
      (grid_weaken (word_grid hb) (finer p short))
    have e : rn p (a+b) = a+b := grid_exact _ (Nat.pow_pos (by decide)) d
    rw [e,show a-(a+b)= -b by omega]
    exact grid_exact _ (Nat.pow_pos (by decide)) (by
      unfold shift; rw [Int.natAbs_neg]; exact Int.dvd_neg.mpr (word_grid hb))
  have m : Word p (a*2) := by unfold Word; rw [rn_twice hp, show rn p a = a from ha]
  have high := rn_upper m (x:=a+b) (by omega)
  have low := rn_lower hp ha (x:=(a+b)*2) (by omega)
  rw [rn_twice hp] at low
  have zero := nearest_word hp (show Word p 0 from rn_zero p) (a+b)
  have near := nearest_word hp ha (a+b)
  apply difference hp ha (idempotent hp _)
  · omega
  · omega

theorem fast_error (hp : 0 < p) (ha : Word p a) (hb : Word p b)
    (ord : b.natAbs ≤ a.natAbs) :
    rn p (rn p (a-rn p (a+b))+b) = a+b-rn p (a+b) := by
  rw [show rn p (a-rn p (a+b)) = a-rn p (a+b) from fast_diff hp ha hb ord,
    show a-rn p (a+b)+b=a+b-rn p (a+b) by omega]
  exact residual hp ha hb

#print axioms fast_error
end Binary
