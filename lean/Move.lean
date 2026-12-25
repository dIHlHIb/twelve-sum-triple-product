import Midpoint
namespace Twelve
open Binary

variable {p : Nat} {A X b c H V Y : Int}

def Empty (p : Nat) (A X : Int) :=
  ∀ z : Int, Word p z → (A < z ∧ z < X) ∨ (X < z ∧ z < A) → False

private theorem gap_aux (hp : 0 < p) (wa : Word p A) (wx : Word p X)
    (order : A.natAbs ≤ X.natAbs) (ne : A ≠ X) :
    A.natAbs < (X-A).natAbs * 2^p ∧
    (Empty p A X → (X-A).natAbs = 2^shift p A) := by
  let g := 2^shift p A
  have d := word_grid wa
  have dv := Int.dvd_sub (grid_weaken (word_grid wx) (finer p order)) d
  have ge := grid_sep dv (by omega)
  have up := ceiling p A
  have t := Nat.mul_le_mul_right (2^p) ge
  rw [Nat.mul_comm _ (2^p),← Nat.pow_add] at t
  refine ⟨Nat.lt_of_lt_of_le up t, ?_⟩
  intro empty
  have step : g ≤ 2^(p+shift p A) - A.natAbs := by
    have m := Int.natAbs_dvd_natAbs.mpr d
    rw [Int.natAbs_ofNat] at m
    exact Nat.le_of_dvd (by omega)
      (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) m)
  have pos : 0 < g := Nat.pow_pos (by decide)
  change g ≤ _ at ge
  change _ = g
  apply Nat.le_antisymm _ ge
  apply Nat.le_of_not_lt
  intro bad
  by_cases l : A < X
  · apply empty (A+g)
    · exact fits hp (Int.dvd_add d (Int.dvd_refl _)) (by omega)
    · omega
  · apply empty (A-g)
    · exact fits hp (Int.dvd_sub d (Int.dvd_refl _)) (by omega)
    · omega

theorem gap (hp : 0 < p) (wa : Word p A) (wx : Word p X) (ne : A ≠ X) :
    A.natAbs ≤ (X-A).natAbs * 2^p + (X-A).natAbs ∧
    (Empty p A X → ∃ j : Nat, (X-A).natAbs = 2^j) := by
  rcases Nat.le_total A.natAbs X.natAbs with h|h
  · obtain ⟨l,e⟩ := gap_aux hp wa wx h ne
    exact ⟨by omega,fun f => ⟨_,e f⟩⟩
  · obtain ⟨l,e⟩ := gap_aux hp wx wa h (Ne.symm ne)
    have eq : (X-A).natAbs = (A-X).natAbs := by omega
    rw [eq]
    refine ⟨by omega,fun f => ⟨_,e ?_⟩⟩
    exact fun z hz t => f z hz t.symm

private theorem arithmetic {N a d b c w : Nat} (big : 256 ≤ N)
    (pos : 0 < d) (dist : a ≤ d*N+d)
    (l : b*N ≤ a+b) (m : c*N*10 ≤ a) (r : w*N ≤ b+c) :
    4*(c+w) < d := by
  have bn := Nat.mul_le_mul_left b big
  have cn := Nat.mul_le_mul_left c big
  have dn := Nat.mul_le_mul_left d big
  have goal : (4*(c+w))*N < d*N := by rw [Nat.mul_assoc,Nat.add_mul]; omega
  exact Nat.lt_of_mul_lt_mul_right goal

theorem perturb (hp : 8 ≤ p) (wa : Word p A) (hx : X = rn p (A+V))
    (ne : A ≠ X) (hb : strong p A b) (hc : c.natAbs*2^p*10 ≤ A.natAbs)
    (v : V = rn p (b+c)) :
    4*(c.natAbs+(b+c-V).natAbs) < (X-A).natAbs := by
  have hp' : 0 < p := by omega
  have wx : Word p X := by rw [hx]; exact idempotent hp' _
  refine arithmetic (b:=b.natAbs) (Nat.pow_le_pow_right (by decide : 0 < 2) hp) (by omega)
    (gap hp' wa wx ne).1 ?_ hc ?_
  · have t := relative p (A+b)
    rw [show rn p (A+b)=A from hb,show A+b-A=b by omega] at t
    exact Nat.le_trans t (Int.natAbs_add_le A b)
  · rw [v]; exact Nat.le_trans (relative p (b+c)) (Int.natAbs_add_le b c)

theorem noMiddle (hp : 0 < p) (hb : strong p A b) (hx : X = rn p (A+V))
    (small : 4*(V-b).natAbs < (X-A).natAbs) : Empty p A X := by
  intro z wz h
  have l := nearest_word hp wz (A+b)
  have r := nearest_word hp wz (A+V)
  rw [show rn p (A+b)=A from hb] at l
  rw [← hx] at r
  omega

private theorem sameSide (hp : 0 < p) (wa : Word p A) (hx : X = rn p (A+V))
    (hb : strong p A b) (small : 4*(c.natAbs+(b+c-V).natAbs) < (X-A).natAbs) :
    (b+c).natAbs < (X-A).natAbs ∧
    (b+c-(X-A)).natAbs+(b+c).natAbs=(X-A).natAbs ∧
    (X-A).natAbs ≤ 2*V.natAbs ∧ V.natAbs < (X-A).natAbs := by
  have wx : Word p X := by rw [hx]; exact idempotent hp _
  have l := nearest_word hp wx (A+b)
  have r := nearest_word hp wa (A+V)
  rw [show rn p (A+b)=A from hb] at l
  rw [← hx] at r
  omega

#print axioms gap
#print axioms noMiddle
end Twelve

namespace Twelve
open Binary
variable {p : Nat} {A X V H Y : Int}

theorem noReturn (hp : 0 < p) (hx : X = rn p (A+V)) (empty : Empty p A X)
    (d : H.natAbs < (X-A).natAbs) (y : Y = rn p (H-(X-A)))
    (t : 2*Y.natAbs < (X-A).natAbs ∨
      (2*Y.natAbs = (X-A).natAbs ∧ 2*V.natAbs = (X-A).natAbs))
    (dir : (A+V-X).natAbs ≤ V.natAbs) : strong p X Y := by
  have wx : Word p X := by rw [hx]; exact idempotent hp _
  have s := nearest_word hp (show Word p 0 from rn_zero p) (H-(X-A))
  rw [← y,Int.sub_zero] at s
  have sign : (A < X ∧ Y ≤ 0) ∨ (X < A ∧ 0 ≤ Y) := by omega
  clear s
  unfold strong
  rcases t with l|e
  · have n := nearest_word hp wx (X+Y)
    by_cases h : rn p (X+Y) = X
    · exact h
    exfalso
    apply empty _ (idempotent hp (X+Y))
    omega
  · rw [show X+Y = A+V by omega]; exact hx.symm

/-- Section 3, high adjacency. The proof allows a correction of 0.1u|A|. -/
theorem high_pair (hp : 8 ≤ p) (A b c : Int) (wa : Word p A)
    (hb : strong p A b) (hc : c.natAbs*2^p*10 ≤ A.natAbs) :
    let V := rn p (b+c)
    let W := b+c-V
    let X := rn p (A+V)
    let r := A+V-X
    strong p X (rn p (r+W)) := by
  let V := rn p (b+c)
  let X := rn p (A+V)
  have v : V = rn p (b+c) := rfl
  have hx : X = rn p (A+V) := rfl
  have hp' : 0 < p := by omega
  change strong p X (rn p (A+V-X+(b+c-V)))
  by_cases ne : A = X
  · rw [show A+V-X+(b+c-V) = b+c by omega,← v,← ne]
    exact hx.symm.trans ne.symm
  have small := perturb hp wa hx ne hb hc v
  have empty := noMiddle hp' hb hx (by omega)
  obtain ⟨j,d⟩ := (gap hp' wa (show Word p X from idempotent hp' _) ne).2 empty
  obtain ⟨l,s,t,u⟩ := sameSide hp' wa hx hb small
  rw [d] at l s t u
  have r := nearest_word hp' wa (A+V)
  rw [← hx, show A+V-A=V by omega] at r
  apply noReturn (H:=b+c) hp' hx empty (by rw [d]; exact l) _ _ r
  · rw [show A+V-X+(b+c-V) = b+c-(X-A) by omega]
  · rw [d]
    exact complement hp _ d l s v t u (by rw [show A+V-X+(b+c-V) = b+c-(X-A) by omega])

#print axioms high_pair
end Twelve
