import Bounds
import Exact
namespace Twelve
open Binary
variable {p k : Nat} {A X H V Y : Int}

-- Half a grid step beyond a power of two still rounds to it.
theorem edge_tie (hp : 8 ≤ p) (x : Int) (h : x.natAbs = 2^(p+k)+2^k) :
    (rn p x).natAbs = 2^(p+k) := by
  let n : Int := ↑(2^p:Nat)
  have high : 256 ≤ n := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have ed : 4 ∣ n := Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (show 2 ≤ p by omega))
  have b (a : Int) (e : a.natAbs = 2^p+1) : (rn p a).natAbs = 2^p := by
    unfold n at high ed
    have sh := shift_binade (x:=a) (p:=p) (k:=0) (by rw [Nat.add_zero]; omega)
      (by rw [Nat.add_zero,Nat.pow_succ]; omega)
    unfold rn rnWith
    rw [sh]
    change (if 2*(a%2)>2 ∨ (2*(a%2)=2 ∧ (a/2%2 == 1) = true)
      then (2:Int)*(a/2+1) else 2*(a/2)).natAbs = 2^p
    obtain ⟨m,hm⟩ := ed
    simp only [beq_iff_eq]
    split <;> omega
  have dv : OnGrid k x := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_ofNat,h]
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_refl _)
  obtain ⟨a,ha⟩ := dv
  rw [Int.mul_comm] at ha
  rw [ha,Int.natAbs_mul,Int.natAbs_ofNat,Nat.pow_add] at h
  have e : a.natAbs = 2^p+1 := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2) (n:=k))
    rw [Nat.add_mul,Nat.one_mul]; exact h
  have cast : (↑(2^k:Nat) : Int) = 2^k := by
    clear ha h
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ,Int.ofNat_mul,ih,Int.pow_succ]; rfl
  rw [ha,cast,rn_scale (by omega),Int.natAbs_mul,abs_two,b a e,Nat.pow_add]

theorem edge_cap (hp : 8 ≤ p) {x : Int} (h : x.natAbs ≤ 2^(p+k)+2^k) :
    (rn p x).natAbs ≤ 2^(p+k) := by
  rcases Nat.eq_or_lt_of_le h with e|e
  · exact Nat.le_of_eq (edge_tie hp x e)
  let m := 2^(p+k)
  have n : 256 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have j := Nat.mul_le_mul_right (2^k) n
  rw [← Nat.pow_add] at j
  by_cases l : x.natAbs ≤ 2^(p+k)
  · exact (cap even (by omega) l).2
  have sh := shift_binade (p:=p) (k:=k) (x:=x) (by omega) (by rw [Nat.pow_succ]; omega)
  have d := Int.natAbs_dvd_natAbs.mpr (rounded_grid p x)
  rw [sh,Int.natAbs_ofNat] at d
  have g := Nat.pow_dvd_pow 2 (show k+1 ≤ p+k by omega)
  have err := mesh p x
  rw [sh,Nat.pow_succ] at err
  apply Nat.le_of_not_lt; intro bad
  have u := Nat.le_of_dvd (show 0 < (rn p x).natAbs - 2^(p+k) by omega) (Nat.dvd_sub d g)
  rw [Nat.pow_succ] at u; omega

-- Project on the direction of the high-word move. H is the correction
-- before the first rounding and δ is the signed move, of magnitude 2^j.
theorem complement {j : Nat} (hp : 8 ≤ p) (δ : Int) (d : δ.natAbs = 2^j)
    (h : H.natAbs < 2^j) (s : (H-δ).natAbs + H.natAbs = 2^j)
    (v : V = rn p H) (b : 2^j ≤ 2*V.natAbs) (u : V.natAbs < 2^j)
    (y : Y = rn p (H-δ)) :
    2*Y.natAbs < 2^j ∨ (2*Y.natAbs = 2^j ∧ 2*V.natAbs = 2^j) := by
  by_cases l : j ≤ p
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) l
    rw [show rn p H = H from rn_small _ (by omega)] at v
    rw [show rn p (H-δ) = H-δ from rn_small _ (by omega)] at y
    omega
  let k := j-p-1
  have e : j=p+k+1 := by unfold k; omega
  rw [e,Nat.pow_succ] at d h s b u ⊢
  have er := (cap even (p:=p) (k:=k+1) (x:=H) (by omega)
    (by rw [← Nat.add_assoc,Nat.pow_succ]; omega)).1
  change 2*(H-rn p H).natAbs ≤ 2^(k+1) at er
  rw [← v,Nat.pow_succ] at er
  by_cases mid : V.natAbs = 2^(p+k)
  · have := edge_cap hp (k:=k) (x:=H-δ) (by omega)
    rw [← y] at this; omega
  have sh := shift_binade (p:=p) (k:=k) (x:=V) (by omega) (by rw [Nat.pow_succ]; omega)
  have w : Word p V := v.symm ▸ idempotent (by omega) H
  have dv := Int.natAbs_dvd_natAbs.mpr (word_grid w)
  rw [sh,Int.natAbs_ofNat] at dv
  have mg := Nat.pow_dvd_pow 2 (show k+1 ≤ p+k by omega)
  have gap := Nat.le_of_dvd (show 0 < V.natAbs-2^(p+k) by omega) (Nat.dvd_sub dv mg)
  rw [Nat.pow_succ] at gap
  let z : Int := ↑(2^(p+k):Nat) - ↑(2^k:Nat)
  have dz : OnGrid k z := Int.dvd_sub
    (Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (show k ≤ p+k by omega))) (Int.dvd_refl _)
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ p+k by omega)
  have wz := fits (p:=p) (by omega) dz (by unfold z; omega)
  have r := rn_upper wz (x:=H-δ) (by unfold z; omega)
  rw [← y] at r
  unfold z at r; have : 0 < 2^k := Nat.pow_pos (by decide)
  omega

#print axioms complement
end Twelve
