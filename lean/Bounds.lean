import Binary
open Binary
namespace Twelve

theorem relative (p : Nat) (x : Int) :
    (x-rn p x).natAbs * 2^p ≤ x.natAbs := by
  by_cases s : x.natAbs < 2^p
  · rw [show rn p x = x from rn_small _ s]; simp
  have pos := Nat.pow_pos (n:=p) (by decide : 0 < 2)
  have hn : x.natAbs ≠ 0 := by omega
  have le := (Nat.le_log2 hn).2 (Nat.le_of_not_gt s)
  have g := grid_err even (Nat.pow_pos (n:=shift p x) (by decide : 0 < 2)) x
  change 2*(x-rn p x).natAbs ≤ 2^shift p x at g
  have h := Nat.mul_le_mul_right (2^p) g
  rw [Nat.mul_assoc, ← Nat.pow_add, show shift p x+p=x.natAbs.log2+1 by
    unfold shift; rw [lg_eq]; omega, Nat.pow_succ] at h
  have := Nat.log2_self_le hn; omega

-- Hundredths of M*u^k, no division or rounding in the bounds.
def Bound (p M k : Nat) (x : Int) (b : Nat) :=
  x.natAbs * 2^(p*k) * 100 ≤ b*M

namespace Bound
variable {p M k a b c : Nat} {x y : Int}

theorem add (h : Bound p M k x a) (i : Bound p M k y b) :
    Bound p M k (x+y) (a+b) := by
  unfold Bound at *
  have t := Nat.mul_le_mul_right 100 (Nat.mul_le_mul_right (2^(p*k)) (Int.natAbs_add_le x y))
  simp only [Nat.add_mul] at t ⊢
  exact Nat.le_trans t (Nat.add_le_add h i)

theorem widen (h : Bound p M k x a) (le : a ≤ b) : Bound p M k x b :=
  Nat.le_trans h (Nat.mul_le_mul_right M le)

theorem err (h : Bound p M k x a) : Bound p M (k+1) (x-rn p x) a := by
  unfold Bound at *
  rw [Nat.mul_succ p k, Nat.pow_add, Nat.mul_comm (2^(p*k)), ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right 100 (Nat.mul_le_mul_right _ (relative p x))) h

theorem lower (h : Bound p M (k+1) x a) (hp : 8 ≤ p) (le : a ≤ 256*b) :
    Bound p M k x b := by
  unfold Bound at *
  rw [Nat.mul_succ p k, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm _ _ 100] at h
  have big : 256 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have f := Nat.le_trans (Nat.mul_le_mul_left _ big) (Nat.le_trans h (Nat.mul_le_mul_right M le))
  rw [Nat.mul_assoc 256] at f; omega

theorem rnd (h : Bound p M k x a) (hp : 8 ≤ p) (le : 257*a ≤ 256*b) :
    Bound p M k (rn p x) b := by
  have g := h.err
  unfold Bound at *
  rw [Nat.mul_succ p k, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm _ _ 100] at g
  have big : 256 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have r := Nat.le_trans (Nat.mul_le_mul_left _ big) g
  have t := Nat.mul_le_mul_right 100 (Nat.mul_le_mul_right (2^(p*k)) (Int.natAbs_sub_le x (x-rn p x)))
  rw [show x-(x-rn p x)=rn p x by omega,Nat.add_mul,Nat.add_mul] at t
  have f := Nat.mul_le_mul_right M le
  rw [Nat.mul_assoc 257, Nat.mul_assoc 256] at f
  omega
end Bound

def small (p k : Nat) (x x₀ : Int) := x.natAbs*2^(p*k) ≤ x₀.natAbs

theorem small_self (p : Nat) (x : Int) : small p 0 x x := by simp [small]

theorem small.tail {p k : Nat} {x y a : Int} (h : small p k x a) (w : weak p x y) :
    small p (k+1) y a := by
  have t : y.natAbs*2^p ≤ x.natAbs := by
    unfold weak at w
    split at w
    · simp [w]
    · rw [lg_eq] at w; exact Nat.le_trans w (Nat.log2_self_le (by omega))
  unfold small
  rw [Nat.mul_succ p k, Nat.pow_add, Nat.mul_comm (2^(p*k)), ← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ t) h

theorem small.prod {p i j : Nat} {x y a b : Int} (h : small p i x a) (g : small p j y b) :
    Bound p (a*b).natAbs (i+j) (x*y) 100 := by
  unfold Bound
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.mul_add, Nat.pow_add, Nat.mul_comm 100,
    Nat.mul_mul_mul_comm x.natAbs y.natAbs]
  exact Nat.mul_le_mul_right 100 (Nat.mul_le_mul h g)

#print axioms relative
#print axioms Bound.rnd
end Twelve
