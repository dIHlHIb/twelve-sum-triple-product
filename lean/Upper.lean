import Move
import Twelve
open Binary
namespace Twelve

private theorem lastThree {p : Nat} (hp : 8 ≤ p) (A b c : Int)
    (wa : Word p A) (wb : Word p b) (wc : Word p c)
    (u : strong p A b) (h : c.natAbs*2^p*10 ≤ A.natAbs) :
    let (v,w) := S p b c
    let (X,r) := S p A v
    let (Y,Z) := S p r w
    Word p X ∧ Word p Y ∧ Word p Z ∧ strong p X Y ∧ strong p Y Z := by
  have pos : 0 < p := by omega
  have vw := idempotent pos (b+c)
  have ww := residual pos wb wc
  have wr := residual pos wa vw
  refine ⟨idempotent pos _,idempotent pos _,residual pos wr ww,high_pair hp A b c wa u h,?_⟩
  simp only [S, strong]
  rw [Int.add_comm (rn p _) (_-_), Int.sub_add_cancel]

private theorem correction {p : Nat} (hp : 8 ≤ p) (a B z : Int)
    (hb : Bound p a.natAbs 1 B 305) (hz : Bound p a.natAbs 2 z 1020) :
    z.natAbs*2^p*10 ≤ (rn p (rn p a+B)).natAbs := by
  have ha : Bound p a.natAbs 0 a 100 := by simp [Bound,Nat.mul_comm]
  have e := ha.err.lower hp (b:=1) (by decide)
  have bb := hb.lower (k:=0) hp (b:=2) (by decide)
  have t := ((ha.rnd hp (b:=101) (by decide)).add bb).err.lower hp (b:=1) (by decide)
  have c := hz.lower (k:=1) hp (b:=4) (by decide)
  simp only [Bound,Nat.mul_zero,Nat.mul_one,Nat.one_mul,Nat.pow_zero] at e bb t c
  omega

theorem adjacent {p : Nat} (hp : 8 ≤ p) (a b c d e f : Int)
    (hb : Bound p a.natAbs 1 b 100) (hc : Bound p a.natAbs 1 c 100)
    (hd : Bound p a.natAbs 2 d 100) (he : Bound p a.natAbs 2 e 100)
    (hf : Bound p a.natAbs 2 f 100) :
    let R := circuit p a b c d e f
    Word p R.1 ∧ Word p R.2.1 ∧ Word p R.2.2 ∧
      strong p R.1 R.2.1 ∧ strong p R.2.1 R.2.2 := by
  have ha : Bound p a.natAbs 0 a 100 := by simp [Bound,Nat.mul_comm]
  have C := (hb.rnd hp (b:=101) (by decide)).add (hc.rnd hp (b:=101) (by decide))
  have E := hb.err.add hc.err
  have G := (hd.rnd hp (b:=101) (by decide)).add (he.rnd hp (b:=101) (by decide))
  have B := ha.err.add (C.rnd hp (b:=203) (by decide))
  have J := (G.rnd hp (b:=203) (by decide)).add (hf.rnd hp (b:=101) (by decide))
  have K := B.err.add C.err
  have L := (E.rnd hp (b:=201) (by decide)).add (J.rnd hp (b:=306) (by decide))
  have z := (K.rnd hp (b:=507) (by decide)).add (L.rnd hp (b:=509) (by decide))
  have bb := B.rnd hp (b:=305) (by decide)
  have zz := z.rnd hp (b:=1020) (by decide)
  have pos : 0 < p := by omega
  have h := correction hp a _ _ bb zz
  apply lastThree hp _ _ _ (idempotent pos _) (residual pos (idempotent pos _) (idempotent pos _))
    (idempotent pos _) _ h
  unfold strong
  generalize rn p a + _ = t
  rw [show rn p t+(t-rn p t)=t by omega]

theorem construction {p : Nat} (hp : 8 ≤ p) (x y : Triple)
    (x₁ : weak p x.1 x.2.1) (x₂ : weak p x.2.1 x.2.2)
    (y₁ : weak p y.1 y.2.1) (y₂ : weak p y.2.1 y.2.2) :
    let T := total x * total y
    let R := (circuit p (x.1*y.1) (x.1*y.2.1) (x.2.1*y.1)
      (x.1*y.2.2) (x.2.2*y.1) (x.2.1*y.2.1))
    (total R-T).natAbs * 2^(p*3) ≤ 36*T.natAbs ∧
    Word p R.1 ∧ Word p R.2.1 ∧ Word p R.2.2 ∧
    strong p R.1 R.2.1 ∧ strong p R.2.1 R.2.2 := by
  have X := small_self p x.1
  have Y := small_self p y.1
  have U := X.tail x₁
  have V := Y.tail y₁
  have W := U.tail x₂
  have Z := V.tail y₂
  have b := X.prod V
  have c := U.prod Y
  have d := X.prod Z
  have e := W.prod Y
  have f := U.prod V
  exact ⟨coefficient36 hp x y x₁ x₂ y₁ y₂, adjacent hp _ _ _ _ _ _ b c d e f⟩

#print axioms adjacent
#print axioms construction
end Twelve
