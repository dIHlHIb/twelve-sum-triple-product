import Bounds
open Binary
namespace Twelve

abbrev Triple := Int × Int × Int
def total (r : Triple) := r.1+r.2.1+r.2.2
def S (p : Nat) (a b : Int) := (rn p (a+b),a+b-rn p (a+b))

-- Section 2 in layer order. Each argument is an exact product.
def circuit (p : Nat) (a b c d e f : Int) : Triple :=
  let p₀₀ := rn p a
  let e₀₀ := a-p₀₀
  let p₀₁ := rn p b
  let p₁₀ := rn p c
  let (C,D) := S p p₀₁ p₁₀
  let E := rn p ((b-p₀₁)+(c-p₁₀))
  let G := rn p (rn p d+rn p e)
  let (B,F) := S p e₀₀ C
  let J := rn p (G+rn p f)
  let (A,l) := S p p₀₀ B
  let K := rn p (F+D)
  let L := rn p (E+J)
  let z := rn p (K+L)
  let (v,w) := S p l z
  let (X,r) := S p A v
  let (Y,Z) := S p r w
  (X,Y,Z)

theorem discarded {p : Nat} (hp : 8 ≤ p) (a b c d e f : Int)
    (hb : Bound p a.natAbs 1 b 100) (hc : Bound p a.natAbs 1 c 100)
    (hd : Bound p a.natAbs 2 d 100) (he : Bound p a.natAbs 2 e 100)
    (hf : Bound p a.natAbs 2 f 100) :
    Bound p a.natAbs 3 (a+b+c+d+e+f-total (circuit p a b c d e f)) 3034 := by
  have ha : Bound p a.natAbs 0 a 100 := by simp [Bound,Nat.mul_comm]
  have C := (hb.rnd hp (b:=101) (by decide)).add (hc.rnd hp (b:=101) (by decide))
  have E := hb.err.add hc.err
  have G := (hd.rnd hp (b:=101) (by decide)).add (he.rnd hp (b:=101) (by decide))
  have B := ha.err.add (C.rnd hp (b:=203) (by decide))
  have J := (G.rnd hp (b:=203) (by decide)).add (hf.rnd hp (b:=101) (by decide))
  have K := B.err.add C.err
  have L := (E.rnd hp (b:=201) (by decide)).add (J.rnd hp (b:=306) (by decide))
  have z := (K.rnd hp (b:=507) (by decide)).add (L.rnd hp (b:=509) (by decide))
  have q := (((((((hd.err.add he.err).add hf.err).add E.err).add G.err).add J.err).add K.err).add L.err).add z.err
  apply Bound.widen (a:=3034) _ (Nat.le_refl _)
  apply Eq.mp _ q
  congr 1
  simp only [total,circuit,S]
  omega

private theorem denominator {p M : Nat} {a T R : Int} (hp : 8 ≤ p) (m : M=a.natAbs)
    (tail : Bound p M 1 (T-a) 206) (err : Bound p M 3 (T-R) 3235) :
    (R-T).natAbs * 2^(p*3) ≤ 36*T.natAbs := by
  have h := tail.lower (k:=0) hp (b:=1) (by decide)
  simp only [Bound,Nat.mul_zero,Nat.pow_zero,Nat.mul_one,Nat.one_mul] at h
  unfold Bound at err
  have abs : (R-T).natAbs = (T-R).natAbs := by omega
  rw [abs]
  have l := Int.natAbs_sub_le T (T-a)
  rw [show T-(T-a)=a by omega] at l
  omega

theorem coefficient36 {p : Nat} (hp : 8 ≤ p) (x y : Triple)
    (x₁ : weak p x.1 x.2.1) (x₂ : weak p x.2.1 x.2.2)
    (y₁ : weak p y.1 y.2.1) (y₂ : weak p y.2.1 y.2.2) :
    let T := total x * total y
    let R := total (circuit p (x.1*y.1) (x.1*y.2.1) (x.2.1*y.1)
      (x.1*y.2.2) (x.2.2*y.1) (x.2.1*y.2.1))
    (R-T).natAbs * 2^(p*3) ≤ 36*T.natAbs := by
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
  have g := U.prod Z
  have h := W.prod V
  have i := W.prod Z
  have j := i.lower (k:=3) hp (b:=1) (by decide)
  have t : total x * total y = x.1*y.1 + x.1*y.2.1 + x.2.1*y.1 +
      x.1*y.2.2 + x.2.2*y.1 + x.2.1*y.2.1 + x.2.1*y.2.2 + x.2.2*y.2.1 + x.2.2*y.2.2 := by
    simp only [total,Int.add_mul,Int.mul_add]; omega
  apply denominator (a:=x.1*y.1) hp rfl
  · have l := (b.add c).add (d.lower (k:=1) hp (b:=1) (by decide))
    have m := (l.add (e.lower (k:=1) hp (b:=1) (by decide))).add (f.lower (k:=1) hp (b:=1) (by decide))
    have s := ((g.add h).add j).lower (k:=2) hp (b:=1) (by decide)
    have q := (m.add (s.lower (k:=1) hp (b:=1) (by decide))).widen (b:=206) (by decide)
    apply Eq.mp _ q
    congr 1
    omega
  · have a := discarded hp _ _ _ _ _ _ b c d e f
    have q := ((a.add g).add h).add j
    apply Eq.mp _ q
    congr 1
    omega

#print axioms discarded
#print axioms coefficient36
end Twelve

namespace Twelve
-- All eight version 1.1 paired probes, decoded in units 2^-212.
def paired : List (Triple × Triple) := [
  ((8298546711903981988604821130403836392281205593229811081432530944,557623143128598082063384563435575259256126963712,-28869691746381066210653310550016), (9771938014127586584582762013003643698912546588239954582247047168,578800184019341790498851691247420466185346482176,35569052881516870753029623644160)),
  ((10493087836834457439249728460845311653623705306316313395573293056,-565869058809333188701896268261767844621707116544,-34271920769591389394577569873920), (10947456721867764431902366085804799399220715272872257416259960832,-430513558070072428391804061479527548482610003968,21625464059119854556128395395072)),
  ((12850998243047506230797748097293150552515471765286924111489007616,-630369777569543910129968151076114692002673590272,24597762020546547585443805790208), (11714004683810551741115593974657341452200645044669234608544415744,456358144285537150072239053431326535763678461952,-29440094826482748360416265502720)),
  ((6593658283260011552941726325088902917331618292791196343613784064,-545535996970281021078755204419026247635477463040,31521784122341819214601539026944), (12480847551699137539061403349257542693133073310317017122331426816,-635046262418211371525605966483982731463131922432,-31375962789783543211655031685120)),
  ((11636712892335740731341516184281140466119058604725524169932931072,717712084831338346480245746878483212135703773184,-89463073180280706757302419456), (11124055086020210297015424803488615661969095505240105250375860224,671160781241919154323127776885029761612538445824,10411546015264723435095737761792)),
  ((7592682080642952990570370909255536113763437678807850845726572544,600360453148489172944689060027871779999256150016,8895659996562401251159923752960), (10676201297718353184381285283106872038966312296906373791085494272,573264228075052229867028044766051659352503222272,-30515643724485775697982972231680)),
  ((8666183036699698820143923110839605666268715024469688879637594112,-564128728048397443817299631232685757355052236800,-14775373406184847034772132724736), (6799725308158898036384254696507965029317182265833206490834403328,113927670873830290491859986089471715685395595264,-4510133382950192823118508064768)),
  ((11135635855168998471585240596868088820597477833578654067253575680,-591489449070073179731266379362501829941146943488,-38911241640162817225674698260480), (12154525041960813779498417448654525237601410798139105137330749440,-682793575226132844313971266957671550854077874176,-33853781012613914573163324243968))]

def good (x : Triple) := decide (Word 53 x.1 ∧ Word 53 x.2.1 ∧ Word 53 x.2.2 ∧
  strong 53 x.1 x.2.1 ∧ strong 53 x.2.1 x.2.2)
def testPair (row : Triple × Triple) :=
  let (x,y) := row
  let z := circuit 53 (x.1*y.1) (x.1*y.2.1) (x.2.1*y.1) (x.1*y.2.2) (x.2.2*y.1) (x.2.1*y.2.1)
  let t := total x * total y
  good x && good y && good z && decide ((total z-t).natAbs * 2^159 ≤ 36*t.natAbs)
#eval paired.map testPair
theorem controls : paired.all testPair := by decide +kernel
#print axioms controls
end Twelve
