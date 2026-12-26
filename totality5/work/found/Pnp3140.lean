/-
  T330 piece 3140. found/Pnp3140 -- chain 3, step C3-7 s4 (TLA9f-16e, route R2): the seed field's sum, one, zero,
  powers and Frobenius trace on value lists. In PolQuot.qRing over znR q the sum is red (pAdd a b), one is red (pOne)
  and zero is red (pZero). On value lists these are qaddN (the sum taken as mapMd (q + 1) of the ragged sum addRS, which
  is addLN on reduced lists, so no reducedness is needed later), qoneN and qzeroN (vl_qadd, vl_qone, vl_qzero). Hence
  powers pw a n are powN from qoneN (vl_pw), and the trace trc c E of LibASFrob (trc c 0 = 0, trc c (e+1) =
  c + (trc c e)^p) is trcN (vl_trc).
    * addMN, qaddN, qoneN, qzeroN, trcN, red_vl, vl_qadd, vl_qone, vl_qzero, vl_pw, vl_trc.
  CIC dependence: none.
-/
import found.Pnp3138
import lib.ASFrob
namespace Found.Pnp3140
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp3116 (vl divN)
open Found.Pnp3055 (mapMd)
open Found.Pnp3132 (addLN trimN qmulN vl_addR vl_trim vl_red vl_qmul)
open Found.Pnp3134 (addRS Red mapMd_addRS)
open Found.Pnp3138 (powN)

/-- the sum on values: mapMd of the ragged sum. -/
def addMN (q : Nat) (a b : List Nat) : List Nat := mapMd (q + 1) (addRS a b)

/-- the seed field sum on values. -/
def qaddN (q : Nat) (g a b : List Nat) : List Nat := trimN (divN q g (trimN (addMN q a b))).2

/-- the seed field one on values. -/
def qoneN (q : Nat) (g : List Nat) : List Nat := trimN (divN q g (trimN [md (q + 1) 1])).2

/-- the seed field zero on values. -/
def qzeroN (q : Nat) (g : List Nat) : List Nat := trimN (divN q g []).2

/-- the trace on values: 0, and c + t^p. -/
def trcN (q : Nat) (g c : List Nat) : Nat -> List Nat
  | 0 => qzeroN q g
  | e + 1 => qaddN q g c (powN q g (trcN q g c e) (qoneN q g) (q + 1))

theorem red_vl (q : Nat) : forall l : List (ZN q), Red (q + 1) (vl q l)
  | [] => True.intro
  | a :: l => And.intro a.property (red_vl q l)

theorem vl_qadd (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (a b : PolQuot.QT (znR q) F h) :
    vl q ((PolQuot.qRing (znR q) F h).add a b).1.1 = qaddN q (vl q h) (vl q a.1.1) (vl q b.1.1) := by
  show vl q (PolQuot.red (znR q) F h (Found.Mot60.pAdd (znR q) F.Z a.1 b.1)).1 = _
  rw [vl_red]
  show trimN (divN q (vl q h) (vl q (Found.Mot57.trim F.Z.isZ (Found.Mot58.addR (znR q) a.1.1 b.1.1)))).2 = _
  rw [vl_trim, vl_addR]
  unfold qaddN addMN
  rw [mapMd_addRS q _ _ (red_vl q a.1.1) (red_vl q b.1.1)]

theorem vl_qone (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) :
    vl q (PolQuot.qRing (znR q) F h).one.1.1 = qoneN q (vl q h) := by
  show vl q (PolQuot.red (znR q) F h (Found.Mot60.pOne (znR q) F.Z)).1 = _
  rw [vl_red]
  show trimN (divN q (vl q h) (vl q (Found.Mot57.trim F.Z.isZ [(znR q).one]))).2 = _
  rw [vl_trim]
  rfl

theorem vl_qzero (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) :
    vl q (PolQuot.qRing (znR q) F h).zero.1.1 = qzeroN q (vl q h) := by
  show vl q (PolQuot.red (znR q) F h (Found.Mot60.pZero (znR q) F.Z)).1 = _
  rw [vl_red]
  rfl

theorem vl_pw (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (a : PolQuot.QT (znR q) F h) :
    forall n : Nat, vl q (pw (PolQuot.qRing (znR q) F h) a n).1.1 = powN q (vl q h) (vl q a.1.1) (qoneN q (vl q h)) n
  | 0 => vl_qone q F h
  | n + 1 => by
    show vl q ((PolQuot.qRing (znR q) F h).mul (pw (PolQuot.qRing (znR q) F h) a n) a).1.1 = _
    rw [vl_qmul, vl_pw q F h a n]
    rfl

/-- **the trace of the seed field on values.** -/
theorem vl_trc (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (c : PolQuot.QT (znR q) F h) :
    forall E : Nat, vl q (LibASFrob.trc (PolQuot.qRing (znR q) F h) q c E).1.1 = trcN q (vl q h) (vl q c.1.1) E
  | 0 => vl_qzero q F h
  | e + 1 => by
    show vl q ((PolQuot.qRing (znR q) F h).add c
      (pw (PolQuot.qRing (znR q) F h) (LibASFrob.trc (PolQuot.qRing (znR q) F h) q c e) (q + 1))).1.1 = _
    rw [vl_qadd, vl_pw, vl_trc q F h c e]
    rfl

end Found.Pnp3140

#print axioms Found.Pnp3140.red_vl
#print axioms Found.Pnp3140.vl_qadd
#print axioms Found.Pnp3140.vl_qone
#print axioms Found.Pnp3140.vl_qzero
#print axioms Found.Pnp3140.vl_pw
#print axioms Found.Pnp3140.vl_trc
