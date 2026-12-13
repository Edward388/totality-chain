/-
  lang/DivTestK — a decidable test for divisibility by an integer in the layer ℤ[y]/(g) (LGL P2d-0, T4, K7c,
  MG9d-3c-3a, toward choosing the roots of the layer polynomial in Tower.galois without any choice principle).
  For m and z in ℤ[y]/(g) let dvK m z test every coefficient of the reduced representative of z modulo m + 2
  (lang/LayerM.allT). Then
      dvK m z = true   ⇒  z = ι(m + 2) a for some a                                              (dvK_true)
      z = ι(m + 2) a   ⇒  dvK m z = true                                                         (dvK_of)
  so dvK m z = false excludes every such a (dvK_false). The test decides z ∈ (m + 2) ℤ[y]/(g), in particular
  z ∈ ℓ^K ℤ[y]/(g) for m + 2 = ℓ^K.
    dvK, dvK_true, coef_val, dvK_of, dvK_false
  Lean 4 core plus lang/LayerU, lang/TPowNot; proofs by hand, no axioms.
-/
import lang.LayerU
import lang.TPowNot

namespace DivTestK

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot58 (scal coef_scal)
open Found.Mot60 (mk polRing mk_val mk_eq ext_mk)
open HenselDeg (mk_scal)
open PolQuotZ (QT qRing qred red)
open AdjRootZ (iota qred_mul)
open LocDich (intZT)

/-- the test: every coefficient of z is ≡ 0 modulo m + 2. -/
def dvK (m : Nat) (g : List Int) (z : QT intR intZT g) : Bool := LayerM.allT m z.1.1

/-- **passing the test gives a multiple of m + 2.** -/
theorem dvK_true (m : Nat) (g : List Int) (z : QT intR intZT g) (h : dvK m g z = true) :
    Exists fun a : QT intR intZT g => z = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (m + 1 + 1))) a := by
  obtain ⟨w, hw⟩ := LayerM.all_lift m _ h
  have hm : z.1 = (polRing intR intZT).mul (mk intR intZT [Int.ofNat (m + 1 + 1)]) (mk intR intZT w) := by
    rw [← mk_scal intR intZT (Int.ofNat (m + 1 + 1)) w]
    exact (mk_val intR intZT z.1).symm.trans (mk_eq intR intZT _ _ hw)
  exact ⟨qred intR intZT g (mk intR intZT w),
    (RootSeqLayer.qred_val g z).symm.trans ((congrArg (qred intR intZT g) hm).trans (qred_mul intR intZT g _ _))⟩

/-- the coefficients of ι(c) a are c times those of a. -/
theorem coef_val (g : List Int) (c : Int) (a : QT intR intZT g) (i : Nat) :
    coef intR ((qRing intR intZT g).mul ((iota intR intZT g).f c) a).1.1 i = intR.mul c (coef intR a.1.1 i) := by
  rw [ScalarQ.mul_iota]
  show coef intR (red intR intZT g (mk intR intZT (scal intR c a.1.1))).1 i = _
  rw [ScalarQ.red_scal, ext_mk intR intZT _ i, coef_scal]

/-- **a multiple of m + 2 passes the test.** -/
theorem dvK_of (m : Nat) (g : List Int) (a : QT intR intZT g) :
    dvK m g ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (m + 1 + 1))) a) = true :=
  LayerU.allT_of m _ (fun i => by
    rw [coef_val]
    exact IrrEx.red_of_dvd m _ _ rfl)

/-- **failing the test excludes every multiple of m + 2.** -/
theorem dvK_false (m : Nat) (g : List Int) (z : QT intR intZT g) (h : dvK m g z = false) (a : QT intR intZT g)
    (ha : z = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (m + 1 + 1))) a) : False := by
  rw [ha, dvK_of] at h
  exact Bool.noConfusion h

end DivTestK

#print axioms DivTestK.dvK
#print axioms DivTestK.dvK_true
#print axioms DivTestK.coef_val
#print axioms DivTestK.dvK_of
#print axioms DivTestK.dvK_false
