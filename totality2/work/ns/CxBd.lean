/-
  ns/CxBd.lean — T37 goal G795cnB-S1 (componentwise bounds for the Galerkin algebra): CBd c L says that the real and
  imaginary parts of c lie in [-L, L], VBd v L the same for the three components of v. Sums add the bounds, complex
  products multiply them with a factor 2, scalars multiply them, and k . v is bounded by (|k1| + |k2| + |k3|) L.
  These are the l^1 (Wiener-type) estimates of the small-data route G795cnB-S, where every bound is a sum of
  products and no square root is needed.
    bd_neg, CBd, VBd                     definitions and negation
    cbd_add, cbd_mul, cbd_sc, cbd_mono   complex numbers
    vbd_add, vbd_sc, vbd_cm              vectors
    bd_qI, cbd_kdot                      the dot product with a lattice vector
  Lean 4 core plus ns/BdLip, ns/CrossBasis, ns/RatArch. Proofs by hand.
-/
import ns.BdLip
import ns.CrossBasis
import ns.RatArch

namespace CxBd
open LibRat LibRing GalerkinQ BdLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

theorem bd_neg (x L : Q) (h : Bd x L) : Bd (N x) L :=
  ⟨nn_eq _ (A L x) (by lib_ring) h.2, h.1⟩

/-- The real and imaginary parts of c lie in [-L, L]. -/
def CBd (c : Cx) (L : Q) : Prop := Bd c.re L ∧ Bd c.im L

/-- The three components of v satisfy CBd with L. -/
def VBd (v : V) (L : Q) : Prop := CBd v.x L ∧ CBd v.y L ∧ CBd v.z L

theorem cbd_add (a b : Cx) (L K : Q) (ha : CBd a L) (hb : CBd b K) : CBd (cadd a b) (A L K) :=
  ⟨bd_add _ _ _ _ ha.1 hb.1, bd_add _ _ _ _ ha.2 hb.2⟩

/-- **|ab| <= 2 L K componentwise.** -/
theorem cbd_mul (a b : Cx) (L K : Q) (ha : CBd a L) (hb : CBd b K) : CBd (cmul a b) (A (M L K) (M L K)) :=
  ⟨show Bd (A (M a.re b.re) (N (M a.im b.im))) _ from
      bd_add _ _ _ _ (bd_mul _ _ _ _ ha.1 hb.1) (bd_neg _ _ (bd_mul _ _ _ _ ha.2 hb.2)),
   show Bd (A (M a.re b.im) (M a.im b.re)) _ from
      bd_add _ _ _ _ (bd_mul _ _ _ _ ha.1 hb.2) (bd_mul _ _ _ _ ha.2 hb.1)⟩

theorem cbd_sc (q Lq : Q) (a : Cx) (L : Q) (hq : Bd q Lq) (ha : CBd a L) : CBd (csc q a) (M Lq L) :=
  ⟨bd_mul _ _ _ _ hq ha.1, bd_mul _ _ _ _ hq ha.2⟩

theorem bd_mono (x L K : Q) (h : Bd x L) (hK : ratPos.nn (A K (N L))) : Bd x K :=
  ⟨nn_eq _ (A (A K (N L)) (A L (N x))) (by lib_ring) (ratPos.nn_add _ _ hK h.1),
   nn_eq _ (A (A K (N L)) (A L x)) (by lib_ring) (ratPos.nn_add _ _ hK h.2)⟩

theorem cbd_mono (a : Cx) (L K : Q) (h : CBd a L) (hK : ratPos.nn (A K (N L))) : CBd a K :=
  ⟨bd_mono _ _ _ h.1 hK, bd_mono _ _ _ h.2 hK⟩

theorem vbd_add (a b : V) (L K : Q) (ha : VBd a L) (hb : VBd b K) : VBd (vadd a b) (A L K) :=
  ⟨cbd_add _ _ _ _ ha.1 hb.1, cbd_add _ _ _ _ ha.2.1 hb.2.1, cbd_add _ _ _ _ ha.2.2 hb.2.2⟩

theorem vbd_sc (q Lq : Q) (a : V) (L : Q) (hq : Bd q Lq) (ha : VBd a L) : VBd (vsc q a) (M Lq L) :=
  ⟨cbd_sc _ _ _ _ hq ha.1, cbd_sc _ _ _ _ hq ha.2.1, cbd_sc _ _ _ _ hq ha.2.2⟩

theorem vbd_cm (c : Cx) (a : V) (K L : Q) (hc : CBd c K) (ha : VBd a L) : VBd (vcm c a) (A (M K L) (M K L)) :=
  ⟨cbd_mul _ _ _ _ hc ha.1, cbd_mul _ _ _ _ hc ha.2.1, cbd_mul _ _ _ _ hc ha.2.2⟩

/-- The absolute value of an integer as a rational. -/
def qAbs (z : Int) : Q := qI (Int.ofNat z.natAbs)

theorem nn_nat (m : Nat) : ratPos.nn (qI (Int.ofNat m)) := by
  have e : castN ratR m = qI (Int.ofNat m) := RatArch.cast_q m
  rw [← e]
  exact RatModel.nn_cast ratR RatModel.ratCone m

/-- **|z| bounds z.** -/
theorem bd_qI (z : Int) : Bd (qI z) (qAbs z) := by
  cases z with
  | ofNat m =>
    have e1 : A (qI (Int.ofNat m)) (N (qI (Int.ofNat m))) = ratR.zero := by lib_ring
    refine ⟨?_, ?_⟩
    · show ratPos.nn (A (qI (Int.ofNat m)) (N (qI (Int.ofNat m))))
      rw [e1]
      exact ratPos.nn_zero
    · show ratPos.nn (A (qI (Int.ofNat m)) (qI (Int.ofNat m)))
      exact ratPos.nn_add _ _ (nn_nat m) (nn_nat m)
  | negSucc m =>
    have hn : qI (Int.negSucc m) = N (qI (Int.ofNat (m + 1))) := (CrossBasis.qI_neg (Int.ofNat (m + 1))).symm
    have e2 : A (qI (Int.ofNat (m + 1))) (N (N (qI (Int.ofNat (m + 1)))))
        = A (qI (Int.ofNat (m + 1))) (qI (Int.ofNat (m + 1))) := by lib_ring
    have e3 : A (qI (Int.ofNat (m + 1))) (N (qI (Int.ofNat (m + 1)))) = ratR.zero := by lib_ring
    refine ⟨?_, ?_⟩
    · show ratPos.nn (A (qI (Int.ofNat (m + 1))) (N (qI (Int.negSucc m))))
      rw [hn, e2]
      exact ratPos.nn_add _ _ (nn_nat (m + 1)) (nn_nat (m + 1))
    · show ratPos.nn (A (qI (Int.ofNat (m + 1))) (qI (Int.negSucc m)))
      rw [hn, e3]
      exact ratPos.nn_zero

/-- **k . v is bounded by (|k1| + |k2| + |k3|) L.** -/
theorem cbd_kdot (k : K3) (v : V) (L : Q) (hv : VBd v L) :
    CBd (kdot k v) (A (A (M (qAbs k.1) L) (M (qAbs k.2.1) L)) (M (qAbs k.2.2) L)) :=
  cbd_add _ _ _ _ (cbd_add _ _ _ _ (cbd_sc _ _ _ _ (bd_qI k.1) hv.1) (cbd_sc _ _ _ _ (bd_qI k.2.1) hv.2.1))
    (cbd_sc _ _ _ _ (bd_qI k.2.2) hv.2.2)

end CxBd

#print axioms CxBd.nn_eq
#print axioms CxBd.bd_neg
#print axioms CxBd.CBd
#print axioms CxBd.VBd
#print axioms CxBd.cbd_add
#print axioms CxBd.cbd_mul
#print axioms CxBd.cbd_sc
#print axioms CxBd.bd_mono
#print axioms CxBd.cbd_mono
#print axioms CxBd.vbd_add
#print axioms CxBd.vbd_sc
#print axioms CxBd.vbd_cm
#print axioms CxBd.qAbs
#print axioms CxBd.nn_nat
#print axioms CxBd.bd_qI
#print axioms CxBd.cbd_kdot
