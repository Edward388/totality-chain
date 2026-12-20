/-
  lang/PushNegK — negation on O_(Q̄_l)/l^k is well defined (LGL P2d-0, K7c). In a layer, congruence modulo
  (g, l^k) respects negZ (eqw_neg_l: the difference of the negatives is minus the difference). With carrying
  respecting negation (lang/PushZero.push_neg), AlgClos.EqK x y gives EqK (−x) (−y) at the same common level
  (negK_eqK), and −(−x) = x up to EqK (neg_neg: the classes agree in the layer).
    eqw_neg_l, negK_eqK, neg_neg
  Lean 4 core plus lang/PushZero; proofs by hand (lib_ring), no axioms.
-/
import lang.PushZero
import lib.RingTac

namespace PushNegK

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open LocDich (intZT)
open NumField (ZP addZ negZ)
open AlgClos (Tower pushTo EltK EqK)
open PushZero (negK)

/-- **congruence in a layer respects negation.** -/
theorem eqw_neg_l (g a a' : ZP) (M : Nat) (hM : 0 < M)
    (h1 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a a') :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) (negZ a) (negZ a') := by
  obtain ⟨y1, hy1⟩ := EqwClass.eqw_sub g a a' M hM h1
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat M) ((qRing intR intZT g).neg (qred intR intZT g y1))
  rw [RootSeqLayer.qred_sub, PushZero.qred_negZ, PushZero.qred_negZ, hy1]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **negation respects EqK.** -/
theorem negK_eqK (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x y : EltK T k) (h : EqK T k x y) : EqK T k (negK T k x) (negK T k y) := by
  obtain ⟨d, e, hle, hw⟩ := h
  obtain ⟨g, hg⟩ := hmon (x.lev + d)
  have hpos := SeqComp.pow_pos' l hl k
  have E1 := PushZero.push_neg l hl T hmon k x.lev x.a d
  have E2 := PushZero.push_neg l hl T hmon k y.lev y.a e
  rw [← hle] at E2
  rw [hg] at E1 E2 hw
  refine Exists.intro d (Exists.intro e ⟨hle, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + d)) (Int.ofNat (l ^ k)) (pushTo T k x.lev d (negZ x.a)) (pushTo T k y.lev e (negZ y.a))
  rw [hg]
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos E1
    (PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos (eqw_neg_l g _ _ (l ^ k) hpos hw)
      (PushEq.eqw_symm_l g _ _ (l ^ k) hpos E2))

/-- **−(−x) = x up to EqK.** -/
theorem neg_neg (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) : EqK T k (negK T k (negK T k x)) x := by
  obtain ⟨g, hg⟩ := hmon (x.lev + 0)
  refine Exists.intro 0 (Exists.intro 0 ⟨rfl, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + 0)) (Int.ofNat (l ^ k)) (negZ (negZ x.a)) x.a
  rw [hg]
  apply PushRing.eqw_of_class
  rw [PushZero.qred_negZ, PushZero.qred_negZ]
  lib_ring

end PushNegK

#print axioms PushNegK.eqw_neg_l
#print axioms PushNegK.negK_eqK
#print axioms PushNegK.neg_neg
