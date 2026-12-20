/-
  lang/PushRing — the tower embeddings are ring maps on O_(Q̄_ℓ)/ℓ^k (LGL P2d-0, K7c: toward addK, mulK of
  AlgClos as ring operations). In a layer, the class of a sum or product of integer polynomials is the sum or product
  of the classes (qred_addZ, qred_mulZ), and the class of a(s) is a evaluated at the class of s (lang/HcompEv); so
  one embedding step a ↦ a(j_m) sends sums to sums and products to products exactly in the layer h_(m+1), hence
  modulo (h_(m+1), ℓ^k) (step_add, step_mul), and carrying over d levels does the same up to congruence
  (push_add, push_mul; lang/PushEq.push_eqw, lang/PushTrans.eqw_trans_l).
    qred_addZ, qred_mulZ, eqw_of_class, step_add, step_mul, push_add, push_mul
  Lean 4 core plus lang/PushTrans; proofs by hand (lib_ring), no axioms.
-/
import lang.PushTrans
import lib.RingTac

namespace PushRing

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open HenselDeg (mk_add mk_mul)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota qred_add qred_mul)
open LocDich (intZT)
open NumField (ZP addZ negZ mulZ)
open GalFin (hcomp)
open DetPEval (evR evR_addZ evR_mulZ)
open AlgClos (Tower pushStep pushTo)

theorem qred_addZ (g p q : ZP) :
    qred intR intZT g (mk intR intZT (addZ p q))
      = (qRing intR intZT g).add (qred intR intZT g (mk intR intZT p)) (qred intR intZT g (mk intR intZT q)) := by
  rw [KronMap.addZ_eq, mk_add, qred_add]

theorem qred_mulZ (g p q : ZP) :
    qred intR intZT g (mk intR intZT (mulZ p q))
      = (qRing intR intZT g).mul (qred intR intZT g (mk intR intZT p)) (qred intR intZT g (mk intR intZT q)) := by
  rw [KronMap.mulZ_eq, mk_mul, qred_mul]

/-- equal classes are congruent modulo (G, m) for every m. -/
theorem eqw_of_class (g a b : ZP) (m : Int)
    (h : qred intR intZT g (mk intR intZT a) = qred intR intZT g (mk intR intZT b)) :
    GalRepW.EqW (g ++ [intR.one]) m a b := by
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ m (qRing intR intZT g).zero
  rw [RootSeqLayer.qred_sub, h]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

theorem step_add {ℓ : Nat} (T : Tower ℓ) (k m : Nat) (g : ZP) (hg : T.h (m + 1) = g ++ [intR.one]) (a b : ZP) :
    GalRepW.EqW (T.h (m + 1)) (Int.ofNat (ℓ ^ k)) (pushStep T k m (addZ a b))
      (addZ (pushStep T k m a) (pushStep T k m b)) := by
  rw [hg]
  apply eqw_of_class
  show qred intR intZT g (mk intR intZT (hcomp (addZ a b) (T.j m k) 1))
    = qred intR intZT g (mk intR intZT (addZ (hcomp a (T.j m k) 1) (hcomp b (T.j m k) 1)))
  rw [qred_addZ, HcompEv.hcomp_ev, HcompEv.hcomp_ev, HcompEv.hcomp_ev]
  exact evR_addZ (qRing intR intZT g) (iota intR intZT g) _ a b

theorem step_mul {ℓ : Nat} (T : Tower ℓ) (k m : Nat) (g : ZP) (hg : T.h (m + 1) = g ++ [intR.one]) (a b : ZP) :
    GalRepW.EqW (T.h (m + 1)) (Int.ofNat (ℓ ^ k)) (pushStep T k m (mulZ a b))
      (mulZ (pushStep T k m a) (pushStep T k m b)) := by
  rw [hg]
  apply eqw_of_class
  show qred intR intZT g (mk intR intZT (hcomp (mulZ a b) (T.j m k) 1))
    = qred intR intZT g (mk intR intZT (mulZ (hcomp a (T.j m k) 1) (hcomp b (T.j m k) 1)))
  rw [qred_mulZ, HcompEv.hcomp_ev, HcompEv.hcomp_ev, HcompEv.hcomp_ev]
  exact evR_mulZ (qRing intR intZT g) (iota intR intZT g) _ b a

/-- **carrying over d levels respects sums up to congruence.** -/
theorem push_add (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k m : Nat) (a b : ZP) : ∀ d, GalRepW.EqW (T.h (m + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k m d (addZ a b))
      (addZ (pushTo T k m d a) (pushTo T k m d b))
  | 0 => by
    obtain ⟨g, hg⟩ := hmon (m + 0)
    rw [hg]
    exact PushEq.eqw_refl_l g _ _
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    have h1 := PushEq.step_eqw ℓ hℓ T k (m + d) g hg _ _ (push_add ℓ hℓ T hmon k m a b d)
    have h2 := step_add T k (m + d) g hg (pushTo T k m d a) (pushTo T k m d b)
    rw [hg] at h1 h2
    show GalRepW.EqW (T.h (m + d + 1)) _ _ _
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) h1 h2

/-- **carrying over d levels respects products up to congruence.** -/
theorem push_mul (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k m : Nat) (a b : ZP) : ∀ d, GalRepW.EqW (T.h (m + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k m d (mulZ a b))
      (mulZ (pushTo T k m d a) (pushTo T k m d b))
  | 0 => by
    obtain ⟨g, hg⟩ := hmon (m + 0)
    rw [hg]
    exact PushEq.eqw_refl_l g _ _
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    have h1 := PushEq.step_eqw ℓ hℓ T k (m + d) g hg _ _ (push_mul ℓ hℓ T hmon k m a b d)
    have h2 := step_mul T k (m + d) g hg (pushTo T k m d a) (pushTo T k m d b)
    rw [hg] at h1 h2
    show GalRepW.EqW (T.h (m + d + 1)) _ _ _
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) h1 h2

end PushRing

#print axioms PushRing.qred_addZ
#print axioms PushRing.qred_mulZ
#print axioms PushRing.eqw_of_class
#print axioms PushRing.step_add
#print axioms PushRing.step_mul
#print axioms PushRing.push_add
#print axioms PushRing.push_mul
