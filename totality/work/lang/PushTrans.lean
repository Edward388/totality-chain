/-
  lang/PushTrans — equality in O_(Q̄_ℓ)/ℓ^k is transitive (LGL P2d-0, K7c: AlgClos.EqK is an equivalence relation).
  Carrying over d levels and then e more is carrying over d + e levels (push_comp, push_at), congruence modulo
  (G, M) in a layer is transitive (eqw_trans_l), and two congruences at levels x.lev + d = y.lev + e and
  y.lev + d′ = z.lev + e′ are both carried (lang/PushEq.push_eqw) to the common level x.lev + d + d′
  = z.lev + e′ + e, where they compose                                                            (eqK_trans)
  The level arithmetic uses lang/AvoidPick.add_comm', add_assoc' (no propext).
    push_comp, push_at, eqw_trans_l, eqK_trans
  Lean 4 core plus lang/PushEq, lang/AvoidPick; proofs by hand (lib_ring), no axioms.
-/
import lang.PushEq
import lang.AvoidPick
import lib.RingTac

namespace PushTrans

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open LocDich (intZT)
open NumField (ZP addZ negZ)
open AlgClos (Tower pushStep pushTo EltK EqK)
open AvoidPick (add_comm' add_assoc')

/-- **carrying d levels, then e more, is carrying d + e levels.** -/
theorem push_comp {ℓ : Nat} (T : Tower ℓ) (k m d : Nat) (a : ZP) :
    ∀ e, pushTo T k (m + d) e (pushTo T k m d a) = pushTo T k m (d + e) a
  | 0 => rfl
  | e + 1 => by
    show pushStep T k (m + d + e) (pushTo T k (m + d) e (pushTo T k m d a))
      = pushStep T k (m + (d + e)) (pushTo T k m (d + e) a)
    rw [push_comp T k m d a e, add_assoc' m d e]

theorem push_at {ℓ : Nat} (T : Tower ℓ) (k m d A : Nat) (hA : m + d = A) (a : ZP) (e : Nat) :
    pushTo T k A e (pushTo T k m d a) = pushTo T k m (d + e) a := by
  subst hA
  exact push_comp T k m d a e

theorem eqw_trans_l (g a b c : ZP) (M : Nat) (hM : 0 < M) (h1 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a b)
    (h2 : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) b c) : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a c := by
  obtain ⟨y1, hy1⟩ := EqwClass.eqw_sub g a b M hM h1
  obtain ⟨y2, hy2⟩ := EqwClass.eqw_sub g b c M hM h2
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat M) ((qRing intR intZT g).add (qred intR intZT g y1) (qred intR intZT g y2))
  rw [RootSeqLayer.qred_sub, hy1, hy2]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **equality in O/ℓ^k is transitive.** -/
theorem eqK_trans (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x y z : EltK T k) (h1 : EqK T k x y) (h2 : EqK T k y z) : EqK T k x z := by
  obtain ⟨d, e, hle, hw⟩ := h1
  obtain ⟨d', e', hle', hw'⟩ := h2
  -- carry the first congruence d' levels up and the second e levels up
  have E1 := PushEq.push_eqw ℓ hℓ T hmon k (x.lev + d) _ _ hw d'
  have E2 := PushEq.push_eqw ℓ hℓ T hmon k (y.lev + d') _ _ hw' e
  rw [push_comp T k x.lev d x.a d', push_at T k y.lev e (x.lev + d) hle.symm y.a d'] at E1
  rw [push_comp T k y.lev d' y.a e, push_at T k z.lev e' (y.lev + d') hle'.symm z.a e] at E2
  -- the common level
  have L1 : x.lev + d + d' = x.lev + (d + d') := add_assoc' x.lev d d'
  have L2 : y.lev + d' + e = x.lev + (d + d') := by
    rw [add_assoc' y.lev d' e, add_comm' d' e, ← add_assoc' y.lev e d', ← hle, add_assoc' x.lev d d']
  have L3 : x.lev + (d + d') = z.lev + (e' + e) := by
    rw [← L2, hle', add_assoc' z.lev e' e]
  rw [L1] at E1
  rw [L2, add_comm' d' e] at E2
  obtain ⟨g, hg⟩ := hmon (x.lev + (d + d'))
  rw [hg] at E1 E2
  refine Exists.intro (d + d') (Exists.intro (e' + e) ⟨L3, ?_⟩)
  rw [hg]
  exact eqw_trans_l g _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) E1 E2

end PushTrans

#print axioms PushTrans.push_comp
#print axioms PushTrans.push_at
#print axioms PushTrans.eqw_trans_l
#print axioms PushTrans.eqK_trans
