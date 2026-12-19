/-
  lang/PushEq — the embeddings of an AlgClos tower respect congruences (LGL P2d-0, K7c, toward O_(Q̄_ℓ)/ℓ^k as a ring:
  AlgClos.EqK). In a layer ℤ[y]/(G), G = g ++ [1], congruence modulo (G, M) is reflexive and symmetric (eqw_refl_l,
  eqw_symm_l, through classes: lang/EqwClass, lang/SeqComp.class_eqw'). In a tower of layer polynomials
  h_m = g_m ++ [1], one embedding step a ↦ a(j_m) sends a ≡ b modulo (h_m, ℓ^k) to a(j_m) ≡ b(j_m) modulo
  (h_(m+1), ℓ^k), because h_m(j_m) ≡ 0 there (Tower.emb, lang/SeqComp.ev_eqw)                     (step_eqw)
  and so does carrying over d levels (push_eqw). Hence equality in O/ℓ^k is reflexive and symmetric
  (eqK_refl, eqK_symm).
    eqw_refl_l, eqw_symm_l, step_eqw, push_eqw, eqK_refl, eqK_symm
  Lean 4 core plus lang/SeqComp; proofs by hand (lib_ring), no axioms.
-/
import lang.SeqComp
import lib.RingTac

namespace PushEq

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP addZ negZ)
open GalFin (hcomp)
open DetPEval (evR)
open AlgClos (Tower pushStep pushTo EltK EqK)

theorem eqw_refl_l (g a : ZP) (m : Int) : GalRepW.EqW (g ++ [intR.one]) m a a := by
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ m (qRing intR intZT g).zero
  rw [RootSeqLayer.qred_sub]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

theorem eqw_symm_l (g a b : ZP) (M : Nat) (hM : 0 < M) (h : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) a b) :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) b a := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_sub g a b M hM h
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat M) ((qRing intR intZT g).neg (qred intR intZT g y))
  rw [RootSeqLayer.qred_sub, hy]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **one embedding step respects congruences modulo (h_m, ℓ^k).** -/
theorem step_eqw (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (k m : Nat) (g : ZP) (hg : T.h (m + 1) = g ++ [intR.one])
    (a b : ZP) (h : GalRepW.EqW (T.h m) (Int.ofNat (ℓ ^ k)) a b) :
    GalRepW.EqW (T.h (m + 1)) (Int.ofNat (ℓ ^ k)) (pushStep T k m a) (pushStep T k m b) := by
  have hcl : ∀ e t : ZP, qred intR intZT g (mk intR intZT (hcomp e t 1))
      = evR (qRing intR intZT g) (iota intR intZT g) (qred intR intZT g (mk intR intZT t)) e :=
    fun e t => HcompEv.hcomp_ev g e t
  have he : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (ℓ ^ k)) (hcomp (T.h m) (T.j m k) 1) [] := by
    rw [← hg]
    exact (T.emb m k).1
  obtain ⟨y, hy⟩ := EqwClass.eqw_class g (hcomp (T.h m) (T.j m k) 1) (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) he
  obtain ⟨U, E, hUE⟩ := SeqComp.ev_eqw (qRing intR intZT g) (iota intR intZT g)
    (qred intR intZT g (mk intR intZT (T.j m k))) (T.h m) a b (Int.ofNat (ℓ ^ k)) h
  rw [hg]
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat (ℓ ^ k))
    ((qRing intR intZT g).add
      ((qRing intR intZT g).mul (qred intR intZT g y)
        (evR (qRing intR intZT g) (iota intR intZT g) (qred intR intZT g (mk intR intZT (T.j m k))) U))
      (evR (qRing intR intZT g) (iota intR intZT g) (qred intR intZT g (mk intR intZT (T.j m k))) E))
  show qred intR intZT g (mk intR intZT (addZ (hcomp a (T.j m k) 1) (negZ (hcomp b (T.j m k) 1)))) = _
  rw [RootSeqLayer.qred_sub, hcl, hcl, hUE, ← hcl (T.h m) (T.j m k), hy]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **carrying over d levels respects congruences.** -/
theorem push_eqw (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ)
    (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k m : Nat) (a b : ZP)
    (h : GalRepW.EqW (T.h m) (Int.ofNat (ℓ ^ k)) a b) :
    ∀ d, GalRepW.EqW (T.h (m + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k m d a) (pushTo T k m d b)
  | 0 => h
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    exact step_eqw ℓ hℓ T k (m + d) g hg _ _ (push_eqw ℓ hℓ T hmon k m a b h d)

theorem eqK_refl (ℓ : Nat) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) : EqK T k x x := by
  obtain ⟨g, hg⟩ := hmon (x.lev + 0)
  refine Exists.intro 0 (Exists.intro 0 ⟨rfl, ?_⟩)
  rw [hg]
  exact eqw_refl_l g _ _

theorem eqK_symm (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x y : EltK T k) (h : EqK T k x y) : EqK T k y x := by
  obtain ⟨d, e, hle, hw⟩ := h
  obtain ⟨g, hg⟩ := hmon (y.lev + e)
  refine Exists.intro e (Exists.intro d ⟨hle.symm, ?_⟩)
  rw [hle, hg] at hw
  rw [hg]
  exact eqw_symm_l g _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) hw

end PushEq

#print axioms PushEq.eqw_refl_l
#print axioms PushEq.eqw_symm_l
#print axioms PushEq.step_eqw
#print axioms PushEq.push_eqw
#print axioms PushEq.eqK_refl
#print axioms PushEq.eqK_symm
