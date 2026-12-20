/-
  lang/PushOne — the unit of O_(Q̄_l)/l^k (LGL P2d-0, K7c). The unit is the constant polynomial 1 at level 0
  (oneK). One embedding step sends 1 to 1 up to congruence (step_one: the class of hcomp [1] r is ι(1) = 1), so
  carrying 1 over any number of levels keeps it 1 (push_one), and 1 x = x up to AlgClos.EqK (one_mul).
    nzero_add, oneK, step_one, push_one, one_mul
  Lean 4 core plus lang/PushK; proofs by hand (lib_ring), no axioms.
-/
import lang.PushK
import lib.RingTac

namespace PushOne

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP addZ mulZ)
open GalFin (hcomp)
open AlgClos (Tower pushStep pushTo EltK EqK mulK)

theorem nzero_add : ∀ b : Nat, 0 + b = b
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nzero_add b)

/-- the unit of O/ℓ^k. -/
def oneK {ℓ : Nat} (T : Tower ℓ) (k : Nat) : EltK T k := ⟨0, [intR.one]⟩

/-- one embedding step sends 1 to 1 up to congruence. -/
theorem step_one {ℓ : Nat} (T : Tower ℓ) (k m : Nat) (g : ZP) (hg : T.h (m + 1) = g ++ [intR.one]) :
    GalRepW.EqW (T.h (m + 1)) (Int.ofNat (ℓ ^ k)) (pushStep T k m [intR.one]) [intR.one] := by
  rw [hg]
  apply PushRing.eqw_of_class
  show qred intR intZT g (mk intR intZT (hcomp [intR.one] (T.j m k) 1)) = qred intR intZT g (mk intR intZT [intR.one])
  rw [HcompEv.hcomp_ev]
  show (qRing intR intZT g).add ((iota intR intZT g).f intR.one) ((qRing intR intZT g).mul _ (qRing intR intZT g).zero)
    = (qRing intR intZT g).one
  rw [(iota intR intZT g).one]
  lib_ring

/-- **carrying 1 over d levels keeps it 1 up to congruence.** -/
theorem push_one (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k m : Nat) : ∀ d, GalRepW.EqW (T.h (m + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k m d [intR.one]) [intR.one]
  | 0 => by
    obtain ⟨g, hg⟩ := hmon (m + 0)
    rw [hg]
    exact PushEq.eqw_refl_l g _ _
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    have h1 := PushEq.step_eqw ℓ hℓ T k (m + d) g hg _ _ (push_one ℓ hℓ T hmon k m d)
    have h2 := step_one T k (m + d) g hg
    rw [hg] at h1 h2
    show GalRepW.EqW (T.h (m + d + 1)) _ _ _
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) h1 h2

/-- **1 x = x up to EqK.** -/
theorem one_mul (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) : EqK T k (mulK T k (oneK T k) x) x := by
  obtain ⟨g, hg⟩ := hmon x.lev
  have hpos := SeqComp.pow_pos' l hl k
  have E := push_one l hl T hmon k 0 x.lev
  rw [nzero_add x.lev, hg] at E
  refine Exists.intro 0 (Exists.intro 0 ⟨nzero_add x.lev, ?_⟩)
  show GalRepW.EqW (T.h (0 + x.lev)) (Int.ofNat (l ^ k)) (mulZ (pushTo T k 0 x.lev [intR.one]) x.a) x.a
  rw [nzero_add x.lev, hg]
  have S : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k)) (mulZ [intR.one] x.a) x.a := by
    apply PushRing.eqw_of_class
    rw [PushRing.qred_mulZ]
    show (qRing intR intZT g).mul (qRing intR intZT g).one _ = _
    lib_ring
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos
    (PushK.eqw_mul_l g _ _ _ _ (l ^ k) hpos E (PushEq.eqw_refl_l g _ _)) S

end PushOne

#print axioms PushOne.nzero_add
#print axioms PushOne.oneK
#print axioms PushOne.step_one
#print axioms PushOne.push_one
#print axioms PushOne.one_mul
