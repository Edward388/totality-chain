/-
  lang/PushZero — zero and negatives in O_(Q̄_l)/l^k (LGL P2d-0, K7c). The zero is the empty polynomial at
  level 0 (zeroK); carrying it never changes it (push_nil), so 0 + x = x and 0 x = 0 up to AlgClos.EqK
  (zero_add, zero_mul). The negative of x is negZ x.a at the level of x (negK); one embedding step and so carrying
  over any number of levels respects negation up to congruence (step_neg, push_neg; the class of negZ p is minus the
  class of p, qred_negZ), so x + (−x) = 0 up to EqK (add_neg).
    nzero_add, push_nil, zeroK, negK, qred_negZ, zero_add, zero_mul, step_neg, push_neg, add_neg
  Lean 4 core plus lang/PushK; proofs by hand (lib_ring), no axioms.
-/
import lang.PushK
import lib.RingTac

namespace PushZero

open DetChain LibRing
open LibInt (intR)
open Found.Mot58 (negR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota qred_neg)
open LocDich (intZT)
open NumField (ZP addZ negZ mulZ)
open GalFin (hcomp)
open AlgClos (Tower pushStep pushTo EltK EqK addK mulK)

theorem nzero_add : ∀ b : Nat, 0 + b = b
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nzero_add b)

/-- carrying the empty polynomial leaves it empty. -/
theorem push_nil {ℓ : Nat} (T : Tower ℓ) (k m : Nat) : ∀ d, pushTo T k m d [] = []
  | 0 => rfl
  | d + 1 => by
    show pushStep T k (m + d) (pushTo T k m d []) = []
    rw [push_nil T k m d]
    rfl

/-- the zero of O/ℓ^k. -/
def zeroK {ℓ : Nat} (T : Tower ℓ) (k : Nat) : EltK T k := ⟨0, []⟩

/-- the negative: negZ of the representative, at the same level. -/
def negK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (x : EltK T k) : EltK T k := ⟨x.lev, negZ x.a⟩

theorem qred_negZ (g q : ZP) :
    qred intR intZT g (mk intR intZT (negZ q)) = (qRing intR intZT g).neg (qred intR intZT g (mk intR intZT q)) := by
  rw [show negZ q = negR intR q from rfl, ResLift.mk_neg intR intZT q, qred_neg]

/-- **0 + x = x up to EqK.** -/
theorem zero_add (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat)
    (x : EltK T k) : EqK T k (addK T k (zeroK T k) x) x := by
  obtain ⟨g, hg⟩ := hmon x.lev
  refine Exists.intro 0 (Exists.intro 0 ⟨nzero_add x.lev, ?_⟩)
  show GalRepW.EqW (T.h (0 + x.lev)) (Int.ofNat (l ^ k)) (addZ (pushTo T k 0 x.lev []) x.a) x.a
  rw [push_nil T k 0 x.lev, nzero_add x.lev, hg]
  exact PushEq.eqw_refl_l g _ _

/-- **0 x = 0 up to EqK.** -/
theorem zero_mul (l : Nat) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat)
    (x : EltK T k) : EqK T k (mulK T k (zeroK T k) x) (zeroK T k) := by
  obtain ⟨g, hg⟩ := hmon (0 + x.lev)
  refine Exists.intro 0 (Exists.intro x.lev ⟨rfl, ?_⟩)
  show GalRepW.EqW (T.h (0 + x.lev)) (Int.ofNat (l ^ k)) (mulZ (pushTo T k 0 x.lev []) x.a) (pushTo T k 0 x.lev [])
  rw [push_nil T k 0 x.lev, hg]
  exact PushEq.eqw_refl_l g _ _

/-- one embedding step respects negation up to congruence. -/
theorem step_neg {ℓ : Nat} (T : Tower ℓ) (k m : Nat) (g : ZP) (hg : T.h (m + 1) = g ++ [intR.one]) (a : ZP) :
    GalRepW.EqW (T.h (m + 1)) (Int.ofNat (ℓ ^ k)) (pushStep T k m (negZ a)) (negZ (pushStep T k m a)) := by
  rw [hg]
  apply PushRing.eqw_of_class
  show qred intR intZT g (mk intR intZT (hcomp (negZ a) (T.j m k) 1))
    = qred intR intZT g (mk intR intZT (negZ (hcomp a (T.j m k) 1)))
  rw [qred_negZ, HcompEv.hcomp_ev, HcompEv.hcomp_ev]
  exact SeqComp.evR_negZ (qRing intR intZT g) (iota intR intZT g) _ a

/-- **carrying over d levels respects negation up to congruence.** -/
theorem push_neg (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k m : Nat) (a : ZP) : ∀ d, GalRepW.EqW (T.h (m + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k m d (negZ a))
      (negZ (pushTo T k m d a))
  | 0 => by
    obtain ⟨g, hg⟩ := hmon (m + 0)
    rw [hg]
    exact PushEq.eqw_refl_l g _ _
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    have h1 := PushEq.step_eqw ℓ hℓ T k (m + d) g hg _ _ (push_neg ℓ hℓ T hmon k m a d)
    have h2 := step_neg T k (m + d) g hg (pushTo T k m d a)
    rw [hg] at h1 h2
    show GalRepW.EqW (T.h (m + d + 1)) _ _ _
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) h1 h2

/-- **x + (−x) = 0 up to EqK.** -/
theorem add_neg (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k : Nat) (x : EltK T k) : EqK T k (addK T k x (negK T k x)) (zeroK T k) := by
  obtain ⟨g, hg⟩ := hmon (x.lev + x.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have E := push_neg l hl T hmon k x.lev x.a x.lev
  rw [hg] at E
  refine Exists.intro 0 (Exists.intro (x.lev + x.lev) ⟨(nzero_add (x.lev + x.lev)).symm, ?_⟩)
  show GalRepW.EqW (T.h (x.lev + x.lev)) (Int.ofNat (l ^ k))
    (addZ (pushTo T k x.lev x.lev x.a) (pushTo T k x.lev x.lev (negZ x.a))) (pushTo T k 0 (x.lev + x.lev) [])
  rw [push_nil T k 0 (x.lev + x.lev), hg]
  have S : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k))
      (addZ (pushTo T k x.lev x.lev x.a) (negZ (pushTo T k x.lev x.lev x.a))) [] := by
    apply PushRing.eqw_of_class
    rw [RootSeqLayer.qred_sub, HcompEv.qred_nil]
    show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
    lib_ring
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos
    (PushK.eqw_add_l g _ _ _ _ (l ^ k) hpos (PushEq.eqw_refl_l g _ _) E) S

end PushZero

#print axioms PushZero.nzero_add
#print axioms PushZero.push_nil
#print axioms PushZero.zeroK
#print axioms PushZero.negK
#print axioms PushZero.qred_negZ
#print axioms PushZero.zero_add
#print axioms PushZero.zero_mul
#print axioms PushZero.step_neg
#print axioms PushZero.push_neg
#print axioms PushZero.add_neg
