/-
  lang/ConstK — integer constants in O_(Q̄_l)/l^k and the vanishing of l^k (LGL P2d-3, K7c; preparing theta): the
  constant c sits at level 0 (cK); carrying it up the tower keeps it c up to congruence (step_const, push_const, as
  lang/PushOne for c = 1), and l^k x = 0 in O/l^k (const_kill: l^k a = ι(l^k) a is a multiple of l^k in the layer,
  lang/SeqComp.class_eqw').
    cK, step_const, push_const, const_kill
  Lean 4 core plus lang/PushZero, lang/PushOne; proofs by hand (lib_ring), no axioms.
-/
import lang.PushZero
import lang.PushOne
import lib.RingTac

namespace ConstK

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP addZ mulZ)
open GalFin (hcomp)
open AlgClos (Tower pushStep pushTo EltK EqK mulK)

/-- the integer constant c in O/l^k. -/
def cK {ℓ : Nat} (T : Tower ℓ) (k : Nat) (c : Int) : EltK T k := ⟨0, [c]⟩

/-- one embedding step sends c to c up to congruence. -/
theorem step_const {ℓ : Nat} (T : Tower ℓ) (k m : Nat) (g : ZP) (hg : T.h (m + 1) = g ++ [intR.one]) (c : Int) :
    GalRepW.EqW (T.h (m + 1)) (Int.ofNat (ℓ ^ k)) (pushStep T k m [c]) [c] := by
  rw [hg]
  apply PushRing.eqw_of_class
  show qred intR intZT g (mk intR intZT (hcomp [c] (T.j m k) 1)) = qred intR intZT g (mk intR intZT [c])
  rw [HcompEv.hcomp_ev]
  show (qRing intR intZT g).add ((iota intR intZT g).f c) ((qRing intR intZT g).mul _ (qRing intR intZT g).zero)
    = (iota intR intZT g).f c
  lib_ring

/-- **carrying c over d levels keeps it c up to congruence.** -/
theorem push_const (ℓ : Nat) (hℓ : 0 < ℓ) (T : Tower ℓ) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k m : Nat) (c : Int) : ∀ d, GalRepW.EqW (T.h (m + d)) (Int.ofNat (ℓ ^ k)) (pushTo T k m d [c]) [c]
  | 0 => by
    obtain ⟨g, hg⟩ := hmon (m + 0)
    rw [hg]
    exact PushEq.eqw_refl_l g _ _
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    have h1 := PushEq.step_eqw ℓ hℓ T k (m + d) g hg _ _ (push_const ℓ hℓ T hmon k m c d)
    have h2 := step_const T k (m + d) g hg c
    rw [hg] at h1 h2
    show GalRepW.EqW (T.h (m + d + 1)) _ _ _
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (ℓ ^ k) (SeqComp.pow_pos' ℓ hℓ k) h1 h2

/-- **l^k x = 0 in O/l^k.** -/
theorem const_kill (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one]) (k : Nat) (x : EltK T k) :
    EqK T k (mulK T k (cK T k (Int.ofNat (l ^ k))) x) (PushZero.zeroK T k) := by
  obtain ⟨g, hg⟩ := hmon (0 + x.lev)
  have hpos := SeqComp.pow_pos' l hl k
  have E := push_const l hl T hmon k 0 (Int.ofNat (l ^ k)) x.lev
  rw [hg] at E
  refine Exists.intro 0 (Exists.intro (0 + x.lev) ⟨(PushZero.nzero_add (0 + x.lev)).symm, ?_⟩)
  show GalRepW.EqW (T.h (0 + x.lev)) (Int.ofNat (l ^ k))
    (mulZ (pushTo T k 0 x.lev [Int.ofNat (l ^ k)]) x.a) (pushTo T k 0 (0 + x.lev) [])
  rw [PushZero.push_nil T k 0 (0 + x.lev), hg]
  have S : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat (l ^ k)) (mulZ [Int.ofNat (l ^ k)] x.a) [] :=
    SeqComp.class_eqw' g _ _ (qred intR intZT g (mk intR intZT x.a)) (PushRing.qred_mulZ g [Int.ofNat (l ^ k)] x.a)
  exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos
    (PushK.eqw_mul_l g _ _ _ _ (l ^ k) hpos E (PushEq.eqw_refl_l g _ _)) S

end ConstK

#print axioms ConstK.cK
#print axioms ConstK.step_const
#print axioms ConstK.push_const
#print axioms ConstK.const_kill
