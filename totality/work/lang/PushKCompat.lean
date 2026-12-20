/-
  lang/PushKCompat — carrying modulo l^(k+r) and modulo l^k agree modulo l^k (LGL P2d-0, K7c; the reduction
  O_(Q̄_l)/l^(k+r) → O_(Q̄_l)/l^k). In every commutative ring p(x) − p(y) is a multiple of x − y (ev_pt_diff), so
  composing with congruent roots gives congruent results (hcomp_root). One carrying step modulo l^(k+r) uses the
  root j m (k + r), which is congruent to j m k modulo l^k (lang/EqwDvd.j_compat); with lang/PushEq.step_eqw,
  induction on the number of levels gives
      pushTo (k + r) m d a ≡ pushTo k m d a   modulo (h_(m+d), l^k)                                   (push_k_compat).
    ev_pt_diff, hcomp_root, push_k_compat
  Lean 4 core plus lang/EqwDvd; proofs by hand (lib_ring), no axioms.
-/
import lang.EqwDvd
import lib.RingTac

namespace PushKCompat

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open NumField (ZP)
open GalFin (hcomp)
open AlgClos (Tower pushStep pushTo)

/-- **p(x) − p(y) is a multiple of x − y.** -/
theorem ev_pt_diff {R : Type} (K : CRing R) (x y : R) : ∀ p : List R,
    Exists fun Q : R => ev K p x = K.add (ev K p y) (K.mul (K.add x (K.neg y)) Q)
  | [] => ⟨K.zero, by
    show K.zero = K.add K.zero (K.mul (K.add x (K.neg y)) K.zero)
    lib_ring⟩
  | c :: p => by
    obtain ⟨Q, hQ⟩ := ev_pt_diff K x y p
    refine ⟨K.add (ev K p y) (K.mul x Q), ?_⟩
    show K.add c (K.mul x (ev K p x)) = K.add (K.add c (K.mul y (ev K p y)))
      (K.mul (K.add x (K.neg y)) (K.add (ev K p y) (K.mul x Q)))
    rw [hQ]
    lib_ring

/-- **composing with congruent roots gives congruent results.** -/
theorem hcomp_root (g X r1 r2 : ZP) (M : Nat) (hM : 0 < M)
    (h : GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) r1 r2) :
    GalRepW.EqW (g ++ [intR.one]) (Int.ofNat M) (hcomp X r1 1) (hcomp X r2 1) := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_sub g r1 r2 M hM h
  obtain ⟨Q, hQ⟩ := ev_pt_diff (qRing intR intZT g) (qred intR intZT g (mk intR intZT r1))
    (qred intR intZT g (mk intR intZT r2)) (X.map (iota intR intZT g).f)
  apply RootSeqLayer.eqw_of
  apply SeqComp.class_eqw' g _ (Int.ofNat M) ((qRing intR intZT g).mul (qred intR intZT g y) Q)
  rw [RootSeqLayer.qred_sub, HcompEv.hcomp_ev, HcompEv.hcomp_ev, hQ, hy]
  show (qRing intR intZT g).add _ ((qRing intR intZT g).neg _) = _
  lib_ring

/-- **carrying modulo l^(k+r) agrees with carrying modulo l^k, modulo l^k.** -/
theorem push_k_compat (l : Nat) (hl : 0 < l) (T : Tower l) (hmon : ∀ m, Exists fun g : ZP => T.h m = g ++ [intR.one])
    (k r m : Nat) (a : ZP) : ∀ d, GalRepW.EqW (T.h (m + d)) (Int.ofNat (l ^ k)) (pushTo T (k + r) m d a) (pushTo T k m d a)
  | 0 => by
    obtain ⟨g, hg⟩ := hmon (m + 0)
    rw [hg]
    exact PushEq.eqw_refl_l g _ _
  | d + 1 => by
    obtain ⟨g, hg⟩ := hmon (m + d + 1)
    have hpos := SeqComp.pow_pos' l hl k
    have hj := EqwDvd.j_compat l hl T hmon (m + d) k r
    rw [hg] at hj
    have h1 := hcomp_root g (pushTo T (k + r) m d a) (T.j (m + d) (k + r)) (T.j (m + d) k) (l ^ k) hpos hj
    have h2 := PushEq.step_eqw l hl T k (m + d) g hg _ _ (push_k_compat l hl T hmon k r m a d)
    rw [hg] at h2
    show GalRepW.EqW (T.h (m + d + 1)) _ (pushStep T (k + r) (m + d) (pushTo T (k + r) m d a))
      (pushStep T k (m + d) (pushTo T k m d a))
    rw [hg]
    exact PushTrans.eqw_trans_l g _ _ _ (l ^ k) hpos h1 h2

end PushKCompat

#print axioms PushKCompat.ev_pt_diff
#print axioms PushKCompat.hcomp_root
#print axioms PushKCompat.push_k_compat
