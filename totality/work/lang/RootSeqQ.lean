/-
  lang/RootSeqQ — root sequences read in the layer as the compatibility hypothesis of the consistent choice of roots
  (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward the roots of the layer polynomial in Tower.galois). For an
  AlgClos.RootSeq r over G = g ++ [1] with ℓ = j + 2, the reduced terms x k = r̄_k satisfy
      x (k+1) = x k + ι(ℓ^k) y_k                                (hx_of_seq, by lang/EqwClass.eqw_sub)
  hence x (k+2) = x k + ι(ℓ^k) (y_k + ι(ℓ) y_(k+1)) (two_step). Sampling at the precisions
      idx N = (cG + N + 1) + (cB + N + 1) + 1
  of the level-N dichotomy (lang/RootDichL), s N = x (idx N) satisfies
      s (N+1) = s N + ι(pm2 j (cG+N) + 2) t                                                       (hcomp_seq)
  the hypothesis hcomp of lang/RootIdx.pick_idx_int with P N = pm2 j (cG+N) (hcomp_root).
    pos_pow, hx_of_seq, two_step, idx, idx_succ, idx_split, hcomp_seq, hcomp_root
  Lean 4 core plus lang/EqwClass, lang/RootShift, lang/RootFix, lang/AlgClos; proofs by hand, no axioms.
-/
import lang.EqwClass
import lang.RootShift
import lang.RootFix
import lang.AlgClos
import lib.Semi
import lib.RingTac

namespace RootSeqQ

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open RootDichM (pm2 pm2_eq)
open RootFix (iota_nat_mul)

theorem pos_pow (j k : Nat) : 0 < (j + 1 + 1) ^ k := by
  obtain ⟨c, hc⟩ := HSplitE.pow_form (j + 1) k
  rw [hc]
  exact Nat.succ_pos c

/-- **a root sequence gives layer identities x (k+1) = x k + ι(ℓ^k) y.** -/
theorem hx_of_seq (g h : List Int) (j : Nat) (r : Nat → List Int)
    (hr : AlgClos.RootSeq (j + 2) h (g ++ [intR.one]) r) (k : Nat) :
    Exists fun y : QT intR intZT g => qred intR intZT g (mk intR intZT (r (k + 1)))
      = (qRing intR intZT g).add (qred intR intZT g (mk intR intZT (r k)))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ k))) y) := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_sub g (r (k + 1)) (r k) ((j + 1 + 1) ^ k) (pos_pow j k) (hr k).2
  exact ⟨qred intR intZT g y, hy⟩

/-- two steps at once. -/
theorem two_step (g : List Int) (j k : Nat) (x : Nat → QT intR intZT g)
    (hx : ∀ k, Exists fun y : QT intR intZT g => x (k + 1)
      = (qRing intR intZT g).add (x k) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ k))) y)) :
    Exists fun y : QT intR intZT g => x (k + 1 + 1)
      = (qRing intR intZT g).add (x k) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ k))) y) := by
  obtain ⟨y0, h0⟩ := hx k
  obtain ⟨y1, h1⟩ := hx (k + 1)
  refine ⟨(qRing intR intZT g).add y0 ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) y1), ?_⟩
  rw [h1, h0, show (j + 1 + 1) ^ (k + 1) = (j + 1 + 1) ^ k * (j + 1 + 1) from rfl, iota_nat_mul]
  lib_ring

/-- the precision sampled at level N. -/
def idx (cG cB N : Nat) : Nat := cG + N + 1 + (cB + N + 1) + 1

theorem idx_succ (cG cB N : Nat) : idx cG cB (N + 1) = idx cG cB N + 1 + 1 := by
  show cG + (N + 1) + 1 + (cB + (N + 1) + 1) + 1 = cG + N + 1 + (cB + N + 1) + 1 + 1 + 1
  lib_nat

theorem idx_split (cG cB N : Nat) : idx cG cB N = cG + N + 1 + (cB + N + 1 + 1) := by
  show cG + N + 1 + (cB + N + 1) + 1 = cG + N + 1 + (cB + N + 1 + 1)
  lib_nat

/-- **consecutive samples differ by a multiple of the level-N modulus of G.** -/
theorem hcomp_seq (g : List Int) (j cG cB : Nat) (x : Nat → QT intR intZT g)
    (hx : ∀ k, Exists fun y : QT intR intZT g => x (k + 1)
      = (qRing intR intZT g).add (x k) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ k))) y))
    (N : Nat) :
    Exists fun t : QT intR intZT g => x (idx cG cB (N + 1))
      = (qRing intR intZT g).add (x (idx cG cB N))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cG + N) + 1 + 1))) t) := by
  obtain ⟨y, hy⟩ := two_step g j (idx cG cB N) x hx
  refine ⟨(qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((j + 1 + 1) ^ (cB + N + 1 + 1)))) y, ?_⟩
  rw [idx_succ, hy, idx_split, RootShift.pw_split (j + 1 + 1) (cG + N + 1) (cB + N + 1 + 1), iota_nat_mul,
    pm2_eq j (cG + N)]
  lib_ring

/-- **the hypothesis hcomp of RootIdx.pick_idx_int for a root sequence.** -/
theorem hcomp_root (g h : List Int) (j cG cB : Nat) (r : Nat → List Int)
    (hr : AlgClos.RootSeq (j + 2) h (g ++ [intR.one]) r) (N : Nat) :
    Exists fun t : QT intR intZT g => qred intR intZT g (mk intR intZT (r (idx cG cB (N + 1))))
      = (qRing intR intZT g).add (qred intR intZT g (mk intR intZT (r (idx cG cB N))))
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cG + N) + 1 + 1))) t) :=
  hcomp_seq g j cG cB (fun k => qred intR intZT g (mk intR intZT (r k))) (hx_of_seq g h j r hr) N

end RootSeqQ

#print axioms RootSeqQ.pos_pow
#print axioms RootSeqQ.hx_of_seq
#print axioms RootSeqQ.two_step
#print axioms RootSeqQ.idx
#print axioms RootSeqQ.idx_succ
#print axioms RootSeqQ.idx_split
#print axioms RootSeqQ.hcomp_seq
#print axioms RootSeqQ.hcomp_root
