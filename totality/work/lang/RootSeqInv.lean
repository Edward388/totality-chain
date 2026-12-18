/-
  lang/RootSeqInv — a Newton sequence in the layer is a root sequence (LGL P2d-0, T4, K7c, MG9d-3c-3h: exact roots of
  the layer polynomial from approximate ones, toward Tower.galois). The translation part of
  lang/RootSeqLayer.root_seq_layer, for any integer polynomial P and any starting state: if the explicit Newton
  sequence of lang/HenselRootC in ℤ[y]/(G), G = g ++ [1], with c = ι(L^δ), l = ι(L), satisfies the invariant InvR
  at every scale L^k, then the representatives of its points form AlgClos.RootSeq L P G (rootseq_of_inv):
  P(a_N) = c (L^N (c L)) e_N and a_(N+1) − a_N = −(L^N (c L))(e_N u) (HenselRootC.seqR_diff), translated by
  lang/HcompEv and lang/ClassEqW. With lang/RootInit.root_seq this turns any Bezout-controlled approximate root of P
  in the layer into a root sequence.
    rootseq_of_inv
  Lean 4 core plus lang/RootSeqLayer; proofs by hand (lib_ring), no axioms.
-/
import lang.RootSeqLayer
import lib.RingTac

namespace RootSeqInv

open DetChain LibRing LibPoly
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open RootSeqLayer (qred_val qred_rep iota_pow qred_sub eqw_of)

/-- **a Newton sequence satisfying the invariant at every scale L^k gives a root sequence of P in ℤ_L[y]/(G).** -/
theorem rootseq_of_inv (L δ : Nat) (g P : List Int) (u : QT intR intZT g)
    (st0 : QT intR intZT g × QT intR intZT g × QT intR intZT g × QT intR intZT g)
    (hS : ∀ N, HenselRootC.InvR (qRing intR intZT g) (P.map (iota intR intZT g).f) u ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))
      (qRing intR intZT g).zero (qRing intR intZT g).zero ((qRing intR intZT g).mul (qRing intR intZT g).one (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) N)) (HenselRootC.seqR (qRing intR intZT g) (P.map (iota intR intZT g).f) u ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L)) (qRing intR intZT g).zero (qRing intR intZT g).one st0 N)) :
    AlgClos.RootSeq L P (g ++ [intR.one]) (fun N => (HenselRootC.seqR (qRing intR intZT g) (P.map (iota intR intZT g).f) u ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L)) (qRing intR intZT g).zero (qRing intR intZT g).one st0 N).1.1.1) := by
  intro N
  refine ⟨?_, ?_⟩
  · refine ClassEqW.class_eqw g _ _ ((qRing intR intZT g).mul ((qRing intR intZT g).mul
      ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((qRing intR intZT g).mul
        ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L))))
      (HenselRootC.seqR (qRing intR intZT g) (P.map (iota intR intZT g).f) u ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L)) (qRing intR intZT g).zero (qRing intR intZT g).one st0 N).2.1).1 ?_
    rw [HcompEv.hcomp_ev, qred_rep, (hS N).1, iota_pow g L N, qred_val]
    lib_ring
  · apply eqw_of
    refine ClassEqW.class_eqw g _ _ ((qRing intR intZT g).neg ((qRing intR intZT g).mul ((qRing intR intZT g).mul
        ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L)))
      ((qRing intR intZT g).mul (HenselRootC.seqR (qRing intR intZT g) (P.map (iota intR intZT g).f) u ((iota intR intZT g).f (Int.ofNat (L ^ δ))) ((iota intR intZT g).f (Int.ofNat L)) (qRing intR intZT g).zero (qRing intR intZT g).one st0 N).2.1 u))).1 ?_
    rw [qred_sub, qred_rep, qred_rep, HenselRootC.seqR_diff, iota_pow g L N, qred_val]
    lib_ring

end RootSeqInv

#print axioms RootSeqInv.rootseq_of_inv
