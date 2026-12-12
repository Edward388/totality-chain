/-
  lang/RootSeqLayer — the global splitting polynomial has a compatible root sequence in the local layer (LGL P2d-0,
  T4, Tr23f-3g, K7b-3): with the data of lang/RootLayer (H = G b + M_n e′, A H + B H′ = ℓ^δ w + ℓ^(2δ+1) E,
  G = g ++ [1]), the representatives r N of the Newton points a_N ∈ ℤ[y]/(G) satisfy
      AlgClos.RootSeq ℓ H G r :   H(r N) ≡ 0  and  r (N+1) ≡ r N   modulo (G, ℓ^N)              (root_seq_layer)
  since H(a_N) = c (ℓ^N (c ℓ)) e_N and a_(N+1) − a_N = −(ℓ^N (c ℓ))(e_N u) (HenselRootC.seqR_diff), translated by
  lang/HcompEv and lang/ClassEqW.
    qred_val, qred_rep, iota_pow, qred_sub, eqw_of, root_seq_layer
  Lean 4 core plus lang/RootLayer, lang/HcompEv, lang/ResLift and lang/AlgClos; proofs by hand (lib_ring), no axioms.
-/
import lang.RootLayer
import lang.HcompEv
import lang.ResLift
import lang.AlgClos
import lib.RingTac

namespace RootSeqLayer

open DetChain LibRing LibPoly
open LibInt (intR)
open Found.Mot58 (negR)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open HenselDeg (mk_add)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota theta qred_add qred_neg)
open LocDich (intZT)
open LocFirst (Mn HB)
open NumField (addZ negZ)

theorem qred_val (g : List Int) (a : QT intR intZT g) : qred intR intZT g a.1 = a :=
  PolQuotZ.cg_val intR intZT g a a.1 (PolQuot.cg_refl _ _ a.1)

theorem qred_rep (g : List Int) (a : QT intR intZT g) : qred intR intZT g (mk intR intZT a.1.1) = a := by
  rw [mk_val]
  exact qred_val g a

theorem iota_pow (g : List Int) (L : Nat) : ∀ N : Nat,
    (iota intR intZT g).f (Int.ofNat (L ^ N)) = pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) N
  | 0 => (iota intR intZT g).one
  | N + 1 => by
    show (iota intR intZT g).f (intR.mul (Int.ofNat (L ^ N)) (Int.ofNat L)) = _
    rw [(iota intR intZT g).mul, iota_pow g L N]
    rfl

theorem qred_sub (g p q : List Int) :
    qred intR intZT g (mk intR intZT (addZ p (negZ q)))
      = sub (qRing intR intZT g) (qred intR intZT g (mk intR intZT p)) (qred intR intZT g (mk intR intZT q)) := by
  rw [KronMap.addZ_eq, show negZ q = negR intR q from rfl, mk_add, ResLift.mk_neg intR intZT q, qred_add, qred_neg]
  rfl

theorem eqw_of (G a b : List Int) (m : Int) (h : GalRepW.EqW G m (addZ a (negZ b)) []) : GalRepW.EqW G m a b := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, fun i => ?_⟩
  have e := hu i
  rw [show negZ ([] : List Int) = [] from rfl, ClassEqW.addZ_nil] at e
  exact e

/-- **a compatible root sequence of H in the layer ℤ_ℓ[y]/(G).** -/
theorem root_seq_layer (l' : Nat) (hp : ∀ d, d ∣ (l' + 1 + 1) → d = 1 ∨ d = l' + 1 + 1) (δ w : Nat)
    (hnd : FTAChain.Dv (l' + 1 + 1) w → False) (g H A B E : List Int) (b e' : PolT intR intZT) (n : Nat)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (g ++ [intR.one])) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn l' δ n]) e'))
    (hB : HB l' δ w H A B E) :
    Exists fun r : Nat → List Int => AlgClos.RootSeq (l' + 1 + 1) H (g ++ [intR.one]) r := by
  obtain ⟨u, d0, hS⟩ := RootLayer.root_layer l' hp δ w hnd g H A B E b e' n hH hB
  refine ⟨fun N => (HenselRootC.seqR (qRing intR intZT g) (H.map (iota intR intZT g).f) u
      ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))
      (qRing intR intZT g).zero (qRing intR intZT g).one
      (theta intR intZT g, (qRing intR intZT g).mul ((iota intR intZT g).f (pw intR (Int.ofNat (l' + 1 + 1)) n))
        (qred intR intZT g e'), (qRing intR intZT g).zero, d0) N).1.1.1, fun N => ⟨?_, ?_⟩⟩
  · refine ClassEqW.class_eqw g _ _ ((qRing intR intZT g).mul ((qRing intR intZT g).mul
      ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((qRing intR intZT g).mul
        ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))))
      (HenselRootC.seqR (qRing intR intZT g) (H.map (iota intR intZT g).f) u
        ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))
        (qRing intR intZT g).zero (qRing intR intZT g).one
        (theta intR intZT g, (qRing intR intZT g).mul ((iota intR intZT g).f (pw intR (Int.ofNat (l' + 1 + 1)) n))
          (qred intR intZT g e'), (qRing intR intZT g).zero, d0) N).2.1).1 ?_
    rw [HcompEv.hcomp_ev, qred_rep, (hS N).1, iota_pow g (l' + 1 + 1) N, qred_val]
    lib_ring
  · apply eqw_of
    refine ClassEqW.class_eqw g _ _ ((qRing intR intZT g).neg ((qRing intR intZT g).mul ((qRing intR intZT g).mul
        ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))))
      ((qRing intR intZT g).mul
        (HenselRootC.seqR (qRing intR intZT g) (H.map (iota intR intZT g).f) u
          ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))
          (qRing intR intZT g).zero (qRing intR intZT g).one
          (theta intR intZT g, (qRing intR intZT g).mul ((iota intR intZT g).f (pw intR (Int.ofNat (l' + 1 + 1)) n))
            (qred intR intZT g e'), (qRing intR intZT g).zero, d0) N).2.1 u))).1 ?_
    rw [qred_sub, qred_rep, qred_rep, HenselRootC.seqR_diff, iota_pow g (l' + 1 + 1) N, qred_val]
    lib_ring

end RootSeqLayer

#print axioms RootSeqLayer.qred_val
#print axioms RootSeqLayer.qred_rep
#print axioms RootSeqLayer.iota_pow
#print axioms RootSeqLayer.qred_sub
#print axioms RootSeqLayer.eqw_of
#print axioms RootSeqLayer.root_seq_layer
