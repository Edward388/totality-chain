/-
  lang/LayerRho — the layer root sequence read as ring identities, and the conjugate root sequence assembled
  (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-8d3). For a compatible root sequence r of the monic H = h ++ [1] in
  ℤ_ℓ[y]/(G) (AlgClos.RootSeq, as lang/RootSeqLayer gives it), the classes ρ_M of r M satisfy
      H(ρ_M) = ℓ^M E_M,    ρ_(M+1) = ρ_M + ℓ^M e_M                                    (rho_root, rho_step)
  by lang/EqwClass (quotients computed, not chosen). Feeding them to lang/LayerHz and
  lang/LayerRootSeq.conj_layer_root_seq: a global numerator relation hq(P; U ℓ^k) = s H with constant coefficients
  C0 :: Cs, inverses u′_N of U modulo ℓ^N and the integrality of the layer at ℓ give a compatible root sequence of
  the conjugate polynomial rv(C0 :: Cs) ++ [1] in the same layer                                   (conj_seq)
    pow_pos', rho_root, rho_step, conj_seq
  Lean 4 core plus lang/LayerHz, lang/EqwClass; proofs by hand, no axioms.
-/
import lang.LayerHz
import lang.EqwClass

namespace LayerRho

open DetChain LibRing HomVal
open LibInt (intR)
open LibPoly (ev)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open LocDich (intZT)
open HqEv (rv)

theorem pow_pos' (a : Nat) : ∀ M : Nat, 0 < (a + 1) ^ M
  | 0 => Nat.zero_lt_one
  | M + 1 => Nat.mul_pos (pow_pos' a M) (Nat.succ_pos a)

/-- **H(ρ_M) ≡ 0 modulo ℓ^M as a ring identity.** -/
theorem rho_root (g h : List Int) (l' : Nat) (r : Nat → List Int)
    (hr : AlgClos.RootSeq (l' + 2) (h ++ [intR.one]) (g ++ [intR.one]) r) (M : Nat) :
    Exists fun E : QT intR intZT g => (LayerHz.phi g (qred intR intZT g (mk intR intZT (r M)))).f (Gm intR intZT h)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) M) E := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_class g (GalFin.hcomp (h ++ [intR.one]) (r M) 1) ((l' + 2) ^ M) (pow_pos' (l' + 1) M)
    (hr M).1
  refine ⟨qred intR intZT g y, ?_⟩
  have e1 : (LayerHz.phi g (qred intR intZT g (mk intR intZT (r M)))).f (Gm intR intZT h)
      = ev (qRing intR intZT g) ((h ++ [intR.one]).map (iota intR intZT g).f) (qred intR intZT g (mk intR intZT (r M))) :=
    FactorRoot.EV_mk intR (qRing intR intZT g) (iota intR intZT g) intZT _ (h ++ [intR.one])
  rw [e1, ← HcompEv.hcomp_ev, hy, RootSeqLayer.iota_pow g (l' + 2) M]

/-- **ρ_(M+1) ≡ ρ_M modulo ℓ^M as a ring identity.** -/
theorem rho_step (g h : List Int) (l' : Nat) (r : Nat → List Int)
    (hr : AlgClos.RootSeq (l' + 2) (h ++ [intR.one]) (g ++ [intR.one]) r) (M : Nat) :
    Exists fun e : QT intR intZT g => qred intR intZT g (mk intR intZT (r (M + 1)))
      = (qRing intR intZT g).add (qred intR intZT g (mk intR intZT (r M)))
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) M) e) := by
  obtain ⟨y, hy⟩ := EqwClass.eqw_sub g (r (M + 1)) (r M) ((l' + 2) ^ M) (pow_pos' (l' + 1) M) (hr M).2
  rw [RootSeqLayer.iota_pow g (l' + 2) M] at hy
  exact ⟨qred intR intZT g y, hy⟩

/-- **the conjugate root sequence in the layer.** -/
theorem conj_seq (g h : List Int) (l' k : Nat) (U D C0 : Int) (Cs : List Int) (P s : PolT intR intZT)
    (r : Nat → List Int) (hr : AlgClos.RootSeq (l' + 2) (h ++ [intR.one]) (g ++ [intR.one]) r)
    (hrel : hq (polRing intR intZT) P (mk intR intZT [D]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
      (polRing intR intZT).one = (polRing intR intZT).mul s (Gm intR intZT h))
    (hD : (iota intR intZT g).f D = (qRing intR intZT g).mul ((iota intR intZT g).f U)
      (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) k))
    (IC : ∀ (z c c0 : QT intR intZT g) (cs : List (QT intR intZT g)),
      hq (qRing intR intZT g) z ((iota intR intZT g).f (Int.ofNat (l' + 2))) 0 (c0 :: cs) (qRing intR intZT g).one
        = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) (cs.length + 1)) c →
      Exists fun a : QT intR intZT g => z = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (l' + 2))) a)
    (u' : Nat → QT intR intZT g)
    (hu : ∀ N, Exists fun t : QT intR intZT g => (qRing intR intZT g).mul (u' N) ((iota intR intZT g).f U)
      = (qRing intR intZT g).add (qRing intR intZT g).one
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) N) t)) :
    AlgClos.RootSeq (l' + 2) (rv (C0 :: Cs) ++ [intR.one]) (g ++ [intR.one])
      (fun N => ((qRing intR intZT g).mul (u' N) (ConjRootSeq.dvk (LayerDiv.dvL g (l' + 2)) k
        ((LayerHz.phi g (qred intR intZT g (mk intR intZT (r (k * (Cs.length + 1) + N))))).f P))).1.1) :=
  LayerRootSeq.conj_layer_root_seq g l' k IC ((iota intR intZT g).f U) C0 Cs
    (fun N => (LayerHz.phi g (qred intR intZT g (mk intR intZT (r (k * (Cs.length + 1) + N))))).f P) u'
    (LayerHz.layer_hz g h (l' + 2) k U D C0 Cs P s hrel hD (fun M => qred intR intZT g (mk intR intZT (r M)))
      (rho_root g h l' r hr))
    (LayerHz.layer_hzs g (l' + 2) k Cs.length P (fun M => qred intR intZT g (mk intR intZT (r M)))
      (rho_step g h l' r hr))
    hu

end LayerRho

#print axioms LayerRho.pow_pos'
#print axioms LayerRho.rho_root
#print axioms LayerRho.rho_step
#print axioms LayerRho.conj_seq
