/-
  lang/LayerHz — the global numerator relation evaluated along the layer root sequence (LGL P2d-0, T4, Tr23f-3g,
  K7c, MG9c-8d2). In the layer R = ℤ[y]/(G) let φ_ρ : ℤ[x] → R be evaluation at ρ (lang/EvalNorm.evH through ι).
  For a global relation in ℤ[x] with integer coefficients and denominator D = U ℓ^k,
      hq(P; D) = s · H        (lang/QuotRel.rel_lift),
  and approximate roots ρ_M of H in R with H(ρ_M) = ℓ^M E_M and ρ_(M+1) = ρ_M + ℓ^M e_M, the numerators
  z_N = φ_(ρ_M)(P) at M = k(n+1) + N satisfy
      hq(z_N; U ℓ^k) = (ℓ^k)^(n+1) ℓ^N E′_N                                                     (layer_hz)
      z_(N+1) = z_N + ℓ^(k+N) e′_N                                                               (layer_hzs)
  the hypotheses hz, hzs of lang/LayerRootSeq.conj_layer_root_seq (precision shifted by k(n+1)).
    phi, phi_C, map_C, phi_cong, pw_split, layer_hz, layer_hzs
  Lean 4 core plus lang/LayerRootSeq, lang/EvalNorm, lang/QuotRel; proofs by hand (lib_ring), no axioms.
-/
import lang.LayerRootSeq
import lang.EvalNorm
import lang.QuotRel
import lib.RingTac

namespace LayerHz

open DetChain LibRing HomVal
open LibInt (intR)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open LocDich (intZT)

/-- evaluation ℤ[x] → ℤ[y]/(G) at ρ. -/
def phi (g : List Int) (ρ : QT intR intZT g) : RHom (polRing intR intZT) (qRing intR intZT g) :=
  EvalNorm.evH intR (qRing intR intZT g) (iota intR intZT g) intZT ρ

theorem phi_C (g : List Int) (ρ : QT intR intZT g) (c : Int) : (phi g ρ).f (mk intR intZT [c]) = (iota intR intZT g).f c :=
  FactorRoot.EV_C intR (qRing intR intZT g) (iota intR intZT g) intZT ρ c

theorem map_C (g : List Int) (ρ : QT intR intZT g) : ∀ Cs : List Int,
    (Cs.map (fun c => mk intR intZT [c])).map (phi g ρ).f = Cs.map (iota intR intZT g).f
  | [] => rfl
  | c :: Cs => by
    show (phi g ρ).f (mk intR intZT [c]) :: (Cs.map (fun c => mk intR intZT [c])).map (phi g ρ).f
      = (iota intR intZT g).f c :: Cs.map (iota intR intZT g).f
    rw [phi_C, map_C g ρ Cs]

/-- **evaluation is compatible with congruent points.** -/
theorem phi_cong (g : List Int) (ρ ρ' m e : QT intR intZT g)
    (h : ρ' = (qRing intR intZT g).add ρ ((qRing intR intZT g).mul m e)) (P : PolT intR intZT) :
    Exists fun E : QT intR intZT g =>
      (phi g ρ').f P = (qRing intR intZT g).add ((phi g ρ).f P) ((qRing intR intZT g).mul m E) := by
  rw [h]
  exact ConjSeq.ev_cong (qRing intR intZT g) ρ m e (P.1.map (iota intR intZT g).f)

theorem pw_split {R : Type} (K : CRing R) (l : R) (k n N : Nat) :
    pw K l (k * (n + 1) + N) = K.mul (pw K l (k + N)) (pw K l (k * n)) := by
  show pw K l (k * n + k + N) = _
  rw [pw_add' K l (k * n + k) N, pw_add' K l (k * n) k, pw_add' K l k N]
  lib_ring

/-- **the numerators along the layer root sequence satisfy the homogenised relation.** -/
theorem layer_hz (g h : List Int) (L k : Nat) (U D C0 : Int) (Cs : List Int) (P s : PolT intR intZT)
    (hrel : hq (polRing intR intZT) P (mk intR intZT [D]) 0 ((C0 :: Cs).map (fun c => mk intR intZT [c]))
      (polRing intR intZT).one = (polRing intR intZT).mul s (Gm intR intZT h))
    (hD : (iota intR intZT g).f D
      = (qRing intR intZT g).mul ((iota intR intZT g).f U) (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) k))
    (ρ : Nat → QT intR intZT g)
    (hρ : ∀ M, Exists fun E : QT intR intZT g => (phi g (ρ M)).f (Gm intR intZT h)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) M) E) :
    ∀ N, Exists fun E' : QT intR intZT g =>
      hq (qRing intR intZT g) ((phi g (ρ (k * (Cs.length + 1) + N))).f P)
          ((qRing intR intZT g).mul ((iota intR intZT g).f U)
            (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) k)) 0
          ((C0 :: Cs).map (iota intR intZT g).f) (qRing intR intZT g).one
        = (qRing intR intZT g).mul
            (pw (qRing intR intZT g) (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) k)
              ((Cs.map (iota intR intZT g).f).length + 1))
            ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) N) E') := by
  intro N
  obtain ⟨EM, hEM⟩ := hρ (k * (Cs.length + 1) + N)
  have hrel' : hq (polRing intR intZT) P (mk intR intZT [D]) 0 (mk intR intZT [C0] :: Cs.map (fun c => mk intR intZT [c]))
      (polRing intR intZT).one = (polRing intR intZT).mul (Gm intR intZT h) s :=
    hrel.trans ((polRing intR intZT).mul_comm _ _)
  have hd : (phi g (ρ (k * (Cs.length + 1) + N))).f (mk intR intZT [D])
      = (qRing intR intZT g).mul ((iota intR intZT g).f U)
          (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) k) := by
    rw [phi_C]
    exact hD
  have hlen : (Cs.map (fun c => mk intR intZT [c])).length = Cs.length := KronMap.len_map _ Cs
  have hH : (phi g (ρ (k * (Cs.length + 1) + N))).f (Gm intR intZT h)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L))
          (k * ((Cs.map (fun c => mk intR intZT [c])).length + 1) + N)) EM := by
    rw [hlen]
    exact hEM
  have e := HqMap.rel_transfer (polRing intR intZT) (qRing intR intZT g) (phi g (ρ (k * (Cs.length + 1) + N)))
    P (mk intR intZT [D]) (Gm intR intZT h) s (mk intR intZT [C0]) (Cs.map (fun c => mk intR intZT [c]))
    ((iota intR intZT g).f U) ((iota intR intZT g).f (Int.ofNat L)) EM k N hrel' hd hH
  rw [phi_C, map_C] at e
  exact ⟨_, e⟩

/-- **the numerators along the layer root sequence are compatible.** -/
theorem layer_hzs (g : List Int) (L k n : Nat) (P : PolT intR intZT) (ρ : Nat → QT intR intZT g)
    (hρs : ∀ M, Exists fun e : QT intR intZT g => ρ (M + 1) = (qRing intR intZT g).add (ρ M)
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) M) e)) :
    ∀ N, Exists fun e' : QT intR intZT g =>
      (phi g (ρ (k * (n + 1) + (N + 1)))).f P = (qRing intR intZT g).add ((phi g (ρ (k * (n + 1) + N))).f P)
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) (k + N)) e') := by
  intro N
  obtain ⟨eM, heM⟩ := hρs (k * (n + 1) + N)
  obtain ⟨E, hE⟩ := phi_cong g (ρ (k * (n + 1) + N)) (ρ (k * (n + 1) + N + 1)) _ _ heM P
  refine ⟨(qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat L)) (k * n)) E, ?_⟩
  show (phi g (ρ (k * (n + 1) + N + 1))).f P = _
  rw [hE, pw_split (qRing intR intZT g) _ k n N]
  lib_ring

end LayerHz

#print axioms LayerHz.phi
#print axioms LayerHz.phi_C
#print axioms LayerHz.map_C
#print axioms LayerHz.phi_cong
#print axioms LayerHz.pw_split
#print axioms LayerHz.layer_hz
#print axioms LayerHz.layer_hzs
