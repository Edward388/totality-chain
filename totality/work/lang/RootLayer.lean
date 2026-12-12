/-
  lang/RootLayer — a root of the global splitting polynomial H in the local layer ℤ[y]/(G) (LGL P2d-0, T4,
  Tr23f-3g, K7a-2). Let ℓ = l′ + 2 be prime, d = ℓ^δ w with ℓ ∤ w, H ∈ ℤ[x] with A H + B H′ = d + ℓ^(2δ+1) E
  (LocFirst.HB), and G = g ++ [1] with H = G b + M_n e′ (LocFirst.Concl). In R = ℤ[y]/(G) (lang/PolQuotZ,
  θ = class of y): H(θ) = ι(M_n) e′(θ) = ι(ℓ^(2δ+1)) (ι(ℓ^n) e′(θ)) and the Bézout identity holds at θ, so
  lang/RootInit starts Newton's method at θ: the explicit sequence satisfies HenselRootC.InvR for H at every scale
  ℓ^k (root_layer) — a compatible sequence of roots of H in the layer.
    iota_M0, iota_Mn, hv_layer, root_layer
  Lean 4 core plus lang/RootInit, lang/LocFirst, lang/AdjRootZ, lang/SepUnit; proofs by hand (lib_ring), no axioms.
-/
import lang.RootInit
import lang.LocFirst
import lang.AdjRootZ
import lang.SepUnit
import lib.RingTac

namespace RootLayer

open DetChain LibRing LibPoly HenselPoly
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota theta ev_class theta_root qred_add qred_mul)
open LocDich (intZT pow_add')
open LocFirst (Mn HB)

/-- ι(ℓ^(2δ+1)) = c (1 (c l)) with c = ι(ℓ^δ), l = ι(ℓ). -/
theorem iota_M0 (g : List Int) (l' δ : Nat) :
    (iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1)))
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
        ((qRing intR intZT g).mul (qRing intR intZT g).one
          ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
            ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))))) := by
  have h1 : (l' + 1 + 1) ^ (δ + δ + 1) = (l' + 1 + 1) ^ δ * ((l' + 1 + 1) ^ δ * (l' + 1 + 1)) :=
    pow_add' (l' + 1 + 1) δ (δ + 1)
  rw [h1]
  show (iota intR intZT g).f (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ))
      (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1)))) = _
  rw [(iota intR intZT g).mul, (iota intR intZT g).mul]
  lib_ring

/-- ι(M_n) = ι(ℓ^(2δ+1)) ι(ℓ^n). -/
theorem iota_Mn (g : List Int) (l' δ n : Nat) :
    (iota intR intZT g).f (Mn l' δ n)
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1))))
        ((iota intR intZT g).f (pw intR (Int.ofNat (l' + 1 + 1)) n)) := by
  rw [← (iota intR intZT g).mul, LocFirst.mn_eq l' δ n]

/-- H(θ) = ι(ℓ^(2δ+1)) (ι(ℓ^n) e′(θ)). -/
theorem hv_layer (g H : List Int) (b e' : PolT intR intZT) (l' δ n : Nat)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (g ++ [intR.one])) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn l' δ n]) e')) :
    ev (qRing intR intZT g) (H.map (iota intR intZT g).f) (theta intR intZT g)
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1))))
        ((qRing intR intZT g).mul ((iota intR intZT g).f (pw intR (Int.ofNat (l' + 1 + 1)) n)) (qred intR intZT g e')) := by
  have hG : qred intR intZT g (mk intR intZT (g ++ [intR.one])) = (qRing intR intZT g).zero :=
    (ev_class intR intZT g (g ++ [intR.one])).symm.trans (theta_root intR intZT g)
  rw [ev_class, hH, qred_add, qred_mul, qred_mul, hG]
  show (qRing intR intZT g).add ((qRing intR intZT g).mul (qRing intR intZT g).zero (qred intR intZT g b))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Mn l' δ n)) (qred intR intZT g e')) = _
  rw [iota_Mn g l' δ n]
  lib_ring

/-- **a root sequence of H in ℤ[y]/(G).** -/
theorem root_layer (l' : Nat) (hp : ∀ d, d ∣ (l' + 1 + 1) → d = 1 ∨ d = l' + 1 + 1) (δ w : Nat)
    (hnd : FTAChain.Dv (l' + 1 + 1) w → False) (g H A B E : List Int) (b e' : PolT intR intZT) (n : Nat)
    (hH : mk intR intZT H = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (g ++ [intR.one])) b)
      ((polRing intR intZT).mul (mk intR intZT [Mn l' δ n]) e'))
    (hB : HB l' δ w H A B E) :
    Exists fun u : QT intR intZT g => Exists fun d0 : QT intR intZT g => ∀ k,
      HenselRootC.InvR (qRing intR intZT g) (H.map (iota intR intZT g).f) u
        ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))
        (qRing intR intZT g).zero (qRing intR intZT g).zero
        ((qRing intR intZT g).mul (qRing intR intZT g).one (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))) k))
        (HenselRootC.seqR (qRing intR intZT g) (H.map (iota intR intZT g).f) u
          ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ))) ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))
          (qRing intR intZT g).zero (qRing intR intZT g).one
          (theta intR intZT g, (qRing intR intZT g).mul ((iota intR intZT g).f (pw intR (Int.ofNat (l' + 1 + 1)) n))
            (qred intR intZT g e'), (qRing intR intZT g).zero, d0) k) := by
  obtain ⟨a', k', hu⟩ := ValSplit.unit_mod (l' + 1 + 1) w hp hnd
  have hv := hv_layer g H b e' l' δ n hH
  rw [iota_M0 g l' δ] at hv
  have hBq := congrArg (qred intR intZT g) hB
  rw [qred_add, qred_mul, qred_mul, qred_add, qred_mul] at hBq
  have hder : ev (qRing intR intZT g) (derivP (qRing intR intZT g) (H.map (iota intR intZT g).f)) (theta intR intZT g)
      = qred intR intZT g (mk intR intZT (derivP intR H)) := by
    rw [SepUnit.derivP_map intR (qRing intR intZT g) (iota intR intZT g) H, ev_class]
  have hb : (qRing intR intZT g).add ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT A))
        (ev (qRing intR intZT g) (H.map (iota intR intZT g).f) (theta intR intZT g)))
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT B))
        (ev (qRing intR intZT g) (derivP (qRing intR intZT g) (H.map (iota intR intZT g).f)) (theta intR intZT g)))
      = (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
          ((iota intR intZT g).f (Int.ofNat w)))
        ((qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
          ((qRing intR intZT g).mul (qRing intR intZT g).one
            ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat ((l' + 1 + 1) ^ δ)))
              ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1)))))) (qred intR intZT g (mk intR intZT E))) := by
    rw [hder, ev_class, ← iota_M0 g l' δ, ← (iota intR intZT g).mul]
    exact hBq
  have hw : (qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f a') ((iota intR intZT g).f (Int.ofNat w)))
      ((qRing intR intZT g).mul ((iota intR intZT g).f k') ((iota intR intZT g).f (Int.ofNat (l' + 1 + 1))))
      = (qRing intR intZT g).one := by
    rw [← (iota intR intZT g).mul, ← (iota intR intZT g).mul, ← (iota intR intZT g).add, ← (iota intR intZT g).one]
    exact congrArg (iota intR intZT g).f hu
  exact ⟨_, _, RootInit.root_seq (qRing intR intZT g) (H.map (iota intR intZT g).f) (theta intR intZT g) _ _ _ _
    _ _ _ _ _ _ hv hb hw⟩

end RootLayer

#print axioms RootLayer.iota_M0
#print axioms RootLayer.iota_Mn
#print axioms RootLayer.hv_layer
#print axioms RootLayer.root_layer
