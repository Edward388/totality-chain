/-
  lib/CupSphere.lean — T46 shared library: products of positive-degree classes on the boundary of a simplex vanish
  below the top degree (agent1 SC S4d). Δ = v :: Δ'; θ a normalized (i+1)-cocycle on ∂Δ (i + 3 < |Δ|), ψ a q-cocycle:
  on every proper face σ with i + q + 2 vertices,  θ ∪ ψ = δ(θ_v ∪ ψ).
    sub_trans      sublists of sublists
    cup_sphere     (θ ∪_(i+1) ψ)(σ) = δ(θ_v ∪_i ψ)(σ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PDSphere
import lib.CupCohom
import lib.CrossCup

namespace LibCupSphere
open DetChain LibRing LibSum SimpCup SimpCob LibConeVertex LibNormCochain LibGridCarrier LibPDSphere LibCupCohom
  LibCrossCup

theorem sub_trans : ∀ {a b c : List Nat}, Sub a b → Sub b c → Sub a c
  | _, _, c, Sub.nil _, _ => Sub.nil c
  | _, _, _, h, Sub.skip y h2 => Sub.skip y (sub_trans h h2)
  | _, _, _, Sub.cons _ h1, Sub.cons _ h2 => Sub.cons _ (sub_trans h1 h2)
  | _, _, _, Sub.skip _ h1, Sub.cons _ h2 => Sub.skip _ (sub_trans h1 h2)

variable {R : Type} (K : CRing R)

/-- **cup products of positive-degree classes on a sphere are coboundaries below the top.** -/
theorem cup_sphere (v : Nat) (Δ' : List Nat) (i q : Nat) (θ ψ : List Nat → R) (hn : Normal K θ)
    (hθ : ∀ ρ, Sub ρ (v :: Δ') → ρ.length = i + 3 → ρ.length < (v :: Δ').length → cob K (i + 2) θ ρ = K.zero)
    (hψ : ∀ τ, cob K (q + 1) ψ τ = K.zero) (hi : i + 3 < (v :: Δ').length)
    (σ : List Nat) (hσ : Sub σ (v :: Δ')) (hl : i + 2 ≤ σ.length) :
    cup K (i + 1) θ ψ σ = cob K (i + 1 + q) (cup K i (hc v θ) ψ) σ := by
  have hsub : Sub (σ.take (i + 2)) (v :: Δ') := sub_trans (sub_take (i + 2) σ) hσ
  have hlen : (σ.take (i + 2)).length = i + 2 := take_len (i + 2) σ hl
  have e : θ (σ.take (i + 2)) = cob K (i + 1) (hc v θ) (σ.take (i + 2)) :=
    sphere_acyc K v Δ' (i + 1) θ hn hθ _ hsub hlen hi
  have e2 : cup K (i + 1) θ ψ σ = cup K (i + 1) (cob K (i + 1) (hc v θ)) ψ σ := by
    show K.mul (θ (σ.take (i + 1 + 1))) (ψ (σ.drop (i + 1)))
      = K.mul (cob K (i + 1) (hc v θ) (σ.take (i + 1 + 1))) (ψ (σ.drop (i + 1)))
    rw [e]
  rw [e2]
  exact cup_cobd_l K i q (hc v θ) ψ hψ σ

end LibCupSphere

#print axioms LibCupSphere.sub_trans
#print axioms LibCupSphere.cup_sphere
