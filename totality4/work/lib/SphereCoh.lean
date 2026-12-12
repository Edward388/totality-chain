/-
  lib/SphereCoh.lean — T46 shared library: the cohomology of the boundary of a simplex below the top degree
  (agent1 SC S4d, Poincaré duality for spheres). Δ = v :: Δ' with d + 2 vertices, d ≥ 1; ∂Δ = proper sublists.
    sphere_h0    a 0-cocycle on ∂Δ is constant on the vertices (every edge of Δ lies in ∂Δ)
    sphere_coh   H^0(∂Δ) = constants and H^i(∂Δ) = 0 for 0 < i < d (normalized cochains), in one statement;
                 the top degree H^d(∂Δ) ≅ R through ⟨·, ∂Δ⟩ is lib/SphereFund (sphere_ind, sphere_not_cobd)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeAcyc
import lib.PDSphere

namespace LibSphereCoh
open DetChain LibRing LibSum SimpCup SimpCob LibConeVertex LibNormCochain LibGridCarrier LibConeAcyc LibPDSphere

variable {R : Type} (K : CRing R)

theorem sphere_h0 (v : Nat) (Δ' : List Nat) (hd : 2 < (v :: Δ').length) (θ : List Nat → R)
    (hθ : ∀ ρ, Sub ρ (v :: Δ') → ρ.length = 2 → ρ.length < (v :: Δ').length → cob K 1 θ ρ = K.zero)
    (x : Nat) (hx : List.Mem x (v :: Δ')) : θ [x] = θ [v] :=
  simplex_h0 K v Δ' θ (fun ρ h l => hθ ρ h l (l ▸ hd)) x hx

/-- **cohomology of a sphere below the top degree.** -/
theorem sphere_coh (v : Nat) (Δ' : List Nat) (hd : 2 < (v :: Δ').length) :
    (∀ θ : List Nat → R,
      (∀ ρ, Sub ρ (v :: Δ') → ρ.length = 2 → ρ.length < (v :: Δ').length → cob K 1 θ ρ = K.zero) →
      ∀ x, List.Mem x (v :: Δ') → θ [x] = θ [v]) ∧
    (∀ (i : Nat) (θ : List Nat → R), 1 ≤ i → i + 2 < (v :: Δ').length → Normal K θ →
      (∀ ρ, Sub ρ (v :: Δ') → ρ.length = i + 2 → ρ.length < (v :: Δ').length → cob K (i + 1) θ ρ = K.zero) →
      ∀ σ, Sub σ (v :: Δ') → σ.length = i + 1 → θ σ = cob K i (hc v θ) σ) :=
  ⟨fun θ hθ x hx => sphere_h0 K v Δ' hd θ hθ x hx,
   fun i θ _ hi hn hθ σ hσ hl => sphere_acyc K v Δ' i θ hn hθ σ hσ hl hi⟩

end LibSphereCoh

#print axioms LibSphereCoh.sphere_h0
#print axioms LibSphereCoh.sphere_coh
