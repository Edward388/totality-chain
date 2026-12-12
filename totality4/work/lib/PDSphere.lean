/-
  lib/PDSphere.lean — T46 shared library: the middle cohomology of the boundary of a simplex vanishes
  (agent1 SC S4d, Poincaré duality for spheres). Δ = v :: Δ' with d + 2 vertices; ∂Δ consists of the proper
  sublists. A normalized i-cochain θ with δθ = 0 on the proper faces with i + 2 vertices is, for 0 ≤ i < d,
  the coboundary of the cone cochain θ_v = θ(v :: ·) on every i-face of Δ: H^i(∂Δ) = 0 for 0 < i < d.
    cone_face_zero   δθ(v :: σ) = 0 for every face σ with i + 1 vertices (i < d)
    sphere_acyc      θ σ = δ(θ_v) σ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridCarrier
import lib.NormCochain

namespace LibPDSphere
open DetChain LibRing LibSum SimpCup SimpCob LibConeVertex LibNormCochain LibGridCarrier

variable {R : Type} (K : CRing R)

theorem cone_face_zero (v : Nat) (Δ' : List Nat) (i : Nat) (θ : List Nat → R) (hn : Normal K θ)
    (hθ : ∀ ρ, Sub ρ (v :: Δ') → ρ.length = i + 2 → ρ.length < (v :: Δ').length → cob K (i + 1) θ ρ = K.zero)
    (σ : List Nat) (hσ : Sub σ (v :: Δ')) (hl : σ.length = i + 1) (hi : i + 2 < (v :: Δ').length) :
    cob K (i + 1) θ (v :: σ) = K.zero := by
  cases hσ with
  | nil => exact nomatch hl
  | cons _ h' =>
    rename_i σ''
    exact cob_deg K (i + 1) θ hn (Deg.here v σ'') (Nat.le_of_eq (congrArg Nat.succ hl))
  | skip _ h' =>
    have hl2 : (v :: σ).length = i + 2 := congrArg Nat.succ hl
    exact hθ (v :: σ) (Sub.cons v h') hl2 (hl2 ▸ hi)

/-- **cocycles on the boundary of a simplex are coboundaries below the top degree.** -/
theorem sphere_acyc (v : Nat) (Δ' : List Nat) (i : Nat) (θ : List Nat → R) (hn : Normal K θ)
    (hθ : ∀ ρ, Sub ρ (v :: Δ') → ρ.length = i + 2 → ρ.length < (v :: Δ').length → cob K (i + 1) θ ρ = K.zero)
    (σ : List Nat) (hσ : Sub σ (v :: Δ')) (hl : σ.length = i + 1) (hi : i + 2 < (v :: Δ').length) :
    θ σ = cob K i (hc v θ) σ := by
  have e := cone_htpy K v i θ σ
  rw [cone_face_zero K v Δ' i θ hn hθ σ hσ hl hi] at e
  rw [← e]; lib_ring

end LibPDSphere

#print axioms LibPDSphere.cone_face_zero
#print axioms LibPDSphere.sphere_acyc
