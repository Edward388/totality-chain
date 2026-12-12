/-
  lang/SphereHLow — SC_MAP step S4d (Poincaré duality for the Betti Weil cohomology), middle degrees of a sphere on the
  homology side: the reduced homology of ∂Δ vanishes below the top degree. Δ = x :: t; a chain of ∂Δ is supported
  on simplices whose vertices lie in Δ and which have fewer vertices than Δ (the ordered chains of the complex ∂Δ).
  For an n-cycle γ of ∂Δ (simplices with n + 1 vertices, ⟨ψ, ∂γ⟩ = 0 for all ψ) with n + 2 ≤ |t|, the cone
  x ∗ γ (lib/ConeVertex.conec) is again a chain of ∂Δ (n + 2 < |Δ| vertices) and
      ⟨φ, γ⟩ = ⟨φ, ∂(x ∗ γ)⟩   for every cochain φ,                                              (sphere_hlow)
  so γ is a boundary in ∂Δ: H_n(∂Δ) = 0 for 0 ≤ n < d in the paired form (reduced for n = 0 through the cycle
  condition on ∂γ). With lang/SphereLow (H^i = 0 for i < d) and lang/SphereCap, lang/SphereCap0 (degrees d and 0),
  cap with [∂Δ] is an isomorphism H^i(∂Δ) → H_(d−i)(∂Δ) in every degree: Poincaré duality of the sphere.
    AllIn, memB_head, allIn_cons, mem_conec, sphere_hlow
  Lean 4 core plus lang/SphereCap, lib/ConeVertex; proofs by hand (lib_ring), no axioms.
-/
import lang.SphereCap
import lib.ConeVertex

namespace SphereHLow

open DetChain LibSum SimpCup SimpCob SphereTop LibSimpCap LibConeVertex

/-- every vertex of σ is a vertex of Δ. -/
def AllIn (σ Δ : List Nat) : Prop := ∀ v, v ∈ σ → memB v Δ = true

theorem memB_head (x : Nat) (t : List Nat) : memB x (x :: t) = true := by
  show cond (Nat.beq x x) true (memB x t) = true
  rw [LibSphereFund.nat_beq_refl x]
  rfl

theorem allIn_cons (x : Nat) (t σ : List Nat) (h : AllIn σ (x :: t)) : AllIn (x :: σ) (x :: t) := fun v hv => by
  cases hv with
  | head => exact memB_head x t
  | tail _ h2 => exact h v h2

section
variable {R : Type} (K : CRing R)

theorem mem_conec (x : Nat) (γ : Chn R) (e : List Nat × R) (he : e ∈ conec x γ) :
    Exists fun e0 => e0 ∈ γ ∧ e = (x :: e0.1, e0.2) :=
  SphereCap.mem_map_ex' _ e γ he

/-- **reduced homology of the sphere vanishes below the top degree.** -/
theorem sphere_hlow (x : Nat) (t : List Nat) (n : Nat) (hn : n + 2 ≤ t.length) (γ : Chn R)
    (hsupp : ∀ e, e ∈ γ → AllIn e.1 (x :: t) ∧ e.1.length = n + 1)
    (hcyc : ∀ ψ : List Nat → R, ev K ψ (bdc K n γ) = K.zero) :
    (∀ e, e ∈ conec x γ → AllIn e.1 (x :: t) ∧ e.1.length = n + 2 ∧ e.1.length < (x :: t).length) ∧
    ∀ φ : List Nat → R, ev K φ γ = ev K φ (bdc K (n + 1) (conec x γ)) := by
  refine And.intro (fun e he => ?_) (fun φ => ?_)
  · obtain ⟨e0, h0, ee⟩ := mem_conec x γ e he
    obtain ⟨hin, hl⟩ := hsupp e0 h0
    rw [ee]
    refine ⟨allIn_cons x t e0.1 hin, congrArg Nat.succ hl, ?_⟩
    show e0.1.length + 1 < t.length + 1
    rw [hl]
    exact Nat.succ_lt_succ hn
  · have e1 := ev_cone K x n φ γ
    rw [hcyc (hc x φ)] at e1
    rw [ev_bd]
    exact e1.symm.trans (by lib_ring)

end

end SphereHLow

#print axioms SphereHLow.AllIn
#print axioms SphereHLow.memB_head
#print axioms SphereHLow.allIn_cons
#print axioms SphereHLow.mem_conec
#print axioms SphereHLow.sphere_hlow
