/-
  lib/TransferStep.lean — T46 shared library: one step of moving the values of a top cochain along a shared face
  (agent1 SC S4c). F is the i-th face of σ and the j-th face of τ and no other face of σ, τ (or of any other
  simplex ρ considered) equals F. With c = φ(σ)(−1)^i and φ' = φ − c δ(1_F):
    cob_ind_none     no face of ρ is F ⇒ δ(1_F)(ρ) = 0
    step_sigma       φ'(σ) = 0
    step_tau         φ'(τ) = φ(τ) − φ(σ)(−1)^i(−1)^j
    step_other       φ'(ρ) = φ(ρ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SumOne
import lib.CapCohom

namespace LibTransferStep
open DetChain LibRing LibSum SimpCup SimpCob LibSphereFund LibSumOne

variable {R : Type} (K : CRing R)

theorem cob_ind_none (d : Nat) (F ρ : List Nat) (h : ∀ k, k < d + 1 → lbeq (del ρ k) F = false) :
    cob K d (ind K F) ρ = K.zero :=
  (sum_ext_lt K _ (fun _ => K.zero) (d + 1) (fun k hk => by
    show K.mul (sg K k) (cond (lbeq (del ρ k) F) K.one K.zero) = K.zero
    rw [h k hk]; show K.mul (sg K k) K.zero = K.zero; lib_ring)).trans (sum_zero (toSemi K) (rng (d + 1)))

/-- The cochain after one step. -/
def stepC (d i : Nat) (F σ : List Nat) (φ : List Nat → R) : List Nat → R :=
  fun ρ => sub K (φ ρ) (K.mul (K.mul (φ σ) (sg K i)) (cob K d (ind K F) ρ))

theorem step_sigma (d i : Nat) (F σ : List Nat) (φ : List Nat → R) (hi : i < d + 1) (h1 : lbeq (del σ i) F = true)
    (h0 : ∀ k, k < d + 1 → Nat.beq k i = false → lbeq (del σ k) F = false) : stepC K d i F σ φ σ = K.zero := by
  show sub K (φ σ) (K.mul (K.mul (φ σ) (sg K i)) (cob K d (ind K F) σ)) = K.zero
  rw [cob_ind_face K d i F σ hi h1 h0]
  rw [show K.mul (K.mul (φ σ) (sg K i)) (sg K i) = K.mul (φ σ) (K.mul (sg K i) (sg K i)) by lib_ring,
    LibCapCohom.sg_sq]
  unfold sub; lib_ring

theorem step_tau (d i j : Nat) (F σ τ : List Nat) (φ : List Nat → R) (hj : j < d + 1) (h1 : lbeq (del τ j) F = true)
    (h0 : ∀ k, k < d + 1 → Nat.beq k j = false → lbeq (del τ k) F = false) :
    stepC K d i F σ φ τ = sub K (φ τ) (K.mul (K.mul (φ σ) (sg K i)) (sg K j)) := by
  show sub K (φ τ) (K.mul (K.mul (φ σ) (sg K i)) (cob K d (ind K F) τ)) = _
  rw [cob_ind_face K d j F τ hj h1 h0]

theorem step_other (d i : Nat) (F σ ρ : List Nat) (φ : List Nat → R) (h : ∀ k, k < d + 1 → lbeq (del ρ k) F = false) :
    stepC K d i F σ φ ρ = φ ρ := by
  show sub K (φ ρ) (K.mul (K.mul (φ σ) (sg K i)) (cob K d (ind K F) ρ)) = φ ρ
  rw [cob_ind_none K d F ρ h]; unfold sub; lib_ring

/-- φ and the step differ by a coboundary. -/
theorem step_cobd (d i : Nat) (F σ : List Nat) (φ : List Nat → R) (ρ : List Nat) :
    φ ρ = K.add (stepC K d i F σ φ ρ) (cob K d (fun τ => K.mul (K.mul (φ σ) (sg K i)) (ind K F τ)) ρ) := by
  have e : cob K d (fun τ => K.mul (K.mul (φ σ) (sg K i)) (ind K F τ)) ρ
      = K.mul (K.mul (φ σ) (sg K i)) (cob K d (ind K F) ρ) := by
    show sum (toSemi K) (fun k => K.mul (sg K k) (K.mul (K.mul (φ σ) (sg K i)) (ind K F (del ρ k)))) (rng (d + 1))
      = K.mul (K.mul (φ σ) (sg K i)) (sum (toSemi K) (fun k => K.mul (sg K k) (ind K F (del ρ k))) (rng (d + 1)))
    refine Eq.trans ?_ (mul_sum (toSemi K) (K.mul (φ σ) (sg K i)) (fun k => K.mul (sg K k) (ind K F (del ρ k))) _).symm
    exact sum_ext (toSemi K) _ _ (fun k => by
      show K.mul (sg K k) (K.mul (K.mul (φ σ) (sg K i)) (ind K F (del ρ k)))
        = K.mul (K.mul (φ σ) (sg K i)) (K.mul (sg K k) (ind K F (del ρ k))); lib_ring) _
  rw [e]; show φ ρ = K.add (sub K (φ ρ) _) _; unfold sub; lib_ring

end LibTransferStep

#print axioms LibTransferStep.cob_ind_none
#print axioms LibTransferStep.step_sigma
#print axioms LibTransferStep.step_tau
#print axioms LibTransferStep.step_other
#print axioms LibTransferStep.step_cobd
