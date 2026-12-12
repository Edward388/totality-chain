/-
  lib/CapCohom.lean — T46 shared library: the cap product on (co)homology classes and its associativity
  (agent1 SC S4d; lib/SimpCap). Chain statements are in paired form: γ is a cycle when ⟨ψ, ∂γ⟩ = 0 for all ψ.
    sg_sq             (−1)^p (−1)^p = 1
    cap_assoc         ⟨χ, (γ ∩_p φ) ∩_q ψ⟩ = ⟨χ, γ ∩_(q+p) (φ ∪_p ψ)⟩
    cap_cycle         γ cycle, φ cocycle ⇒ γ ∩_p φ is a cycle
    cap_cobd          γ cycle ⇒ ⟨ψ, γ ∩_p δχ⟩ = −(−1)^p ⟨δψ, γ ∩_p χ⟩   (zero on cocycles ψ: a boundary)
    cap_bdry          φ cocycle ⇒ ⟨ψ, ∂β ∩_p φ⟩ = (−1)^p ⟨δψ, β ∩_p φ⟩   (zero on cocycles ψ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCap

namespace LibCapCohom
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap

variable {R : Type} (K : CRing R)

theorem sg_sq : ∀ p, K.mul (sg K p) (sg K p) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | p + 1 => by
    show K.mul (K.neg (sg K p)) (K.neg (sg K p)) = K.one
    rw [show K.mul (K.neg (sg K p)) (K.neg (sg K p)) = K.mul (sg K p) (sg K p) by lib_ring, sg_sq p]

theorem cap_assoc (p q : Nat) (φ ψ χ : List Nat → R) (γ : Chn R) :
    ev K χ (capc K q ψ (capc K p φ γ)) = ev K χ (capc K (q + p) (cup K p φ ψ) γ) := by
  rw [ev_cap, ev_cap, ev_cap]
  exact ev_ext K (fun σ => (cup_assoc K p q φ ψ χ σ).symm) γ

theorem ev_zero_of (φ : List Nat → R) (h : ∀ σ, φ σ = K.zero) (γ : Chn R) : ev K φ γ = K.zero := by
  rw [ev_ext K h γ, show ev K (fun _ => K.zero) γ = ev K (fun σ => K.mul K.zero (φ σ)) γ from
    ev_ext K (fun σ => by show K.zero = K.mul K.zero (φ σ); lib_ring) γ, ev_mul]; lib_ring

theorem cancel_sg {p : Nat} {x y : R} (h : K.mul (sg K p) x = y) : x = K.mul (sg K p) y := by
  rw [← h, show K.mul (sg K p) (K.mul (sg K p) x) = K.mul (K.mul (sg K p) (sg K p)) x by lib_ring, sg_sq]; lib_ring

/-- **Cycle ∩ cocycle is a cycle.** -/
theorem cap_cycle (p q : Nat) (φ : List Nat → R) (γ : Chn R)
    (hγ : ∀ χ : List Nat → R, ev K χ (bdc K (p + 1 + q) γ) = K.zero) (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero)
    (ψ : List Nat → R) : ev K ψ (bdc K (q + 1) (capc K p φ γ)) = K.zero := by
  have h := cap_bd K p q φ ψ γ
  have z : ev K (cup K (p + 1) (cob K (p + 1) φ) ψ) γ = K.zero :=
    ev_zero_of K _ (fun σ => by
      show K.mul (cob K (p + 1) φ (σ.take (p + 1 + 1))) (ψ (σ.drop (p + 1))) = K.zero
      rw [hφ]; lib_ring) γ
  rw [ev_cap K p φ ψ (bdc K (p + 1 + q) γ), hγ, ev_cap K (p + 1) (cob K (p + 1) φ) ψ γ, z] at h
  rw [cancel_sg K h]; unfold sub; lib_ring

/-- **Cap with a coboundary is a boundary** (γ a cycle). -/
theorem cap_cobd (p q : Nat) (χ : List Nat → R) (γ : Chn R)
    (hγ : ∀ χ' : List Nat → R, ev K χ' (bdc K (p + 1 + q) γ) = K.zero) (ψ : List Nat → R) :
    ev K ψ (capc K (p + 1) (cob K (p + 1) χ) γ) = K.neg (K.mul (sg K p) (ev K (cob K (q + 1) ψ) (capc K p χ γ))) := by
  have h := cap_bd K p q χ ψ γ
  rw [ev_cap K p χ ψ (bdc K (p + 1 + q) γ), hγ, ev_bd] at h
  rw [h]; unfold sub; lib_ring

/-- **Boundary ∩ cocycle is a boundary.** -/
theorem cap_bdry (p q : Nat) (φ : List Nat → R) (β : Chn R) (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero)
    (ψ : List Nat → R) :
    ev K ψ (capc K p φ (bdc K (p + 1 + q) β)) = K.mul (sg K p) (ev K (cob K (q + 1) ψ) (capc K p φ β)) := by
  have h := cap_bd K p q φ ψ β
  have z : ev K (cup K (p + 1) (cob K (p + 1) φ) ψ) β = K.zero :=
    ev_zero_of K _ (fun σ => by
      show K.mul (cob K (p + 1) φ (σ.take (p + 1 + 1))) (ψ (σ.drop (p + 1))) = K.zero
      rw [hφ]; lib_ring) β
  rw [ev_cap K (p + 1) (cob K (p + 1) φ) ψ β, z, ev_bd] at h
  rw [h]; unfold sub; lib_ring

end LibCapCohom

#print axioms LibCapCohom.sg_sq
#print axioms LibCapCohom.cap_assoc
#print axioms LibCapCohom.cap_cycle
#print axioms LibCapCohom.cap_cobd
#print axioms LibCapCohom.cap_bdry
