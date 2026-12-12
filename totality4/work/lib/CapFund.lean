/-
  lib/CapFund.lean — T46 shared library: normalisations of the cap product with a fundamental cycle
  (agent1 SC S4c–S4d; lib/SimpCap, agent1 lang/SimpCup).
    ev_cobd_cycle     γ a cycle ⇒ ⟨φ + δχ, γ⟩ = ⟨φ, γ⟩              (pairing is defined on classes)
    cap_one           ⟨ψ, γ ∩_0 1⟩ = ⟨ψ, γ⟩                          (γ ∩ 1 = γ)
    aug_cap           all simplices of γ have d + 1 vertices ⇒ ⟨1, γ ∩_d φ⟩ = ⟨φ, γ⟩   (ε(γ ∩ φ) = ⟨φ, γ⟩)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCap

namespace LibCapFund
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap

variable {R : Type} (K : CRing R)

/-- Every simplex of γ has d + 1 vertices. -/
def AllLen (d : Nat) : Chn R → Prop
  | [] => True
  | e :: γ => e.1.length = d + 1 ∧ AllLen d γ

theorem ev_cobd_cycle (n : Nat) (φ χ : List Nat → R) (γ : Chn R)
    (hγ : ∀ ψ : List Nat → R, ev K ψ (bdc K n γ) = K.zero) :
    ev K (fun σ => K.add (φ σ) (cob K n χ σ)) γ = ev K φ γ := by
  rw [ev_add, ← ev_bd, hγ]; lib_ring

theorem cap_one (ψ : List Nat → R) : ∀ γ : Chn R, ev K ψ (capc K 0 (one0 K) γ) = ev K ψ γ
  | [] => rfl
  | e :: γ => by
    show K.add (K.mul (K.mul e.2 K.one) (ψ e.1)) (ev K ψ (capc K 0 (one0 K) γ)) = K.add (K.mul e.2 (ψ e.1)) (ev K ψ γ)
    rw [cap_one ψ γ]; lib_ring

theorem aug_cap (d : Nat) (φ : List Nat → R) : ∀ γ : Chn R, AllLen d γ → ev K (one0 K) (capc K d φ γ) = ev K φ γ
  | [], _ => rfl
  | e :: γ, h => by
    rw [ev_cap, ev_cons, ev_cons, cup_one K d φ e.1 h.1]
    rw [show ev K (cup K d φ (one0 K)) γ = ev K φ γ by rw [← ev_cap]; exact aug_cap d φ γ h.2]

end LibCapFund

#print axioms LibCapFund.ev_cobd_cycle
#print axioms LibCapFund.cap_one
#print axioms LibCapFund.aug_cap
