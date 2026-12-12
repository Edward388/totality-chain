/-
  lib/PDTop.lean — T46 shared library: Poincaré duality in the top degree for a connected oriented pseudomanifold
  (agent1 SC S4d). With γ = (r, ε) :: γ' a fundamental cycle of d-simplices covered by a good spanning list L
  (lib/PseudoTop), a top cochain φ whose cap product γ ∩_d φ is a boundary (paired form: ⟨ψ, γ ∩ φ⟩ = ⟨ψ, ∂β⟩ for a
  1-chain β and all ψ) is itself a coboundary on γ: cap with [X] is injective H^d → H_0.
    ev_one_bd     ⟨1, ∂β⟩ = 0
    pd_top_inj    γ ∩_d φ a boundary ⇒ φ = δχ on every simplex of γ
    pd_zero       ⟨ψ, γ ∩_0 c⟩ = c ⟨ψ, γ⟩ for the constant 0-cochain c (H^0 → H_d is multiplication by [X])
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PseudoTop
import lib.CapFund
import lib.CrossUnit

namespace LibPDTop
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibSimpCobCob LibCapFund LibPseudoTop LibCrossUnit

variable {R : Type} (K : CRing R)

theorem ev_one_bd (β : Chn R) : ev K (one0 K) (bdc K 1 β) = K.zero := by
  rw [ev_bd, ev_ext K (fun σ => one0_cocycle K σ) β]
  exact ev_zero K β

/-- **Poincaré duality, top degree, injectivity.** -/
theorem pd_top_inj (d : Nat) (L : List St) (hL : Good d L) (r : List Nat) (ε : R) (hε : K.mul ε ε = K.one)
    (γ' : Chn R) (hcyc : ∀ χ : List Nat → R, ev K χ (bdc K d ((r, ε) :: γ')) = K.zero)
    (hcov : AllE (fun σ => InSt σ L) γ') (hlen : AllLen d ((r, ε) :: γ')) (φ : List Nat → R) (β : Chn R)
    (hb : ∀ ψ : List Nat → R, ev K ψ (capc K d φ ((r, ε) :: γ')) = ev K ψ (bdc K 1 β)) :
    ∃ χ : List Nat → R, φ r = cob K d χ r ∧ AllE (fun σ => φ σ = cob K d χ σ) γ' := by
  have h0 : ev K φ ((r, ε) :: γ') = K.zero := by
    rw [← aug_cap K d φ _ hlen, hb (one0 K)]
    exact ev_one_bd K β
  exact top_cobd K d L hL r ε hε γ' hcyc hcov φ h0

/-- **degree 0**: capping with a constant multiplies the fundamental class. -/
theorem pd_zero (c : R) (ψ : List Nat → R) : ∀ γ : Chn R, ev K ψ (capc K 0 (fun _ => c) γ) = K.mul c (ev K ψ γ)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | e :: γ => by
    show K.add (K.mul (K.mul e.2 c) (ψ e.1)) (ev K ψ (capc K 0 (fun _ => c) γ))
      = K.mul c (K.add (K.mul e.2 (ψ e.1)) (ev K ψ γ))
    rw [pd_zero c ψ γ]; lib_ring

end LibPDTop

#print axioms LibPDTop.ev_one_bd
#print axioms LibPDTop.pd_top_inj
#print axioms LibPDTop.pd_zero
