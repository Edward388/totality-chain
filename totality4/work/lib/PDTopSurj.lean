/-
  lib/PDTopSurj.lean — T46 shared library: Poincaré duality in the top degree, surjectivity onto the augmentation
  (agent1 SC S4d). For γ = (r, ε) :: γ' with ε² = 1 and r not among the simplices of γ', the top cochain
  φ_c = c ε 1_r satisfies ⟨φ_c, γ⟩ = c, hence ε(γ ∩_d φ_c) = c: every value of H_0 ≅ R (connected) is hit.
    ev_ind_off    ⟨1_r, γ'⟩ = 0 when r does not occur in γ'
    pd_top_val    ⟨c ε 1_r, γ⟩ = c
    pd_top_surj   ⟨1, γ ∩_d (c ε 1_r)⟩ = c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PDTop
import lib.SphereFund

namespace LibPDTopSurj
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibSimpCobCob LibCapFund LibPseudoTop LibCrossUnit LibSphereFund

variable {R : Type} (K : CRing R)

/-- all simplices of a chain differ from r. -/
def Off (r : List Nat) : Chn R → Prop
  | [] => True
  | e :: γ => lbeq e.1 r = false ∧ Off r γ

theorem ev_ind_off (r : List Nat) (c : R) : ∀ γ : Chn R, Off r γ →
    ev K (fun σ => K.mul c (ind K r σ)) γ = K.zero
  | [], _ => rfl
  | e :: γ, h => by
    show K.add (K.mul e.2 (K.mul c (cond (lbeq e.1 r) K.one K.zero))) (ev K (fun σ => K.mul c (ind K r σ)) γ) = K.zero
    rw [h.1, ev_ind_off r c γ h.2]
    show K.add (K.mul e.2 (K.mul c K.zero)) K.zero = K.zero
    lib_ring

theorem pd_top_val (r : List Nat) (ε c : R) (hε : K.mul ε ε = K.one) (γ' : Chn R) (hoff : Off r γ') :
    ev K (fun σ => K.mul (K.mul c ε) (ind K r σ)) ((r, ε) :: γ') = c := by
  show K.add (K.mul ε (K.mul (K.mul c ε) (cond (lbeq r r) K.one K.zero))) (ev K (fun σ => K.mul (K.mul c ε) (ind K r σ)) γ') = c
  rw [lbeq_refl r, ev_ind_off K r (K.mul c ε) γ' hoff]
  show K.add (K.mul ε (K.mul (K.mul c ε) K.one)) K.zero = c
  have e : K.add (K.mul ε (K.mul (K.mul c ε) K.one)) K.zero = K.mul c (K.mul ε ε) := by lib_ring
  rw [e, hε]; lib_ring

/-- **Poincaré duality, top degree: every augmentation value is hit.** -/
theorem pd_top_surj (d : Nat) (r : List Nat) (ε c : R) (hε : K.mul ε ε = K.one) (γ' : Chn R) (hoff : Off r γ')
    (hlen : AllLen d ((r, ε) :: γ')) :
    ev K (one0 K) (capc K d (fun σ => K.mul (K.mul c ε) (ind K r σ)) ((r, ε) :: γ')) = c := by
  rw [aug_cap K d _ _ hlen]
  exact pd_top_val K r ε c hε γ' hoff

end LibPDTopSurj

#print axioms LibPDTopSurj.ev_ind_off
#print axioms LibPDTopSurj.pd_top_val
#print axioms LibPDTopSurj.pd_top_surj
