/-
  lang/MVCapConn — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris), the connecting square. Paired with a
  cocycle ψ (δψ = 0), the cap product turns the coboundary into the boundary:
      ⟨ψ, γ ∩_(p+1) δφ⟩ = ⟨ψ, ∂γ ∩_p φ⟩                                                         (conn_cap)
  (lib/SimpCap.cap_bd, the term ⟨ψ, ∂(γ ∩ φ)⟩ = ⟨δψ, γ ∩ φ⟩ vanishing). For the Mayer–Vietoris connecting maps:
  if φ′ extends a cochain φ given on C = A ∩ B (agreeing on C) and the piece γ_A of the fundamental chain has its
  boundary in C, then
      ⟨ψ, γ_A ∩_(p+1) δφ′⟩ = ⟨ψ, ∂γ_A ∩_p φ⟩                                                    (conn_square)
  i.e. [X] ∩ δ(φ) (the cohomology connecting map, then cap) and ∂_*([X] ∩ φ) ([∂γ_A] ∩ φ, the homology connecting
  map) have the same pairing with every cocycle: the connecting square of the two Mayer–Vietoris sequences commutes.
    conn_cap, conn_square
  Lean 4 core plus lang/MVCap, lib/CapCohom; proofs by hand (lib_ring), no axioms.
-/
import lang.MVCap
import lib.CapCohom

namespace MVCapConn

open DetChain LibRing LibSum SimpCup SimpCob MVGlue LibSimpCap MVCap

section
variable {R : Type} (K : CRing R)

/-- **paired with a cocycle, the cap product turns δ into ∂.** -/
theorem conn_cap (p q : Nat) (φ ψ : List Nat → R) (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero) (γ : Chn R) :
    ev K ψ (capc K (p + 1) (cob K (p + 1) φ) γ) = ev K ψ (capc K p φ (bdc K (p + 1 + q) γ)) := by
  have h := cap_bd K p q φ ψ γ
  rw [ev_bd, LibCapCohom.ev_zero_of K _ hψ] at h
  calc ev K ψ (capc K (p + 1) (cob K (p + 1) φ) γ)
      = K.add (ev K ψ (capc K p φ (bdc K (p + 1 + q) γ)))
          (K.neg (sub K (ev K ψ (capc K p φ (bdc K (p + 1 + q) γ))) (ev K ψ (capc K (p + 1) (cob K (p + 1) φ) γ)))) := by
        unfold sub; lib_ring
    _ = K.add (ev K ψ (capc K p φ (bdc K (p + 1 + q) γ))) (K.neg (K.mul (sg K p) K.zero)) := by rw [← h]
    _ = ev K ψ (capc K p φ (bdc K (p + 1 + q) γ)) := by lib_ring

/-- **the connecting square of the Mayer–Vietoris sequences commutes** (paired with cocycles). -/
theorem conn_square (C : List Nat → Bool) (hC : Closed C) (p q : Nat) (φ φ' ψ : List Nat → R)
    (hext : ∀ σ, C σ = true → φ' σ = φ σ) (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero) (γA : Chn R)
    (hb : SuppIn C (bdc K (p + 1 + q) γA)) :
    ev K ψ (capc K (p + 1) (cob K (p + 1) φ') γA) = ev K ψ (capc K p φ (bdc K (p + 1 + q) γA)) := by
  rw [conn_cap K p q φ' ψ hψ γA, cap_restr K C hC p φ' φ hext _ hb]

end

end MVCapConn

#print axioms MVCapConn.conn_cap
#print axioms MVCapConn.conn_square
