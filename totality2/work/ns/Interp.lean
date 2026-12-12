/-
  ns/Interp.lean — T37 cycle 94: spectral interpolation Z² ≤ E·P for every truncation.

  Lean 4 core plus ns/SumCS (cs_sum) and lib/RingTac. For modes i ∈ l with amplitudes a_i and weights
  κ_i = |k_i|²:
      E = Σ a²,   Z = Σ κ a²,   P = Σ κ² a²       ⇒      Z² ≤ E · P
  (the discrete form of ‖∇u‖² ≤ ‖u‖·‖Δu‖, used to close enstrophy estimates between the energy and the
  dissipation; uniform in the truncation).
-/
import ns.SumCS

namespace Interp
open DetChain NSChain LibRing SumCS

variable {R : Type} (K : CRing R) {I : Type}

theorem interp (P : Cone K) (a κ : I → R) (l : List I) :
    Le K P (sq K (lsum K (fun i => K.mul (κ i) (K.mul (a i) (a i))) l))
      (K.mul (lsum K (fun i => K.mul (a i) (a i)) l) (lsum K (fun i => K.mul (K.mul (κ i) (κ i)) (K.mul (a i) (a i))) l)) := by
  have cs := cs_sum K P a (fun i => K.mul (κ i) (a i)) l
  have e1 : lsum K (fun i => K.mul (a i) ((fun i => K.mul (κ i) (a i)) i)) l
      = lsum K (fun i => K.mul (κ i) (K.mul (a i) (a i))) l :=
    lsum_ext K _ _ (fun i => by show K.mul (a i) (K.mul (κ i) (a i)) = _; lib_ring) l
  have e2 : lsum K (fun i => sq K (a i)) l = lsum K (fun i => K.mul (a i) (a i)) l := rfl
  have e3 : lsum K (fun i => sq K ((fun i => K.mul (κ i) (a i)) i)) l
      = lsum K (fun i => K.mul (K.mul (κ i) (κ i)) (K.mul (a i) (a i))) l :=
    lsum_ext K _ _ (fun i => by show sq K (K.mul (κ i) (a i)) = _; unfold sq; lib_ring) l
  rw [e1, e2, e3] at cs
  exact cs

end Interp

#print axioms Interp.interp
