/-
  ns/FiniteAA.lean — T37 cycle 1750 (goal G852f): a finite Arzelà–Ascoli statement for the scheme's time
  interpolants. Truncations M ∈ S give scalar runs a_M (one coordinate) with the grid Hölder bound
  |a_M(k + j) − a_M(k)|² ≤ j·G, quantised at grid times k < d: L_k(b k M) ≤ a_M(k) ≤ L_k(b k M) + δ with box
  index b k M < N. If |S| ≥ m·N^d + 1, then m + 1 truncations of S are pairwise uniformly close on [0, d):
      (u_M(k + θ) − u_M'(k + θ))² ≤ 3(θG + δ² + θG)    for all k < d, 0 ≤ θ ≤ 1.
  Lean 4 core, hand proofs, no axioms (NestExtract, BoxClose, CloseInterp).
-/
import ns.NestExtract
import ns.BoxClose
import ns.CloseInterp

namespace FiniteAA
open DetChain NSChain LibRing InterpStep InterpCross InterpGrid

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem finite_aa (N m d : Nat) (S : List Nat) (hS : m * N ^ d + 1 ≤ S.length)
    (a : Nat → Nat → R) (G δ : R) (Lb : Nat → Nat → R) (b : Nat → Nat → Nat)
    (hb : ∀ k M, M ∈ S → b k M < N)
    (hlo : ∀ k M, M ∈ S → Le K P (Lb k (b k M)) (a M k))
    (hhi : ∀ k M, M ∈ S → Le K P (a M k) (K.add (Lb k (b k M)) δ))
    (hH : ∀ M, M ∈ S → ∀ k j, Le K P (K.mul (sub K (a M (k + j)) (a M k)) (sub K (a M (k + j)) (a M k))) (nm K j G)) :
    ∃ S' : List Nat, (∀ M, M ∈ S' → M ∈ S) ∧ m + 1 ≤ S'.length ∧
      ∀ M M', M ∈ S' → M' ∈ S' → ∀ k, k < d → ∀ θ e : R, P.nn θ → P.nn e → K.add θ e = K.one →
        Le K P (K.mul (sub K (interp K (a M) k θ) (interp K (a M') k θ)) (sub K (interp K (a M) k θ) (interp K (a M') k θ)))
          (K.mul (three K) (K.add (K.mul θ G) (K.add (K.mul δ δ) (K.mul θ G)))) := by
  cases NestExtract.extract N m b d S (fun k M hM => hb k M hM) hS with
  | intro S' h =>
    refine ⟨S', h.1, h.2.1, ?_⟩
    intro M M' hM hM' k hk θ e hθ he hθe
    have hMS := h.1 M hM
    have hM'S := h.1 M' hM'
    have eb : b k M = b k M' := h.2.2 M M' hM hM' k hk
    have hD := BoxClose.box_close K P (Lb k (b k M)) δ (a M k) (a M' k) (hlo k M hMS) (hhi k M hMS)
      (by rw [eb]; exact hlo k M' hM'S) (by rw [eb]; exact hhi k M' hM'S)
    exact CloseInterp.close_interp K P (a M) (a M') G _ (hH M hMS) (hH M' hM'S) k hD θ e hθ he hθe

end Gen
end FiniteAA

#print axioms FiniteAA.finite_aa
