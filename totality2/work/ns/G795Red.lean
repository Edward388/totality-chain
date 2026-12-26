/-
  ns/G795Red.lean — T37 goal G795cnR (reduction to the bound): approximate Crank-Nicolson runs exist for every
  datum (ns/CNRunE.run_e'), so the fixed statement stmt/NSCNR.G795cnR is equivalent to its bound part alone:
  a truncation- and step-uniform enstrophy bound for every approximate run.
    G795cnB      the bound part
    of_bound     G795cnB gives G795cnR
    to_bound     G795cnR gives G795cnB
  Lean 4 core plus ns/CNRunE. Proofs by hand.
-/
import ns.CNRunE
import stmt.NSCNR

namespace G795Red
open LibRat GalerkinQ GalerkinCN FlatV Open.NS

/-- The bound part of G795cnR. -/
def G795cnB : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    ∃ B : Q, ∃ N0 : Nat, ∀ (N R : Nat), N0 ≤ N → 0 < N →
      ∀ a : Nat → K3 → V, CNRunE R N ν L a → ∀ t, t ≤ T * N → leQ (enstrophy R (a t)) B

/-- **The bound part gives G795cnR.** -/
theorem of_bound (h : G795cnB) : G795cnR := fun L ν T hR hD hν => by
  obtain ⟨B, N0, hB⟩ := h L ν T hR hD hν
  exact ⟨B, N0, fun N R hN hN0 => ⟨CNRunE.run_e' L ν hν R N hN0 hR hD, hB N R hN hN0⟩⟩

/-- **G795cnR gives the bound part.** -/
theorem to_bound (h : G795cnR) : G795cnB := fun L ν T hR hD hν => by
  obtain ⟨B, N0, hB⟩ := h L ν T hR hD hν
  exact ⟨B, N0, fun N R hN hN0 => (hB N R hN hN0).2⟩

end G795Red

#print axioms G795Red.G795cnB
#print axioms G795Red.of_bound
#print axioms G795Red.to_bound
