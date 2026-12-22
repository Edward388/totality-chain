/-
  hodge/HB0Net.lean — HODGE cell HB-0, first step: the Riemann net of a form over a 0-simplex (a point) is, at every
  grid k and approximation index n, the value of the pulled-back form at the point: corners 0 k = [[]] and the cell
  weight is (1/k)^0 = 1.
    rsum0      rsumS σ ω k n = pullForm σ ω [] n when σ.d = 0
  Lean 4 core plus stmt/hodgef/Net. Proofs by hand.
-/
import stmt.hodgef.Net

namespace HB0Net
open Open.HodgeF LibRat Open.RQ

/-- **The Riemann sum over a point is the value at the point.** -/
theorem rsum0 (σ : SSimplex) (ω : Form) (k n : Nat) (hd : σ.d = 0) :
    rsumS σ ω k n = gadd gzero (gmul (oneQ, zeroQ) (pullForm σ ω [] n)) := by
  unfold rsumS
  rw [hd]
  rfl

/-- **The net of a point is constant in the grid.** -/
theorem net0 (σ : SSimplex) (ω : Form) (k n : Nat) (hd : σ.d = 0) :
    intNet σ ω k n = gadd gzero (gmul (oneQ, zeroQ) (pullForm σ ω [] n)) :=
  rsum0 σ ω k n hd

end HB0Net

#print axioms HB0Net.rsum0
#print axioms HB0Net.net0
