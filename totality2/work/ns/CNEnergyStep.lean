/-
  ns/CNEnergyStep.lean — T37 goal G795cnB-E (the box energy step in iteration form): with E, E', Q the box sums of
  |a|^2, |a'|^2, |r|^2 for an approximate Crank-Nicolson step with real, divergence-free midpoint
  (ns/CNEnergyBox.box_step) and c > 0, c ih = 1, 2c <= 1:
      E' <= (1 + 4c) E + Q ih.
  ns/CNEnergyBox.box_step over Q in the form of ns/EnergyStepH.step_h (K = ratR, O = RatModel.ratOrd).
    two_c      (qI 2) c = c + c
    le_of      a nonnegative difference gives Le
    box_iter   the statement
  Lean 4 core plus ns/CNEnergyBox, ns/EnergyStepH, ns/RatModel. Proofs by hand.
-/
import ns.CNEnergyBox
import ns.EnergyStepH
import ns.RatModel

namespace CNEnergyStep
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS NSChain DyadicSmallGlobal

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem two_c (c : Q) : M (qI 2) c = A c c := by
  have e : qI 2 = A ratR.one ratR.one := rfl
  rw [e]
  lib_ring

theorem le_of (x y : Q) (h : ratPos.nn (A y (N x))) : Le ratR RatModel.ratOrd.toCone x y :=
  ⟨_, h, by lib_ring⟩

/-- **The box energy step in iteration form.** -/
theorem box_iter (R : Nat) (ν h c ih : Q) (a a' : K3 → V) (hν : ratPos.nn ν) (hh : ratPos.nn h)
    (hc : ratPos.nn c) (hc0 : c ≠ ratR.zero) (h1 : M c ih = ratR.one)
    (h2 : ratPos.nn (A ratR.one (N (A c c))))
    (hR : ∀ k, vconj (mid a a' k) = mid a a' (kneg k))
    (hD : ∀ k, kdot k (mid a a' k) = cz) :
    Le ratR RatModel.ratOrd.toCone (lsumK (fun k => vnorm2 (a' k)) (box R))
      (A (M (A ratR.one (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) c)) (lsumK (fun k => vnorm2 (a k)) (box R)))
        (M (lsumK (fun k => vnorm2 (cnRes R ν h a a' k)) (box R)) ih)) := by
  have s := CNEnergyBox.box_step R ν h c a a' hν hh hc hR hD
  rw [two_c] at s
  exact EnergyStepH.step_h ratR RatModel.ratOrd c ih _ _ _ hc hc0 h1 h2
    (CNEnergyBox.lsum_nn _ (fun k => CNEnergyQ.vn_nn _) _)
    (CNEnergyBox.lsum_nn _ (fun k => CNEnergyQ.vn_nn _) _)
    (le_of _ _ (PpLip.nn_eq (by lib_ring) s))

end CNEnergyStep

#print axioms CNEnergyStep.two_c
#print axioms CNEnergyStep.le_of
#print axioms CNEnergyStep.box_iter
