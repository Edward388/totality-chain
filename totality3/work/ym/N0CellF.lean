/-
  ym/N0CellF — T45, G78m 6f-A′-1d (core2 range, extension): x ∈ [0.99970, 1 − 1/5184] by 5 core2 cells, Q = 1036800.
    ext_ok      chainE 1036800 576 1036488 extPts = true   (decide)
    ext_cover   1036488 ≤ 1036800·x ≤ 1036600, x ≤ 1  ⇒  ∀ d, 0 ≤ sumT x (576 + d)
  1036600/1036800 = 1 − 1/5184 = 1 − 1/(64·9²): the band m = 9 of N0BandM starts there.
  Generator: work/cert/A/n0/core2cells.py (cell_ok, Jfor) with Q = 1036800 from p = 1036488.
  Lean 4 core only, no axioms.
-/
import ym.N0CellE

namespace N0CellF

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def extPts : List (Nat × Nat) :=
  [(1036519, 485), (1036547, 512), (1036572, 539), (1036594, 567), (1036600, 576)]

set_option maxHeartbeats 0 in
theorem ext_ok : N0CellE.chainE 1036800 576 1036488 extPts = true := by decide +kernel

theorem ext_cover (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (hl : O.le (cN K 1036488) (K.mul (cN K 1036800) x))
    (hu : O.le (K.mul (cN K 1036800) x) (cN K 1036600)) : ∀ d, O.le K.zero (N0Split.sumT K x (576 + d)) := by
  have e : extPts = (1036519, 485) :: (extPts.drop 1) := rfl
  have hc := ext_ok
  rw [e] at hc
  exact N0CellE.chain_cover K O h1 h10 x 1036800 576 hx0 hx1 (extPts.drop 1) 1036488 (1036519, 485) hc hl hu

end N0CellF

#print axioms N0CellF.ext_ok
#print axioms N0CellF.ext_cover
