/-
  ym/LCL5 — T45, G44 (A) for v-good lists of length 5, every index: for c = X·X (X v-good, |X| = 5) and every n ≥ 1,
    (n+2)² c_n c_{n+2} ≤ (n+1)(n+3) c_{n+1}²,   i.e. a_{n+1}² ≥ a_n a_{n+2} for a_n = c_n/(n+1)
  (n = 0 is LC0.prod_lc0 for all lengths; for n ≥ 8 both sides vanish). Each case is an integer certificate
    (n+1)(n+3) c_{n+1}² − (n+2)² c_n c_{n+2} = Σ (nonnegative integer) · D(u,v) D(u′,v′)
  with the window minors D(u,v) = (Y_{v−1}+Y_{v+1})Y_u − (Y_{u−1}+Y_{u+1})Y_v ≥ 0 (Window.dl_nn_t), found by NNLS
  (work/cert/A/dd_n*_L5.txt, generator work/cert/A/lean/gen_lcL.py; a common denominator is cleared). Lean 4 core only, no axioms.
-/
import lib.RingTac
import ym.LC0

namespace LCL5

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem add_nn (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have h := O.add_le_add _ _ _ _ ha hb
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at h
  exact h

/-- window minor D(u,v) = (Y_{v−1}+Y_{v+1})Y_u − (Y_{u−1}+Y_{u+1})Y_v -/
def Dd (Y : Nat → R) (u v : Nat) : R :=
  LibRing.sub K (K.mul (K.add (CgWindow.Zs K Y v) (Y (v + 1))) (Y u)) (K.mul (K.add (CgWindow.Zs K Y u) (Y (u + 1))) (Y v))

theorem cgc0 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 0 = (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 0) (co K [y0, y1, y2, y3, y4] 0)) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 4))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 1)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) K.zero))))) = (K.add (K.add (K.add (K.add (K.mul y0 y0) (K.mul y1 y1)) (K.mul y2 y2)) (K.mul y3 y3)) (K.mul y4 y4))
  lib_ring

theorem cgc1 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 1 = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 0) (co K [y0, y1, y2, y3, y4] 1)) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 0))) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 3))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 1)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) K.zero))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul y0 y1) (K.mul y1 y0)) (K.mul y1 y2)) (K.mul y2 y1)) (K.mul y2 y3)) (K.mul y3 y2)) (K.mul y3 y4)) (K.mul y4 y3))
  lib_ring

theorem cgc2 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 2 = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 0) (co K [y0, y1, y2, y3, y4] 2)) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 0))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 4))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 1)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) K.zero))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul y0 y2) (K.mul y1 y1)) (K.mul y1 y3)) (K.mul y2 y0)) (K.mul y2 y2)) (K.mul y2 y4)) (K.mul y3 y1)) (K.mul y3 y3)) (K.mul y4 y2)) (K.mul y4 y4))
  lib_ring

theorem cgc3 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 3 = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 0) (co K [y0, y1, y2, y3, y4] 3)) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 0))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 3))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 1)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) K.zero))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul y0 y3) (K.mul y1 y2)) (K.mul y1 y4)) (K.mul y2 y1)) (K.mul y2 y3)) (K.mul y3 y0)) (K.mul y3 y2)) (K.mul y3 y4)) (K.mul y4 y1)) (K.mul y4 y3))
  lib_ring

theorem cgc4 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 4 = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 0) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 0))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 4))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 1)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) K.zero))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul y0 y4) (K.mul y1 y3)) (K.mul y2 y2)) (K.mul y2 y4)) (K.mul y3 y1)) (K.mul y3 y3)) (K.mul y4 y0)) (K.mul y4 y2)) (K.mul y4 y4))
  lib_ring

theorem cgc5 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 5 = (K.add (K.add (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 1) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 4))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 1))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 3))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 1)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) K.zero))))) = (K.add (K.add (K.add (K.add (K.add (K.mul y1 y4) (K.mul y2 y3)) (K.mul y3 y2)) (K.mul y3 y4)) (K.mul y4 y1)) (K.mul y4 y3))
  lib_ring

theorem cgc6 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 6 = (K.add (K.add (K.add (K.mul (co K [y0, y1, y2, y3, y4] 2) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 3))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 2))) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 4))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 1)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) K.zero))))) = (K.add (K.add (K.add (K.mul y2 y4) (K.mul y3 y3)) (K.mul y4 y2)) (K.mul y4 y4))
  lib_ring

theorem cgc7 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 7 = (K.add (K.mul (co K [y0, y1, y2, y3, y4] 3) (co K [y0, y1, y2, y3, y4] 4)) (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 3))) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 1)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) K.zero))))) = (K.add (K.mul y3 y4) (K.mul y4 y3))
  lib_ring

theorem cgc8 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 8 = (K.mul (co K [y0, y1, y2, y3, y4] 4) (co K [y0, y1, y2, y3, y4] 4)) := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 1)) K.zero)))))) K.zero))))) = (K.mul y4 y4)
  lib_ring

theorem cgc9 (y0 y1 y2 y3 y4 : R) : cgc K [y0, y1, y2, y3, y4] [y0, y1, y2, y3, y4] 9 = K.zero := by
  show (K.add (K.mul y0 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y1 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y2 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y3 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) (K.add (K.mul y4 (K.add (K.mul y0 (LibRing.castN K 0)) (K.add (K.mul y1 (LibRing.castN K 0)) (K.add (K.mul y2 (LibRing.castN K 0)) (K.add (K.mul y3 (LibRing.castN K 0)) (K.add (K.mul y4 (LibRing.castN K 0)) K.zero)))))) K.zero))))) = K.zero
  lib_ring

theorem one_nn (h : O.le K.zero K.one ∨ O.le K.one K.zero) : O.le K.zero K.one := by
  cases h with
  | inl h => exact h
  | inr h =>
    have hn := HeatV.sub_nn K O _ _ h
    have := O.mul_nonneg _ _ hn hn
    rw [show K.mul (K.add K.zero (K.neg K.one)) (K.add K.zero (K.neg K.one)) = K.one by lib_ring] at this; exact this

/-- the window minors of a v-good list of length 5 are nonnegative -/
theorem minors (F : OField.OF K O) (y0 y1 y2 y3 y4 : R) (hXg : L1Full.Good K O [y0, y1, y2, y3, y4]) :
    ∀ u k, O.le K.zero (Dd K (co K [y0, y1, y2, y3, y4]) u (u + k)) := by
  have ⟨hb, hpos, hv, h0⟩ := hXg
  have hz : ∀ t, 6 ≤ t → CgWindow.Zs K (co K [y0, y1, y2, y3, y4]) t = K.zero := fun t ht => by
    cases t with
    | zero => exact absurd ht (Nat.not_succ_le_zero _)
    | succ t => exact HeatLR.co_out K [y0, y1, y2, y3, y4] t (Nat.le_of_succ_le_succ ht)
  have hY : ∀ j, O.le K.zero (CgWindow.Zs K (co K [y0, y1, y2, y3, y4]) j) := fun j => by cases j with
    | zero => exact O.le_refl _
    | succ j => exact hb j
  exact fun a k => Window.dl_nn_t K O F (CgWindow.Zs K (co K [y0, y1, y2, y3, y4])) hY 6
    (fun j hj => hpos j (Nat.lt_of_succ_lt_succ hj)) hz (CgWindow.VV_Zs K O _ hv h0) a k

end LCL5

#print axioms LCL5.add_nn
#print axioms LCL5.cgc0
#print axioms LCL5.cgc1
#print axioms LCL5.cgc2
#print axioms LCL5.cgc3
#print axioms LCL5.cgc4
#print axioms LCL5.cgc5
#print axioms LCL5.cgc6
#print axioms LCL5.cgc7
#print axioms LCL5.cgc8
#print axioms LCL5.cgc9
#print axioms LCL5.one_nn
#print axioms LCL5.minors
