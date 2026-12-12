/-
  lib/CMjInv.lean — T46 shared library (G2277, for agent1 T48 and agent2): the j-invariants of the CM curves of
  lib/CMCurves and lib/CMCurve2 are the singular moduli of the class-number-one orders, computed from the Weierstrass
  invariants of lib/WeierInv (j = c₄³/Δ, stated as c₄³ = j·Δ):
     d     curve      c₄          Δ           j
     7     49a        105         −7³         −3375 = −15³
     11    121b       352         −11³        −32768 = −32³
     19    361a       1824        −19³        −884736 = −96³
     43    1849a      41280       −43³        −884736000 = −960³
     67    4489a      353760      −67³        −147197952000 = −5280³
     163   26569a     104372160   −163³       −262537412640768000 = −640320³
     8     y² = x³ + 4x² + 2x   160   2⁹    8000 = 20³
    jinv_all    c₄ and Δ as in the table and c₄³ = j·Δ for all seven
  Lean 4 core only, decided, no axioms.
-/
import lib.WeierInv
import lib.IntRing

namespace LibCMjInv
open LibInt LibWeierInv

def jOK (a1 a2 a3 a4 a6 c4 dl j : Int) : Bool :=
  decide (C4 intR a1 a2 a3 a4 = c4) && decide (Dl intR a1 a2 a3 a4 a6 = dl) && decide (c4 * c4 * c4 = j * dl)

/-- **CM j-invariants** of the seven class-number-one CM curves. -/
theorem jinv_all :
    jOK 1 (-1) 0 (-2) (-1) 105 (-(7 * 7 * 7)) (-(15 * 15 * 15)) = true ∧
    jOK 0 (-1) 1 (-7) 10 352 (-(11 * 11 * 11)) (-(32 * 32 * 32)) = true ∧
    jOK 0 0 1 (-38) 90 1824 (-(19 * 19 * 19)) (-(96 * 96 * 96)) = true ∧
    jOK 0 0 1 (-860) 9707 41280 (-(43 * 43 * 43)) (-(960 * 960 * 960)) = true ∧
    jOK 0 0 1 (-7370) 243528 353760 (-(67 * 67 * 67)) (-(5280 * 5280 * 5280)) = true ∧
    jOK 0 0 1 (-2174420) 1234136692 104372160 (-(163 * 163 * 163)) (-(640320 * 640320 * 640320)) = true ∧
    jOK 0 4 0 2 0 160 512 (20 * 20 * 20) = true := by decide +kernel

end LibCMjInv

#print axioms LibCMjInv.jinv_all
