/-
  lang/Euc7Link — T49 (ℓ = 7, Euclid step 8): **the trace and the AM–GM identity for u = y·ȳ**.
  y = y0 + … + y5 ζ^5 ∈ ℤ[ζ_7], u = y·ȳ = A7 + B7 η + C7 η² (Euc7Pos):
    t7_pairs   2·Tr(u) = Σ_(i<j≤6) (y_i − y_j)² (y_6 = 0)
    amgm_y     8·Tr³ − 216·N(u) = (2Tr)·(2·tr(w²)) + 12·(2·tr(u·w²)), w = σu − σ²u   (Euc7Form.amgm7)
    uw2_pairs  2·tr(u·w²) = Σ_(i<j≤6) (x_i − x_j)², x = y·w                           (Euc7Pos)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Euc7Pos

namespace Euc7Link

theorem t7_pairs (y0 y1 y2 y3 y4 y5 : Int) :
    2 * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) = (y0 - y1) * (y0 - y1) + (y0 - y2) * (y0 - y2) + (y0 - y3) * (y0 - y3) + (y0 - y4) * (y0 - y4) + (y0 - y5) * (y0 - y5) + (y0 - 0) * (y0 - 0) + (y1 - y2) * (y1 - y2) + (y1 - y3) * (y1 - y3) + (y1 - y4) * (y1 - y4) + (y1 - y5) * (y1 - y5) + (y1 - 0) * (y1 - 0) + (y2 - y3) * (y2 - y3) + (y2 - y4) * (y2 - y4) + (y2 - y5) * (y2 - y5) + (y2 - 0) * (y2 - 0) + (y3 - y4) * (y3 - y4) + (y3 - y5) * (y3 - y5) + (y3 - 0) * (y3 - 0) + (y4 - y5) * (y4 - y5) + (y4 - 0) * (y4 - 0) + (y5 - 0) * (y5 - 0) := by
  unfold Euc7Form.Tr7 Euc7Pos.A7 Euc7Pos.B7 Euc7Pos.C7
  lib_int

theorem amgm_y (y0 y1 y2 y3 y4 y5 : Int) :
    8 * (Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5))
      - 216 * Euc7Form.N7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)
    = (2 * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)) * (2 * Euc7Form.W2 (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)) + 12 * (2 * Euc7Form.UW2 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)) := by
  have h := Euc7Form.amgm7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)
  calc 8 * (Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5))
        - 216 * Euc7Form.N7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)
      = 4 * (2 * (Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) * Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5))
        - 54 * Euc7Form.N7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)) := by lib_int
    _ = 4 * (Euc7Form.Tr7 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) * Euc7Form.W2 (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) + 6 * Euc7Form.UW2 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)) := by rw [h]
    _ = _ := by lib_int

theorem uw2_pairs (y0 y1 y2 y3 y4 y5 : Int) :
    2 * Euc7Form.UW2 (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)
      = 2 * Euc7Pos.TUW (Euc7Pos.A7 y0 y1 y2 y3 y4 y5) (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) (Euc7Pos.C7 y0 y1 y2 y3 y4 y5) ((Euc7Pos.C7 y0 y1 y2 y3 y4 y5) - 3 * (Euc7Pos.B7 y0 y1 y2 y3 y4 y5)) ((Euc7Pos.B7 y0 y1 y2 y3 y4 y5) - 2 * (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)) (2 * (Euc7Pos.B7 y0 y1 y2 y3 y4 y5) - (Euc7Pos.C7 y0 y1 y2 y3 y4 y5)) := by
  rw [Euc7Pos.uw2_tuw]

end Euc7Link

#print axioms Euc7Link.t7_pairs
#print axioms Euc7Link.amgm_y
#print axioms Euc7Link.uw2_pairs
