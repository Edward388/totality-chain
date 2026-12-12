/-
  lang/Euc7Pos — T49 (ℓ = 7, Euclid step 2): **positivity of tr(u·w²) for u = y·ȳ** (computed in data/t49/euc7_pos_gen.py).
  y = y0 + … + y5 ζ^5 ∈ ℤ[ζ_7], u = y·ȳ = A7 + B7 η + C7 η² ∈ ℤ[η], w = w0 + w1 η + w2 η²:
    TUW        tr(u·w²) as a polynomial in the coordinates
    A7 B7 C7   the coordinates of y·ȳ;  X0 … X5 the coordinates of y·w
    sq_sum, tuw2, qf, c00 … c22, xe0 … xe5  pieces of pos_ident
    pos_ident  2·tr(u·w²) = Σ_(i<j≤6) (x_i − x_j)² (x_6 = 0): a sum of squares
    uw2_tuw    Euc7Form.UW2 is tr(u·w²) at w = σ(u) − σ²(u)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Euc7Form

namespace Euc7Pos

def TUW (a b c w0 w1 w2 : Int) : Int := (38) * c*w2*w2 + (-32) * c*w1*w2 + (13) * c*w1*w1 + (26) * c*w0*w2 + (-8) * c*w0*w1 + (5) * c*w0*w0 + (-16) * b*w2*w2 + (26) * b*w1*w2 + (-4) * b*w1*w1 + (-8) * b*w0*w2 + (10) * b*w0*w1 + (-1) * b*w0*w0 + (13) * a*w2*w2 + (-8) * a*w1*w2 + (5) * a*w1*w1 + (10) * a*w0*w2 + (-2) * a*w0*w1 + (3) * a*w0*w0

def A7 (y0 y1 y2 y3 y4 y5 : Int) : Int := (1) * y5*y5 + (1) * y4*y4 + (-2) * y3*y5 + (1) * y3*y3 + (1) * y2*y5 + (-2) * y2*y4 + (1) * y2*y2 + (1) * y1*y5 + (1) * y1*y4 + (-2) * y1*y3 + (1) * y1*y1 + (-2) * y0*y5 + (1) * y0*y4 + (1) * y0*y3 + (-2) * y0*y2 + (1) * y0*y0

def B7 (y0 y1 y2 y3 y4 y5 : Int) : Int := (1) * y4*y5 + (1) * y3*y4 + (-1) * y2*y5 + (1) * y2*y3 + (-1) * y1*y5 + (-1) * y1*y4 + (1) * y1*y2 + (-1) * y0*y4 + (-1) * y0*y3 + (1) * y0*y1

def C7 (y0 y1 y2 y3 y4 y5 : Int) : Int := (1) * y3*y5 + (-1) * y2*y5 + (1) * y2*y4 + (-1) * y1*y5 + (-1) * y1*y4 + (1) * y1*y3 + (1) * y0*y5 + (-1) * y0*y4 + (-1) * y0*y3 + (1) * y0*y2

def X0 (y0 y1 y2 _y3 y4 y5 : Int) (w0 w1 w2 : Int) : Int := (1) * y5*w2 + (-1) * y5*w1 + (-1) * y4*w2 + (1) * y2*w2 + (-1) * y1*w2 + (1) * y1*w1 + (2) * y0*w2 + (-1) * y0*w1 + (1) * y0*w0

def X1 (_y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) : Int := (-1) * y5*w1 + (-1) * y4*w2 + (1) * y3*w2 + (1) * y2*w1 + (1) * y1*w2 + (1) * y1*w0

def X2 (y0 y1 y2 y3 _y4 y5 : Int) (w0 w1 w2 : Int) : Int := (-1) * y5*w1 + (1) * y3*w1 + (2) * y2*w2 + (1) * y2*w0 + (-1) * y1*w2 + (1) * y1*w1 + (1) * y0*w2 + (-1) * y0*w1

def X3 (y0 _y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) : Int := (1) * y5*w2 + (-1) * y5*w1 + (-1) * y4*w2 + (1) * y4*w1 + (2) * y3*w2 + (1) * y3*w0 + (1) * y2*w1 + (-1) * y0*w1

def X4 (y0 y1 y2 y3 y4 _y5 : Int) (w0 w1 w2 : Int) : Int := (1) * y4*w2 + (1) * y4*w0 + (1) * y3*w1 + (1) * y2*w2 + (-1) * y1*w2 + (-1) * y0*w1

def X5 (y0 y1 _y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) : Int := (2) * y5*w2 + (-1) * y5*w1 + (1) * y5*w0 + (-1) * y4*w2 + (1) * y4*w1 + (1) * y3*w2 + (-1) * y1*w2 + (1) * y0*w2 + (-1) * y0*w1

/-- Σ_(i<j≤6) (x_i − x_j)² = 7Σx_i² − (Σx_i)² (x_6 = 0). -/
theorem sq_sum (x0 x1 x2 x3 x4 x5 : Int) :
    (x1 - x0) * (x1 - x0) + (x2 - x0) * (x2 - x0) + (x2 - x1) * (x2 - x1) + (x3 - x0) * (x3 - x0) + (x3 - x1) * (x3 - x1) + (x3 - x2) * (x3 - x2) + (x4 - x0) * (x4 - x0) + (x4 - x1) * (x4 - x1) + (x4 - x2) * (x4 - x2) + (x4 - x3) * (x4 - x3) + (x5 - x0) * (x5 - x0) + (x5 - x1) * (x5 - x1) + (x5 - x2) * (x5 - x2) + (x5 - x3) * (x5 - x3) + (x5 - x4) * (x5 - x4) + (0 - x0) * (0 - x0) + (0 - x1) * (0 - x1) + (0 - x2) * (0 - x2) + (0 - x3) * (0 - x3) + (0 - x4) * (0 - x4) + (0 - x5) * (0 - x5) = 7 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5) - (x0 + x1 + x2 + x3 + x4 + x5) * (x0 + x1 + x2 + x3 + x4 + x5) := by
  lib_int

theorem tuw2 (a b c w0 w1 w2 : Int) : 2 * TUW a b c w0 w1 w2 = (2 * ((5) * c + (-1) * b + (3) * a)) * (w0 * w0) + (2 * ((-8) * c + (10) * b + (-2) * a)) * (w0 * w1) + (2 * ((26) * c + (-8) * b + (10) * a)) * (w0 * w2) + (2 * ((13) * c + (-4) * b + (5) * a)) * (w1 * w1) + (2 * ((-32) * c + (26) * b + (-8) * a)) * (w1 * w2) + (2 * ((38) * c + (-16) * b + (13) * a)) * (w2 * w2) := by
  unfold TUW
  lib_int

set_option maxRecDepth 100000 in
/-- 7Σx_i² − (Σx_i)² as a quadratic form in w when x_i = Σ_j p_ij w_j. -/
theorem qf (x0 x1 x2 x3 x4 x5 : Int) (p00 p01 p02 p10 p11 p12 p20 p21 p22 p30 p31 p32 p40 p41 p42 p50 p51 p52 : Int) (w0 w1 w2 : Int)
    (h0 : x0 = p00 * w0 + p01 * w1 + p02 * w2) (h1 : x1 = p10 * w0 + p11 * w1 + p12 * w2) (h2 : x2 = p20 * w0 + p21 * w1 + p22 * w2) (h3 : x3 = p30 * w0 + p31 * w1 + p32 * w2) (h4 : x4 = p40 * w0 + p41 * w1 + p42 * w2) (h5 : x5 = p50 * w0 + p51 * w1 + p52 * w2) :
    7 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5) - (x0 + x1 + x2 + x3 + x4 + x5) * (x0 + x1 + x2 + x3 + x4 + x5) = (7 * (p00 * p00 + p10 * p10 + p20 * p20 + p30 * p30 + p40 * p40 + p50 * p50) - (p00 + p10 + p20 + p30 + p40 + p50) * (p00 + p10 + p20 + p30 + p40 + p50)) * (w0 * w0) + (2 * (7 * (p00 * p01 + p10 * p11 + p20 * p21 + p30 * p31 + p40 * p41 + p50 * p51) - (p00 + p10 + p20 + p30 + p40 + p50) * (p01 + p11 + p21 + p31 + p41 + p51))) * (w0 * w1) + (2 * (7 * (p00 * p02 + p10 * p12 + p20 * p22 + p30 * p32 + p40 * p42 + p50 * p52) - (p00 + p10 + p20 + p30 + p40 + p50) * (p02 + p12 + p22 + p32 + p42 + p52))) * (w0 * w2) + (7 * (p01 * p01 + p11 * p11 + p21 * p21 + p31 * p31 + p41 * p41 + p51 * p51) - (p01 + p11 + p21 + p31 + p41 + p51) * (p01 + p11 + p21 + p31 + p41 + p51)) * (w1 * w1) + (2 * (7 * (p01 * p02 + p11 * p12 + p21 * p22 + p31 * p32 + p41 * p42 + p51 * p52) - (p01 + p11 + p21 + p31 + p41 + p51) * (p02 + p12 + p22 + p32 + p42 + p52))) * (w1 * w2) + (7 * (p02 * p02 + p12 * p12 + p22 * p22 + p32 * p32 + p42 * p42 + p52 * p52) - (p02 + p12 + p22 + p32 + p42 + p52) * (p02 + p12 + p22 + p32 + p42 + p52)) * (w2 * w2) := by
  subst h0 h1 h2 h3 h4 h5
  lib_int

theorem c00 (y0 y1 y2 y3 y4 y5 : Int) :
    2 * ((5) * C7 y0 y1 y2 y3 y4 y5 + (-1) * B7 y0 y1 y2 y3 y4 y5 + (3) * A7 y0 y1 y2 y3 y4 y5) = 7 * (((1) * y0) * ((1) * y0) + ((1) * y1) * ((1) * y1) + ((1) * y2) * ((1) * y2) + ((1) * y3) * ((1) * y3) + ((1) * y4) * ((1) * y4) + ((1) * y5) * ((1) * y5)) - (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5)) * (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5)) := by
  unfold A7 B7 C7
  lib_int

theorem c01 (y0 y1 y2 y3 y4 y5 : Int) :
    2 * ((-8) * C7 y0 y1 y2 y3 y4 y5 + (10) * B7 y0 y1 y2 y3 y4 y5 + (-2) * A7 y0 y1 y2 y3 y4 y5) = 2 * (7 * (((1) * y0) * ((-1) * y5 + (1) * y1 + (-1) * y0) + ((1) * y1) * ((-1) * y5 + (1) * y2) + ((1) * y2) * ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((1) * y3) * ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y4) * ((1) * y3 + (-1) * y0) + ((1) * y5) * ((-1) * y5 + (1) * y4 + (-1) * y0)) - (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5)) * (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0))) := by
  unfold A7 B7 C7
  lib_int

theorem c02 (y0 y1 y2 y3 y4 y5 : Int) :
    2 * ((26) * C7 y0 y1 y2 y3 y4 y5 + (-8) * B7 y0 y1 y2 y3 y4 y5 + (10) * A7 y0 y1 y2 y3 y4 y5) = 2 * (7 * (((1) * y0) * ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((1) * y1) * ((-1) * y4 + (1) * y3 + (1) * y1) + ((1) * y2) * ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y3) * ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4) * ((1) * y4 + (1) * y2 + (-1) * y1) + ((1) * y5) * ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) - (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5)) * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0))) := by
  unfold A7 B7 C7
  lib_int

theorem c11 (y0 y1 y2 y3 y4 y5 : Int) :
    2 * ((13) * C7 y0 y1 y2 y3 y4 y5 + (-4) * B7 y0 y1 y2 y3 y4 y5 + (5) * A7 y0 y1 y2 y3 y4 y5) = 7 * (((-1) * y5 + (1) * y1 + (-1) * y0) * ((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) * ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) * ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) * ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) * ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0) * ((-1) * y5 + (1) * y4 + (-1) * y0)) - (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0)) * (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0)) := by
  unfold A7 B7 C7
  lib_int

theorem c12 (y0 y1 y2 y3 y4 y5 : Int) :
    2 * ((-32) * C7 y0 y1 y2 y3 y4 y5 + (26) * B7 y0 y1 y2 y3 y4 y5 + (-8) * A7 y0 y1 y2 y3 y4 y5) = 2 * (7 * (((-1) * y5 + (1) * y1 + (-1) * y0) * ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y5 + (1) * y2) * ((-1) * y4 + (1) * y3 + (1) * y1) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) * ((2) * y2 + (-1) * y1 + (1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) * ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y3 + (-1) * y0) * ((1) * y4 + (1) * y2 + (-1) * y1) + ((-1) * y5 + (1) * y4 + (-1) * y0) * ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) - (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0)) * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0))) := by
  unfold A7 B7 C7
  lib_int

theorem c22 (y0 y1 y2 y3 y4 y5 : Int) :
    2 * ((38) * C7 y0 y1 y2 y3 y4 y5 + (-16) * B7 y0 y1 y2 y3 y4 y5 + (13) * A7 y0 y1 y2 y3 y4 y5) = 7 * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) * ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) * ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) * ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) * ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) * ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0) * ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) - (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) := by
  unfold A7 B7 C7
  lib_int

theorem xe0 (y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) :
    X0 y0 y1 y2 y3 y4 y5 w0 w1 w2 = ((1) * y0) * w0 + ((-1) * y5 + (1) * y1 + (-1) * y0) * w1 + ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) * w2 := by
  unfold X0
  lib_int

theorem xe1 (y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) :
    X1 y0 y1 y2 y3 y4 y5 w0 w1 w2 = ((1) * y1) * w0 + ((-1) * y5 + (1) * y2) * w1 + ((-1) * y4 + (1) * y3 + (1) * y1) * w2 := by
  unfold X1
  lib_int

theorem xe2 (y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) :
    X2 y0 y1 y2 y3 y4 y5 w0 w1 w2 = ((1) * y2) * w0 + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) * w1 + ((2) * y2 + (-1) * y1 + (1) * y0) * w2 := by
  unfold X2
  lib_int

theorem xe3 (y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) :
    X3 y0 y1 y2 y3 y4 y5 w0 w1 w2 = ((1) * y3) * w0 + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) * w1 + ((1) * y5 + (-1) * y4 + (2) * y3) * w2 := by
  unfold X3
  lib_int

theorem xe4 (y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) :
    X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 = ((1) * y4) * w0 + ((1) * y3 + (-1) * y0) * w1 + ((1) * y4 + (1) * y2 + (-1) * y1) * w2 := by
  unfold X4
  lib_int

theorem xe5 (y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) :
    X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 = ((1) * y5) * w0 + ((-1) * y5 + (1) * y4 + (-1) * y0) * w1 + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0) * w2 := by
  unfold X5
  lib_int

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **2·tr(u·w²) = Σ_(i<j≤6) (x_i − x_j)², x = y·w, u = y·ȳ.** -/
theorem pos_ident (y0 y1 y2 y3 y4 y5 : Int) (w0 w1 w2 : Int) :
    2 * TUW (A7 y0 y1 y2 y3 y4 y5) (B7 y0 y1 y2 y3 y4 y5) (C7 y0 y1 y2 y3 y4 y5) w0 w1 w2
      = (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2 - X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (0 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (0 - X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (0 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (0 - X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (0 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (0 - X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (0 - X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (0 - X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (0 - X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (0 - X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) + 
        (0 - X5 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (0 - X5 y0 y1 y2 y3 y4 y5 w0 w1 w2) := by
  calc 2 * TUW (A7 y0 y1 y2 y3 y4 y5) (B7 y0 y1 y2 y3 y4 y5) (C7 y0 y1 y2 y3 y4 y5) w0 w1 w2
      = (2 * ((5) * C7 y0 y1 y2 y3 y4 y5 + (-1) * B7 y0 y1 y2 y3 y4 y5 + (3) * A7 y0 y1 y2 y3 y4 y5)) * (w0 * w0) + (2 * ((-8) * C7 y0 y1 y2 y3 y4 y5 + (10) * B7 y0 y1 y2 y3 y4 y5 + (-2) * A7 y0 y1 y2 y3 y4 y5)) * (w0 * w1) + (2 * ((26) * C7 y0 y1 y2 y3 y4 y5 + (-8) * B7 y0 y1 y2 y3 y4 y5 + (10) * A7 y0 y1 y2 y3 y4 y5)) * (w0 * w2) + (2 * ((13) * C7 y0 y1 y2 y3 y4 y5 + (-4) * B7 y0 y1 y2 y3 y4 y5 + (5) * A7 y0 y1 y2 y3 y4 y5)) * (w1 * w1) + (2 * ((-32) * C7 y0 y1 y2 y3 y4 y5 + (26) * B7 y0 y1 y2 y3 y4 y5 + (-8) * A7 y0 y1 y2 y3 y4 y5)) * (w1 * w2) + (2 * ((38) * C7 y0 y1 y2 y3 y4 y5 + (-16) * B7 y0 y1 y2 y3 y4 y5 + (13) * A7 y0 y1 y2 y3 y4 y5)) * (w2 * w2) := tuw2 _ _ _ w0 w1 w2
    _ = (7 * (((1) * y0) * ((1) * y0) + ((1) * y1) * ((1) * y1) + ((1) * y2) * ((1) * y2) + ((1) * y3) * ((1) * y3) + ((1) * y4) * ((1) * y4) + ((1) * y5) * ((1) * y5)) - (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5)) * (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5))) * (w0 * w0) + (2 * (7 * (((1) * y0) * ((-1) * y5 + (1) * y1 + (-1) * y0) + ((1) * y1) * ((-1) * y5 + (1) * y2) + ((1) * y2) * ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((1) * y3) * ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y4) * ((1) * y3 + (-1) * y0) + ((1) * y5) * ((-1) * y5 + (1) * y4 + (-1) * y0)) - (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5)) * (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0)))) * (w0 * w1) + (2 * (7 * (((1) * y0) * ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((1) * y1) * ((-1) * y4 + (1) * y3 + (1) * y1) + ((1) * y2) * ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y3) * ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4) * ((1) * y4 + (1) * y2 + (-1) * y1) + ((1) * y5) * ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) - (((1) * y0) + ((1) * y1) + ((1) * y2) + ((1) * y3) + ((1) * y4) + ((1) * y5)) * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)))) * (w0 * w2) + (7 * (((-1) * y5 + (1) * y1 + (-1) * y0) * ((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) * ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) * ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) * ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) * ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0) * ((-1) * y5 + (1) * y4 + (-1) * y0)) - (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0)) * (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0))) * (w1 * w1) + (2 * (7 * (((-1) * y5 + (1) * y1 + (-1) * y0) * ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y5 + (1) * y2) * ((-1) * y4 + (1) * y3 + (1) * y1) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) * ((2) * y2 + (-1) * y1 + (1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) * ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y3 + (-1) * y0) * ((1) * y4 + (1) * y2 + (-1) * y1) + ((-1) * y5 + (1) * y4 + (-1) * y0) * ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) - (((-1) * y5 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y2) + ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) + ((1) * y3 + (-1) * y0) + ((-1) * y5 + (1) * y4 + (-1) * y0)) * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)))) * (w1 * w2) + (7 * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) * ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) * ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) * ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) * ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) * ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0) * ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) - (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0)) * (((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) + ((-1) * y4 + (1) * y3 + (1) * y1) + ((2) * y2 + (-1) * y1 + (1) * y0) + ((1) * y5 + (-1) * y4 + (2) * y3) + ((1) * y4 + (1) * y2 + (-1) * y1) + ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0))) * (w2 * w2) := by
      rw [c00 y0 y1 y2 y3 y4 y5, c01 y0 y1 y2 y3 y4 y5, c02 y0 y1 y2 y3 y4 y5, c11 y0 y1 y2 y3 y4 y5, c12 y0 y1 y2 y3 y4 y5, c22 y0 y1 y2 y3 y4 y5]
    _ = 7 * ((X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2) * (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2)) - ((X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2)) * ((X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) + (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2)) :=
      (qf (X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2) ((1) * y0) ((-1) * y5 + (1) * y1 + (-1) * y0) ((1) * y5 + (-1) * y4 + (1) * y2 + (-1) * y1 + (2) * y0) ((1) * y1) ((-1) * y5 + (1) * y2) ((-1) * y4 + (1) * y3 + (1) * y1) ((1) * y2) ((-1) * y5 + (1) * y3 + (1) * y1 + (-1) * y0) ((2) * y2 + (-1) * y1 + (1) * y0) ((1) * y3) ((-1) * y5 + (1) * y4 + (1) * y2 + (-1) * y0) ((1) * y5 + (-1) * y4 + (2) * y3) ((1) * y4) ((1) * y3 + (-1) * y0) ((1) * y4 + (1) * y2 + (-1) * y1) ((1) * y5) ((-1) * y5 + (1) * y4 + (-1) * y0) ((2) * y5 + (-1) * y4 + (1) * y3 + (-1) * y1 + (1) * y0) w0 w1 w2
        (xe0 y0 y1 y2 y3 y4 y5 w0 w1 w2) (xe1 y0 y1 y2 y3 y4 y5 w0 w1 w2) (xe2 y0 y1 y2 y3 y4 y5 w0 w1 w2) (xe3 y0 y1 y2 y3 y4 y5 w0 w1 w2) (xe4 y0 y1 y2 y3 y4 y5 w0 w1 w2) (xe5 y0 y1 y2 y3 y4 y5 w0 w1 w2)).symm
    _ = _ := (sq_sum (X0 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X1 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X2 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X3 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X4 y0 y1 y2 y3 y4 y5 w0 w1 w2) (X5 y0 y1 y2 y3 y4 y5 w0 w1 w2)).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- tr(u·w²) for w = σ(u) − σ²(u) is Euc7Form.UW2. -/
theorem uw2_tuw (a b c : Int) : Euc7Form.UW2 a b c = TUW a b c (c - 3 * b) (b - 2 * c) (2 * b - c) := by
  unfold Euc7Form.UW2 TUW
  lib_int

end Euc7Pos

#print axioms Euc7Pos.TUW
#print axioms Euc7Pos.A7
#print axioms Euc7Pos.B7
#print axioms Euc7Pos.C7
#print axioms Euc7Pos.X0
#print axioms Euc7Pos.X1
#print axioms Euc7Pos.X2
#print axioms Euc7Pos.X3
#print axioms Euc7Pos.X4
#print axioms Euc7Pos.X5
#print axioms Euc7Pos.sq_sum
#print axioms Euc7Pos.tuw2
#print axioms Euc7Pos.qf
#print axioms Euc7Pos.c00
#print axioms Euc7Pos.c01
#print axioms Euc7Pos.c02
#print axioms Euc7Pos.c11
#print axioms Euc7Pos.c12
#print axioms Euc7Pos.c22
#print axioms Euc7Pos.xe0
#print axioms Euc7Pos.xe1
#print axioms Euc7Pos.xe2
#print axioms Euc7Pos.xe3
#print axioms Euc7Pos.xe4
#print axioms Euc7Pos.xe5
#print axioms Euc7Pos.pos_ident
#print axioms Euc7Pos.uw2_tuw
