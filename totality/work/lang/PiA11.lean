/-
  lang/PiA11 — T51 / G4 (b2), (E1b uniform) step (L4), row 2 at a split prime p = 2m + 3: **the two π-lattices of
  the class A = (O², H₂)**.  For ρ ∈ O of norm p and s = (p + 1)/2 = m + 2,
    M_ρ = {(α, β) : ρ | α + s θ β, ρ̄ | β},   (a, b) ↦ (ρ a − s θ ρ̄ b, ρ̄ b),
    H₂(ρ a − s θ ρ̄ b, ρ̄ b) = p · Hi(2, −θ ρ̄², C)(a, b),   C = 6 s (s − 1) + 2,   2 C − N(θ ρ̄²) = 1
  (h2_poly: the difference is (1 + N ρ − 2 s) Tr(ā θ ρ̄² b) = 0), so lang/TypeGen11.type_gen applies:
    pa_type   Σ_{box4 B} [x ∈ M_ρ ∧ H₂ x = p N] = r₁(N) for every N, or = r_A(N) for every N.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.TypeGen11
import lang.PiCnt11
import lang.InertRow11b
import lib.IntRing

namespace PiA11

open DetChain YMChain FiniteRecChain BijCount
open Euc11 (en)
open HermRed (ml cj tr)
open HermChange (Hi add sub sc)

variable (m : Nat)

/-- t = m + 1, s = t + 1 = (p + 1)/2. -/
abbrev tt : Int := ((m + 1 : Nat) : Int)

def th : Int × Int := ((0 : Int), (1 : Int))

/-- α + s θ β. -/
def sh (x : P4) : Int × Int := add x.1 (sc (tt m + 1) (ml th x.2))

/-- membership in M_ρ. -/
abbrev memA (ρ : Int × Int) (x : P4) : Prop :=
  PiCnt11.mem (2 * m + 1 + 1) ρ (sh m x) ∧ PiCnt11.mem (2 * m + 1 + 1) (cj ρ) x.2

def PA (ρ : Int × Int) (N : Nat) (x : P4) : Int :=
  if memA m ρ x ∧ IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) then 1 else 0

def psiA (ρ : Int × Int) (x : P4) : P4 :=
  (PiCnt11.dq (2 * m + 1 + 1) (ml (sh m x) (cj ρ)), PiCnt11.dq (2 * m + 1 + 1) (ml x.2 (cj (cj ρ))))

def phiA (ρ : Int × Int) (u : P4) : P4 :=
  (sub (ml ρ u.1) (sc (tt m + 1) (ml th (ml (cj ρ) u.2))), ml (cj ρ) u.2)

def cA (ρ : Int × Int) : Int × Int := ml ((0 : Int), (-1 : Int)) (ml (cj ρ) (cj ρ))

def CA : Nat := 6 * ((m + 1 + 1) * (m + 1)) + 2

/-- the left side with P = ρa, Y = ρ̄b as atoms (W = θY). -/
theorem lhs_at (p1 p2 y1 y2 t : Int) :
    (2 * ((p1 - ((t + 1) * (0 * y1 - 3 * (1 * y2)))) * (p1 - ((t + 1) * (0 * y1 - 3 * (1 * y2)))) + (p1 - ((t + 1) * (0 * y1 - 3 * (1 * y2)))) * (p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2))) + 3 * ((p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2))) * (p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2))))) + (2 * (((p1 - ((t + 1) * (0 * y1 - 3 * (1 * y2)))) + (p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2)))) * (0 * y1 - 3 * (1 * y2)) - 3 * ((-(p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2)))) * (0 * y2 + 1 * y1 + 1 * y2))) + (((p1 - ((t + 1) * (0 * y1 - 3 * (1 * y2)))) + (p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2)))) * (0 * y2 + 1 * y1 + 1 * y2) + (-(p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2)))) * (0 * y1 - 3 * (1 * y2)) + (-(p2 - ((t + 1) * (0 * y2 + 1 * y1 + 1 * y2)))) * (0 * y2 + 1 * y1 + 1 * y2))) + 2 * (y1 * y1 + y1 * y2 + 3 * (y2 * y2)))
      = 2 * (p1 * p1 + p1 * p2 + 3 * (p2 * p2)) + (1 - 2 * (t + 1)) * (2 * (p1 * (-3 * y2)) + p1 * (y1 + y2) + p2 * (-3 * y2) + 6 * (p2 * (y1 + y2))) + (6 * ((t + 1) * t) + 2) * (y1 * y1 + y1 * y2 + 3 * (y2 * y2)) := by
  lib_int

theorem en_P (r1 r2 a1 a2 : Int) : ((r1 * a1 - 3 * (r2 * a2)) * (r1 * a1 - 3 * (r2 * a2)) + (r1 * a1 - 3 * (r2 * a2)) * (r1 * a2 + r2 * a1 + r2 * a2) + 3 * ((r1 * a2 + r2 * a1 + r2 * a2) * (r1 * a2 + r2 * a1 + r2 * a2))) = (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) * (a1 * a1 + a1 * a2 + 3 * (a2 * a2)) := by
  lib_int

theorem en_Y (r1 r2 b1 b2 : Int) : (((r1 + r2) * b1 - 3 * ((-r2) * b2)) * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + ((r1 + r2) * b1 - 3 * ((-r2) * b2)) * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 3 * (((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))) = (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) * (b1 * b1 + b1 * b2 + 3 * (b2 * b2)) := by
  lib_int

theorem b_PW (r1 r2 a1 a2 b1 b2 : Int) :
    (2 * ((r1 * a1 - 3 * (r2 * a2)) * (-3 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))) + (r1 * a1 - 3 * (r2 * a2)) * (((r1 + r2) * b1 - 3 * ((-r2) * b2)) + ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)) + (r1 * a2 + r2 * a1 + r2 * a2) * (-3 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)) + 6 * ((r1 * a2 + r2 * a1 + r2 * a2) * (((r1 + r2) * b1 - 3 * ((-r2) * b2)) + ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))
      = (2 * ((a1 + a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b1 - 3 * ((0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2)) - 3 * ((-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2))) + ((a1 + a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2) + (-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b1 - 3 * ((0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2)) + (-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2))) := by
  lib_int

theorem t_neg (z1 z2 a1 a2 b1 b2 : Int) : (2 * ((a1 + a2) * ((0 * z1 - 3 * ((-1) * z2)) * b1 - 3 * ((0 * z2 + (-1) * z1 + (-1) * z2) * b2)) - 3 * ((-a2) * ((0 * z1 - 3 * ((-1) * z2)) * b2 + (0 * z2 + (-1) * z1 + (-1) * z2) * b1 + (0 * z2 + (-1) * z1 + (-1) * z2) * b2))) + ((a1 + a2) * ((0 * z1 - 3 * ((-1) * z2)) * b2 + (0 * z2 + (-1) * z1 + (-1) * z2) * b1 + (0 * z2 + (-1) * z1 + (-1) * z2) * b2) + (-a2) * ((0 * z1 - 3 * ((-1) * z2)) * b1 - 3 * ((0 * z2 + (-1) * z1 + (-1) * z2) * b2)) + (-a2) * ((0 * z1 - 3 * ((-1) * z2)) * b2 + (0 * z2 + (-1) * z1 + (-1) * z2) * b1 + (0 * z2 + (-1) * z1 + (-1) * z2) * b2))) = -((2 * ((a1 + a2) * ((0 * z1 - 3 * (1 * z2)) * b1 - 3 * ((0 * z2 + 1 * z1 + 1 * z2) * b2)) - 3 * ((-a2) * ((0 * z1 - 3 * (1 * z2)) * b2 + (0 * z2 + 1 * z1 + 1 * z2) * b1 + (0 * z2 + 1 * z1 + 1 * z2) * b2))) + ((a1 + a2) * ((0 * z1 - 3 * (1 * z2)) * b2 + (0 * z2 + 1 * z1 + 1 * z2) * b1 + (0 * z2 + 1 * z1 + 1 * z2) * b2) + (-a2) * ((0 * z1 - 3 * (1 * z2)) * b1 - 3 * ((0 * z2 + 1 * z1 + 1 * z2) * b2)) + (-a2) * ((0 * z1 - 3 * (1 * z2)) * b2 + (0 * z2 + 1 * z1 + 1 * z2) * b1 + (0 * z2 + 1 * z1 + 1 * z2) * b2)))) := by
  lib_int

theorem fin_at (R E F u t : Int) :
    2 * (R * E) + (1 - 2 * (t + 1)) * u + (6 * ((t + 1) * t) + 2) * (R * F)
      = R * (2 * E + -u + (6 * ((t + 1) * t) + 2) * F) + (1 + R - 2 * (t + 1)) * u := by
  lib_int

theorem h2_poly (r1 r2 a1 a2 b1 b2 t : Int) :
    (2 * (((r1 * a1 - 3 * (r2 * a2)) - ((t + 1) * (0 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) - 3 * (1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) * ((r1 * a1 - 3 * (r2 * a2)) - ((t + 1) * (0 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) - 3 * (1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) + ((r1 * a1 - 3 * (r2 * a2)) - ((t + 1) * (0 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) - 3 * (1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) * ((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)))) + 3 * (((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)))) * ((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)))))) + (2 * ((((r1 * a1 - 3 * (r2 * a2)) - ((t + 1) * (0 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) - 3 * (1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) + ((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) * (0 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) - 3 * (1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))) - 3 * ((-((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)))) + ((((r1 * a1 - 3 * (r2 * a2)) - ((t + 1) * (0 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) - 3 * (1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) + ((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)) + (-((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) * (0 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) - 3 * (1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))) + (-((r1 * a2 + r2 * a1 + r2 * a2) - ((t + 1) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))) * (0 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 1 * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + 1 * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2)))) + 2 * (((r1 + r2) * b1 - 3 * ((-r2) * b2)) * ((r1 + r2) * b1 - 3 * ((-r2) * b2)) + ((r1 + r2) * b1 - 3 * ((-r2) * b2)) * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) + 3 * (((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) * ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2))))
      = (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) * (2 * (a1 * a1 + a1 * a2 + 3 * (a2 * a2)) + (2 * ((a1 + a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * ((-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b1 - 3 * ((0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2)) - 3 * ((-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * ((-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2))) + ((a1 + a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * ((-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2) + (-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * ((-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b1 - 3 * ((0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2)) + (-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * ((-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + (-1) * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + (-1) * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2))) + (6 * ((t + 1) * t) + 2) * (b1 * b1 + b1 * b2 + 3 * (b2 * b2))) + (1 + (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) - 2 * (t + 1)) * (2 * ((a1 + a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b1 - 3 * ((0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2)) - 3 * ((-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2))) + ((a1 + a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2) + (-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b1 - 3 * ((0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2)) + (-a2) * ((0 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) - 3 * (1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)))) * b2 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b1 + (0 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) + 1 * ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) + 1 * ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2))) * b2))) := by
  rw [lhs_at (r1 * a1 - 3 * (r2 * a2)) (r1 * a2 + r2 * a1 + r2 * a2) ((r1 + r2) * b1 - 3 * ((-r2) * b2)) ((r1 + r2) * b2 + (-r2) * b1 + (-r2) * b2) t, en_P, en_Y, b_PW, t_neg ((r1 + r2) * (r1 + r2) - 3 * ((-r2) * (-r2))) ((r1 + r2) * (-r2) + (-r2) * (r1 + r2) + (-r2) * (-r2)) a1 a2 b1 b2]
  exact fin_at _ _ _ _ _

theorem ca_cast : ((CA m : Nat) : Int) = 6 * ((tt m + 1) * tt m) + 2 := rfl

theorem p_eq : ((2 * m + 1 + 1 + 1 : Nat) : Int) = 2 * tt m + 1 :=
  (congrArg Int.ofNat (show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by lib_nat)).trans rfl

/-- **H₂ on the parametrisation is p · Hi(2, cA, C).** -/
theorem h2_phiA (ρ : Int × Int) (hρ : en ρ = ((2 * m + 1 + 1 + 1 : Nat) : Int)) (u : P4) :
    IdealCnt11b.h2 (phiA m ρ u)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) * Hi ((1 + 1 : Nat) : Int) (cA ρ) ((CA m : Nat) : Int) u.1 u.2 := by
  obtain ⟨r1, r2⟩ := ρ
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := u
  have h := h2_poly r1 r2 a1 a2 b1 b2 (tt m)
  have hE : en (r1, r2) = 2 * tt m + 1 := hρ.trans (p_eq m)
  have hz : 1 + en (r1, r2) - 2 * (tt m + 1) = 0 := by
    rw [hE]; generalize tt m = t; lib_int
  calc IdealCnt11b.h2 (phiA m (r1, r2) ((a1, a2), (b1, b2)))
        = en (r1, r2) * Hi 2 (cA (r1, r2)) (6 * ((tt m + 1) * tt m) + 2) (a1, a2) (b1, b2)
          + (1 + en (r1, r2) - 2 * (tt m + 1)) * tr (ml (cj (a1, a2)) (ml (ml th (ml (cj (r1, r2)) (cj (r1, r2)))) (b1, b2))) := h
    _ = en (r1, r2) * Hi 2 (cA (r1, r2)) (6 * ((tt m + 1) * tt m) + 2) (a1, a2) (b1, b2) := by
          rw [hz]
          generalize en (r1, r2) * Hi 2 (cA (r1, r2)) (6 * ((tt m + 1) * tt m) + 2) (a1, a2) (b1, b2) = w
          generalize tr (ml (cj (a1, a2)) (ml (ml th (ml (cj (r1, r2)) (cj (r1, r2)))) (b1, b2))) = v
          lib_int
    _ = _ := by rw [hρ]; rfl

theorem en_cA (ρ : Int × Int) : en (cA ρ) = 3 * (en ρ * en ρ) := by
  unfold cA
  rw [Ideal11.en_ml, Ideal11.en_ml, Ideal11.en_cj]
  show (0 * 0 + 0 * (-1) + 3 * ((-1) * (-1))) * (en ρ * en ρ) = 3 * (en ρ * en ρ)
  generalize en ρ = E
  lib_int

/-- 2 C − N(cA) = 1. -/
theorem unimodA (ρ : Int × Int) (hρ : en ρ = ((2 * m + 1 + 1 + 1 : Nat) : Int)) :
    ((1 + 1 : Nat) : Int) * ((CA m : Nat) : Int) - en (cA ρ) = 1 := by
  rw [ca_cast, en_cA, hρ, p_eq]
  show 2 * (6 * ((tt m + 1) * tt m) + 2) - 3 * ((2 * tt m + 1) * (2 * tt m + 1)) = 1
  generalize tt m = t
  lib_int

theorem sub_add' (a y : Int × Int) : sub (add a y) y = a :=
  Prod.ext (show a.1 + y.1 - y.1 = a.1 by lib_int) (show a.2 + y.2 - y.2 = a.2 by lib_int)
theorem add_sub' (a y : Int × Int) : add (sub a y) y = a :=
  Prod.ext (show a.1 - y.1 + y.1 = a.1 by lib_int) (show a.2 - y.2 + y.2 = a.2 by lib_int)

theorem sh_phiA (ρ : Int × Int) (u : P4) : sh m (phiA m ρ u) = ml ρ u.1 :=
  add_sub' _ _

theorem en_cj' (ρ : Int × Int) (hρ : en ρ = ((2 * m + 1 + 1 + 1 : Nat) : Int)) :
    en (cj ρ) = ((2 * m + 1 + 1 + 1 : Nat) : Int) := (Ideal11.en_cj ρ).trans hρ

/-- **the type of M_ρ.** -/
theorem pa_type (ρ : Int × Int) (hρ : en ρ = ((2 * m + 1 + 1 + 1 : Nat) : Int)) :
    (∀ N B2 : Nat, (∀ u : P4, Hi ((1 + 1 : Nat) : Int) (cA ρ) ((CA m : Nat) : Int) u.1 u.2 = (N : Int) → inB B2 (phiA m ρ u)) →
        sumK ZZ (PA m ρ N) (box4 B2) = Iso11T2z.S1 N) ∨
    (∀ N B2 : Nat, (∀ u : P4, Hi ((1 + 1 : Nat) : Int) (cA ρ) ((CA m : Nat) : Int) u.1 u.2 = (N : Int) → inB B2 (phiA m ρ u)) →
        sumK ZZ (PA m ρ N) (box4 B2) = Iso11T2z.SA N) := by
  refine TypeGen11.type_gen (cA ρ) (CA m) (unimodA m ρ hρ) (PA m ρ) (psiA m ρ) (phiA m ρ) ?_ ?_
  · intro N x hx
    have hc : memA m ρ x ∧ IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) := by
      by_cases k : memA m ρ x ∧ IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
      · exact k
      · exact absurd (by unfold PA; rw [ite_neg' _ _ k]; rfl) hx
    obtain ⟨⟨m1, m2⟩, hq⟩ := hc
    have b1 := PiCnt11.back (2 * m + 1 + 1) ρ (sh m x) hρ m1
    have b2 := PiCnt11.back (2 * m + 1 + 1) (cj ρ) x.2 (en_cj' m ρ hρ) m2
    have bk : phiA m ρ (psiA m ρ x) = x := by
      obtain ⟨x1, x2⟩ := x
      refine Prod.ext ?_ b2
      show sub (ml ρ (PiCnt11.dq (2 * m + 1 + 1) (ml (sh m (x1, x2)) (cj ρ))))
          (sc (tt m + 1) (ml th (ml (cj ρ) (PiCnt11.dq (2 * m + 1 + 1) (ml x2 (cj (cj ρ))))))) = x1
      rw [b1, b2]
      exact sub_add' _ _
    have hy : Hi ((1 + 1 : Nat) : Int) (cA ρ) ((CA m : Nat) : Int) (psiA m ρ x).1 (psiA m ρ x).2 = (N : Int) := by
      apply ScaleCnt11.cancel (2 * m + 1 + 1)
      rw [← h2_phiA m ρ hρ, bk, hq]
    refine ⟨bk, hy, ?_⟩
    unfold PA
    rw [ite_pos' _ _ ⟨⟨m1, m2⟩, hq⟩]
  · intro N u hu
    obtain ⟨u1, u2⟩ := u
    have hs := sh_phiA m ρ (u1, u2)
    refine ⟨?_, ?_⟩
    · show (PiCnt11.dq (2 * m + 1 + 1) (ml (sh m (phiA m ρ (u1, u2))) (cj ρ)),
          PiCnt11.dq (2 * m + 1 + 1) (ml (ml (cj ρ) u2) (cj (cj ρ)))) = (u1, u2)
      rw [hs]
      exact Prod.ext (PiCnt11.dq_ml (2 * m + 1 + 1) ρ u1 hρ) (PiCnt11.dq_ml (2 * m + 1 + 1) (cj ρ) u2 (en_cj' m ρ hρ))
    · have hq : IdealCnt11b.h2 (phiA m ρ (u1, u2)) = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) := by
        rw [h2_phiA m ρ hρ, hu]
      have mm : memA m ρ (phiA m ρ (u1, u2)) := by
        refine ⟨?_, PiCnt11.mem_ml (2 * m + 1 + 1) (cj ρ) u2 (en_cj' m ρ hρ)⟩
        show PiCnt11.mem (2 * m + 1 + 1) ρ (sh m (phiA m ρ (u1, u2)))
        rw [hs]
        exact PiCnt11.mem_ml (2 * m + 1 + 1) ρ u1 hρ
      unfold PA
      rw [ite_pos' _ _ ⟨mm, hq⟩]

end PiA11

#print axioms PiA11.tt
#print axioms PiA11.th
#print axioms PiA11.sh
#print axioms PiA11.memA
#print axioms PiA11.PA
#print axioms PiA11.psiA
#print axioms PiA11.phiA
#print axioms PiA11.cA
#print axioms PiA11.CA
#print axioms PiA11.lhs_at
#print axioms PiA11.en_P
#print axioms PiA11.en_Y
#print axioms PiA11.b_PW
#print axioms PiA11.t_neg
#print axioms PiA11.fin_at
#print axioms PiA11.h2_poly
#print axioms PiA11.ca_cast
#print axioms PiA11.p_eq
#print axioms PiA11.h2_phiA
#print axioms PiA11.en_cA
#print axioms PiA11.unimodA
#print axioms PiA11.sub_add'
#print axioms PiA11.add_sub'
#print axioms PiA11.sh_phiA
#print axioms PiA11.en_cj'
#print axioms PiA11.pa_type
