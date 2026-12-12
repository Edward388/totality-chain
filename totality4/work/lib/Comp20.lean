/-
  lib/Comp20.lean — T46 shared library (G1547a, discriminant −20, class number 2): Gauss composition of the two
  reduced forms f₁ = x² + 5y² (principal) and f₂ = 2x² + 2xy + 3y² (the class of I = (2, 1 + √−5)).

  From α = x + y√−5 and β = 2u + v(1 + √−5) (so N(β) = 2 f₂(u, v)):
    comp12     f₁(x, y) · f₂(u, v) = f₂(xu − yu − 3yv, xv + 2yu + yv)            (αβ ∈ I)
    comp22     f₂(u, v) · f₂(u′, v′) = f₁(2uu′ + uv′ + vu′ − 2vv′, uv′ + vu′ + vv′)   (ββ′ ∈ I² = (2))
    comp11     f₁(x, y) · f₁(x′, y′) = f₁(xx′ − 5yy′, xy′ + yx′)
  and the conjugate (β̄) versions comp12c, comp22c. Also the genus tables over residues a, b mod 20:
    chk1_true  f₁(a, b) mod 20 odd and prime to 5 ⇒ ≡ 1, 9 (mod 20)
    chk2_true  f₂(a, b) mod 20 odd and prime to 5 ⇒ ≡ 3, 7 (mod 20)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta8

namespace LibComp20
open LibMod LibChi11

def f1 (x y : Int) : Int := x * x + 5 * (y * y)
def f2 (x y : Int) : Int := 2 * (x * x) + 2 * (x * y) + 3 * (y * y)

theorem comp11 (x y x' y' : Int) : f1 x y * f1 x' y' = f1 (x * x' - 5 * (y * y')) (x * y' + y * x') := by
  unfold f1; lib_int

theorem comp12 (x y u v : Int) : f1 x y * f2 u v = f2 (x * u - y * u - 3 * (y * v)) (x * v + 2 * (y * u) + y * v) := by
  unfold f1 f2; lib_int

/-- with the conjugate α̅ = x − y√−5 -/
theorem comp12c (x y u v : Int) : f1 x y * f2 u v = f2 (x * u + y * u + 3 * (y * v)) (x * v - 2 * (y * u) - y * v) := by
  unfold f1 f2; lib_int

theorem comp22 (u v u' v' : Int) :
    f2 u v * f2 u' v' = f1 (2 * (u * u') + u * v' + v * u' - 2 * (v * v')) (u * v' + v * u' + v * v') := by
  unfold f1 f2; lib_int

/-- with the conjugate β̄′ (β̄′ = 2u′ + v′(1 − √−5), N = 2f₂) -/
theorem comp22c (u v u' v' : Int) :
    f2 u v * f2 u' v' = f1 (2 * (u * u') + u * v' + v * u' + 3 * (v * v')) (v * u' - u * v') := by
  unfold f1 f2; lib_int

/-- residues r of f₁ mod 20 over x, y mod 20 that are odd and prime to 5 lie in {1, 9} -/
def chk1 : Bool := allB 20 (fun a => allB 20 (fun b =>
  let r := md 20 (a * a + 5 * (b * b))
  (Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || Nat.beq r 1 || Nat.beq r 9))

def chk2 : Bool := allB 20 (fun a => allB 20 (fun b =>
  let r := md 20 (2 * (a * a) + 2 * (a * b) + 3 * (b * b))
  (Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || Nat.beq r 3 || Nat.beq r 7))

set_option maxRecDepth 100000 in
theorem chk1_true : chk1 = true := by decide
set_option maxRecDepth 100000 in
theorem chk2_true : chk2 = true := by decide

end LibComp20

#print axioms LibComp20.comp11
#print axioms LibComp20.comp12
#print axioms LibComp20.comp12c
#print axioms LibComp20.comp22
#print axioms LibComp20.comp22c
#print axioms LibComp20.chk1_true
#print axioms LibComp20.chk2_true
