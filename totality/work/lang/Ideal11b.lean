/-
  lang/Ideal11b — T51 / G4 (b2), (E1b uniform) row 2, step (U2b) for the class A (O² with H₂ = Hi(2, θ, 2)):
  **H₂ on I_c = {α ≡ c β (mod p)} is p times a unimodular Hermitian form**.  With Q(c) = 2 N c + Tr(c̄ θ) + 2 and
  b′ = 2c̄ + θ̄:
    ring_id2   H₂(c x + p y, x) = Q(c) N x + p (Tr(x̄ b′ y) + 2p N y)
    norm_b     N b′ = 2 Q(c) − 1
    scaled2    Q(c) = p A ⇒ H₂(c x + p y, x) = p · Hi(A, b′, 2p)(x, y)
    unimod2    then A · 2p − N b′ = 1
  so lang/HermFinal.final applies: I_c with H₂/p is isometric to Λ or to A.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Ideal11
import lib.IntRing

namespace Ideal11b

open Euc11 (en)
open HermRed (ml cj tr)
open HermChange (Hi add)

/-- Q(c) = 2 N c + Tr(c̄ θ) + 2. -/
def Q (c : Int × Int) : Int := 2 * en c + tr (ml (cj c) (0, 1)) + 2

/-- b′ = 2c̄ + θ̄. -/
def bp (c : Int × Int) : Int × Int := add (ml (2, 0) (cj c)) (cj (0, 1))

theorem ring_id2 (p : Int) (c x y : Int × Int) :
    Hi 2 (0, 1) 2 (add (ml c x) (ml (Ideal11.sc p) y)) x
      = Q c * en x + p * (tr (ml (cj x) (ml (bp c) y)) + 2 * p * en y) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show (2) * ((((c1) * (x1) - 3 * ((c2) * (x2))) + ((p) * (y1) - 3 * ((0) * (y2)))) * (((c1) * (x1) - 3 * ((c2) * (x2))) + ((p) * (y1) - 3 * ((0) * (y2)))) + (((c1) * (x1) - 3 * ((c2) * (x2))) + ((p) * (y1) - 3 * ((0) * (y2)))) * (((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2))) + 3 * ((((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2))) * (((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2))))) + (2 * (((((c1) * (x1) - 3 * ((c2) * (x2))) + ((p) * (y1) - 3 * ((0) * (y2)))) + (((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2)))) * ((0) * (x1) - 3 * ((1) * (x2))) - 3 * ((-(((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2)))) * ((0) * (x2) + (1) * (x1) + (1) * (x2)))) + (((((c1) * (x1) - 3 * ((c2) * (x2))) + ((p) * (y1) - 3 * ((0) * (y2)))) + (((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2)))) * ((0) * (x2) + (1) * (x1) + (1) * (x2)) + (-(((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2)))) * ((0) * (x1) - 3 * ((1) * (x2))) + (-(((c1) * (x2) + (c2) * (x1) + (c2) * (x2)) + ((p) * (y2) + (0) * (y1) + (0) * (y2)))) * ((0) * (x2) + (1) * (x1) + (1) * (x2)))) + (2) * ((x1) * (x1) + (x1) * (x2) + 3 * ((x2) * (x2)))
    = (2 * ((c1) * (c1) + (c1) * (c2) + 3 * ((c2) * (c2))) + (2 * (((c1) + (c2)) * (0) - 3 * ((-(c2)) * (1))) + (((c1) + (c2)) * (1) + (-(c2)) * (0) + (-(c2)) * (1))) + 2) * ((x1) * (x1) + (x1) * (x2) + 3 * ((x2) * (x2))) + p * ((2 * (((x1) + (x2)) * ((((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) * (y1) - 3 * ((((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y2))) - 3 * ((-(x2)) * ((((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) * (y2) + (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y1) + (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y2)))) + (((x1) + (x2)) * ((((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) * (y2) + (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y1) + (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y2)) + (-(x2)) * ((((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) * (y1) - 3 * ((((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y2))) + (-(x2)) * ((((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) * (y2) + (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y1) + (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (y2)))) + 2 * p * ((y1) * (y1) + (y1) * (y2) + 3 * ((y2) * (y2))))
  lib_int

theorem norm_b (c : Int × Int) : en (bp c) = 2 * Q c - 1 := by
  obtain ⟨c1, c2⟩ := c
  show (((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) * (((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) + (((2) * ((c1) + (c2)) - 3 * ((0) * (-(c2)))) + ((0) + (1))) * (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) + 3 * ((((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))) * (((2) * (-(c2)) + (0) * ((c1) + (c2)) + (0) * (-(c2))) + (-(1))))
    = 2 * (2 * ((c1) * (c1) + (c1) * (c2) + 3 * ((c2) * (c2))) + (2 * (((c1) + (c2)) * (0) - 3 * ((-(c2)) * (1))) + (((c1) + (c2)) * (1) + (-(c2)) * (0) + (-(c2)) * (1))) + 2) - 1
  lib_int

/-- **Q(c) = p A ⇒ H₂ on I_c is p · Hi(A, b′, 2p).** -/
theorem scaled2 (p A : Int) (c : Int × Int) (hA : Q c = p * A) (x y : Int × Int) :
    Hi 2 (0, 1) 2 (add (ml c x) (ml (Ideal11.sc p) y)) x = p * Hi A (bp c) (2 * p) x y := by
  rw [ring_id2, hA]
  show p * A * en x + p * (tr (ml (cj x) (ml (bp c) y)) + 2 * p * en y)
    = p * (A * en x + tr (ml (cj x) (ml (bp c) y)) + 2 * p * en y)
  lib_int

/-- **unimodular: A · 2p − N b′ = 1.** -/
theorem unimod2 (p A : Int) (c : Int × Int) (hA : Q c = p * A) : A * (2 * p) - en (bp c) = 1 := by
  rw [norm_b, hA]
  lib_int

end Ideal11b

#print axioms Ideal11b.Q
#print axioms Ideal11b.bp
#print axioms Ideal11b.ring_id2
#print axioms Ideal11b.norm_b
#print axioms Ideal11b.scaled2
#print axioms Ideal11b.unimod2
