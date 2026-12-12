/-
  lib/ThetaBin.lean — T46 shared library (G2101): theta series of positive binary forms ax² + bxy + cy², by box counts the
  kernel evaluates, with a box lemma showing the box contains every representation.

    Qf a b c x y        ax² + bxy + cy²
    cntBox a b c B n    #{(x, y) : |x|, |y| ≤ B, Qf = n}  (Nat recursion)
    thL a b c B T       [r(0), …, r(T−1)]  (box counts)
    disc_y / disc_x     4a·Q = (2ax + by)² + D y²,  4c·Q = (2cy + bx)² + D x²   (D = 4ac − b²)
    box_gen             Q = n, D > 0, 4a·n < D(by+1)², 4c·n < D(bx+1)²  ⇒  |y| ≤ by ∧ |x| ≤ bx
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Theta11Box

namespace LibThetaBin
open LibTheta11Box

def Qf (a b c x y : Int) : Int := a * (x * x) + b * (x * y) + c * (y * y)

def cntRow (a b c : Int) (B : Nat) (n x : Int) : Nat → Nat
  | 0 => 0
  | j + 1 => cntRow a b c B n x j + (if Qf a b c x ((j : Int) - (B : Int)) = n then 1 else 0)

def cntUp (a b c : Int) (B : Nat) (n : Int) : Nat → Nat
  | 0 => 0
  | i + 1 => cntUp a b c B n i + cntRow a b c B n ((i : Int) - (B : Int)) (2 * B + 1)

def cntBox (a b c : Int) (B : Nat) (n : Int) : Nat := cntUp a b c B n (2 * B + 1)

def thL (a b c : Int) (B : Nat) : Nat → List Int
  | 0 => []
  | t + 1 => thL a b c B t ++ [(cntBox a b c B t : Int)]

theorem disc_y (a b c x y : Int) :
    4 * a * Qf a b c x y = (2 * a * x + b * y) * (2 * a * x + b * y) + (4 * a * c - b * b) * (y * y) := by
  unfold Qf; lib_int

theorem disc_x (a b c x y : Int) :
    4 * c * Qf a b c x y = (2 * c * y + b * x) * (2 * c * y + b * x) + (4 * a * c - b * b) * (x * x) := by
  unfold Qf; lib_int

/-- **Box lemma** for a positive form (a, c, D = 4ac − b² given as natural numbers). -/
theorem box_gen (a b c : Int) (na nc D : Nat) (ha : a = (na : Int)) (hc : c = (nc : Int)) (hD : 4 * a * c - b * b = (D : Int))
    (x y : Int) (n : Nat) (h : Qf a b c x y = (n : Int)) (bx by' : Nat)
    (hy : 4 * na * n < D * ((by' + 1) * (by' + 1))) (hx : 4 * nc * n < D * ((bx + 1) * (bx + 1))) :
    y.natAbs ≤ by' ∧ x.natAbs ≤ bx := by
  have ey := sq_split (4 * na) D (2 * a * x + b * y) y (Qf a b c x y) n h
    (by rw [← hD, show ((4 * na : Nat) : Int) = 4 * a by rw [ha]; rfl]; exact disc_y a b c x y)
  have ex := sq_split (4 * nc) D (2 * c * y + b * x) x (Qf a b c x y) n h
    (by rw [← hD, show ((4 * nc : Nat) : Int) = 4 * c by rw [hc]; rfl]; exact disc_x a b c x y)
  refine ⟨small_sq D (4 * na) n y.natAbs by' ?_ hy, small_sq D (4 * nc) n x.natAbs bx ?_ hx⟩
  · rw [← ey]; exact Nat.le_add_left _ _
  · rw [← ex]; exact Nat.le_add_left _ _

end LibThetaBin

#print axioms LibThetaBin.disc_y
#print axioms LibThetaBin.disc_x
#print axioms LibThetaBin.box_gen
