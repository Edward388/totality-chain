/-
  bsd/ChordOn.lean — T39F-E1c (the sum lies on E): over any commutative ring without zero divisors, for the general
  Weierstrass form F(x, y) = y^2 + a1 x y + a3 y - x^3 - a2 x^2 - a4 x - a6, the chord and tangent sums lie on the curve.
  With the line y = l (x - x1) + y1 and x3 = l^2 + a1 l - a2 - x1 - x2 the exact identity
      F(x, l (x - x1) + y1) + (x - x1)(x - x2)(x - x3) = alpha x + beta
  holds; alpha x1 + beta = 0 and alpha x2 + beta = 0 give alpha = beta = 0 when x1 /= x2 (chord), and for x2 = x1
  alpha = F_x + l F_y at (x1, y1), which vanishes for the tangent slope. The sum is (x3, y3) with
  y3 = -(l (x3 - x1) + y1) - a1 x3 - a3, and F(x, -y - a1 x - a3) = F(x, y).
    wF, x3c, lineY, y3c, alpha, beta     the data
    chord_poly, flip_y                   the identities
    line_root                            F(x3, line) = 0 from alpha = beta = 0
    chord_on, tan_on                     the chord and tangent sums lie on the curve
  Lean 4 core plus lib/RingTac. Proofs by hand.
-/
import lib.RingTac

namespace ChordOn
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- F(x, y) = y^2 + a1 x y + a3 y - x^3 - a2 x^2 - a4 x - a6. -/
def wF (a1 a2 a3 a4 a6 x y : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add (K.mul y y) (K.mul a1 (K.mul x y))) (K.mul a3 y))
    (K.neg (K.mul x (K.mul x x)))) (K.neg (K.mul a2 (K.mul x x)))) (K.neg (K.mul a4 x))) (K.neg a6)

def x3c (a1 a2 l x1 x2 : R) : R := K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x1)) (K.neg x2)

def lineY (l x1 y1 x : R) : R := K.add (K.mul l (K.add x (K.neg x1))) y1

def y3c (a1 a3 l x1 y1 x3 : R) : R := K.add (K.add (K.neg (lineY K l x1 y1 x3)) (K.neg (K.mul a1 x3))) (K.neg a3)

/-- nu = y1 - l x1. -/
def nu (l x1 y1 : R) : R := K.add y1 (K.neg (K.mul l x1))

def alpha (a1 a2 a3 a4 l x1 y1 x2 : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.mul l (nu K l x1 y1)) (K.mul l (nu K l x1 y1))) (K.mul a1 (nu K l x1 y1)))
    (K.mul a3 l)) (K.neg a4))
    (K.add (K.add (K.mul x1 x2) (K.mul x1 (x3c K a1 a2 l x1 x2))) (K.mul x2 (x3c K a1 a2 l x1 x2)))

def beta (a1 a2 a3 a6 l x1 y1 x2 : R) : R :=
  K.add (K.add (K.add (K.mul (nu K l x1 y1) (nu K l x1 y1)) (K.mul a3 (nu K l x1 y1))) (K.neg a6))
    (K.neg (K.mul x1 (K.mul x2 (x3c K a1 a2 l x1 x2))))

/-- **The line identity.** -/
theorem chord_poly (a1 a2 a3 a4 a6 l x1 y1 x2 x : R) :
    K.add (wF K a1 a2 a3 a4 a6 x (lineY K l x1 y1 x))
      (K.mul (K.add x (K.neg x1)) (K.mul (K.add x (K.neg x2)) (K.add x (K.neg (x3c K a1 a2 l x1 x2)))))
      = K.add (K.mul (alpha K a1 a2 a3 a4 l x1 y1 x2) x) (beta K a1 a2 a3 a6 l x1 y1 x2) := by
  unfold wF lineY alpha beta nu x3c
  lib_ring

/-- **The reflection y -> -y - a1 x - a3 keeps F.** -/
theorem flip_y (a1 a2 a3 a4 a6 x y : R) :
    wF K a1 a2 a3 a4 a6 x (K.add (K.add (K.neg y) (K.neg (K.mul a1 x))) (K.neg a3)) = wF K a1 a2 a3 a4 a6 x y := by
  unfold wF
  lib_ring

theorem line_at (l x1 y1 : R) : lineY K l x1 y1 x1 = y1 := by
  unfold lineY
  lib_ring

/-- **alpha = beta = 0 puts the third point on the curve.** -/
theorem line_root (a1 a2 a3 a4 a6 l x1 y1 x2 : R) (ha : alpha K a1 a2 a3 a4 l x1 y1 x2 = K.zero)
    (hb : beta K a1 a2 a3 a6 l x1 y1 x2 = K.zero) :
    wF K a1 a2 a3 a4 a6 (x3c K a1 a2 l x1 x2) (y3c K a1 a3 l x1 y1 (x3c K a1 a2 l x1 x2)) = K.zero := by
  have e := chord_poly K a1 a2 a3 a4 a6 l x1 y1 x2 (x3c K a1 a2 l x1 x2)
  rw [ha, hb] at e
  show wF K a1 a2 a3 a4 a6 _ (K.add (K.add (K.neg (lineY K l x1 y1 _)) (K.neg (K.mul a1 _))) (K.neg a3)) = K.zero
  rw [flip_y]
  revert e
  generalize wF K a1 a2 a3 a4 a6 (x3c K a1 a2 l x1 x2) (lineY K l x1 y1 (x3c K a1 a2 l x1 x2)) = W
  generalize x3c K a1 a2 l x1 x2 = X
  intro e
  calc W = K.add (K.add W (K.mul (K.add X (K.neg x1)) (K.mul (K.add X (K.neg x2)) (K.add X (K.neg X)))))
        (K.neg (K.mul (K.add X (K.neg x1)) (K.mul (K.add X (K.neg x2)) (K.add X (K.neg X))))) := by lib_ring
    _ = K.add (K.add (K.mul K.zero X) K.zero)
        (K.neg (K.mul (K.add X (K.neg x1)) (K.mul (K.add X (K.neg x2)) (K.add X (K.neg X))))) := by rw [e]
    _ = K.zero := by lib_ring

/-- alpha x1 + beta = 0 from (x1, y1) on the curve. -/
theorem at_x1 (a1 a2 a3 a4 a6 l x1 y1 x2 : R) (h1 : wF K a1 a2 a3 a4 a6 x1 y1 = K.zero) :
    K.add (K.mul (alpha K a1 a2 a3 a4 l x1 y1 x2) x1) (beta K a1 a2 a3 a6 l x1 y1 x2) = K.zero := by
  have e := chord_poly K a1 a2 a3 a4 a6 l x1 y1 x2 x1
  rw [line_at, h1] at e
  rw [← e]
  lib_ring

/-- a x1 + b = 0 and a x2 + b = 0 with x2 - x1 /= 0 give a = b = 0. -/
theorem ab_zero (dom : ∀ a b : R, K.mul a b = K.zero → a = K.zero ∨ b = K.zero) (a b x1 x2 : R)
    (e1 : K.add (K.mul a x1) b = K.zero) (e2 : K.add (K.mul a x2) b = K.zero) (hd : K.add x2 (K.neg x1) ≠ K.zero) :
    a = K.zero ∧ b = K.zero := by
  have ed : K.mul a (K.add x2 (K.neg x1)) = K.zero := by
    calc K.mul a (K.add x2 (K.neg x1)) = K.add (K.add (K.mul a x2) b) (K.neg (K.add (K.mul a x1) b)) := by lib_ring
      _ = K.add K.zero (K.neg K.zero) := by rw [e2, e1]
      _ = K.zero := by lib_ring
  have ha : a = K.zero := match dom _ _ ed with
    | Or.inl h => h
    | Or.inr h => absurd h hd
  refine ⟨ha, ?_⟩
  calc b = K.add (K.add (K.mul a x1) b) (K.neg (K.mul a x1)) := by lib_ring
    _ = K.add K.zero (K.neg (K.mul K.zero x1)) := by rw [e1, ha]
    _ = K.zero := by lib_ring

/-- **The chord sum lies on the curve.** -/
theorem chord_on (dom : ∀ a b : R, K.mul a b = K.zero → a = K.zero ∨ b = K.zero)
    (a1 a2 a3 a4 a6 l x1 y1 x2 y2 : R) (h1 : wF K a1 a2 a3 a4 a6 x1 y1 = K.zero)
    (h2 : wF K a1 a2 a3 a4 a6 x2 y2 = K.zero) (hd : K.add x2 (K.neg x1) ≠ K.zero)
    (hl : K.mul l (K.add x2 (K.neg x1)) = K.add y2 (K.neg y1)) :
    wF K a1 a2 a3 a4 a6 (x3c K a1 a2 l x1 x2) (y3c K a1 a3 l x1 y1 (x3c K a1 a2 l x1 x2)) = K.zero := by
  have e1 := at_x1 K a1 a2 a3 a4 a6 l x1 y1 x2 h1
  have ey2 : lineY K l x1 y1 x2 = y2 := by
    show K.add (K.mul l (K.add x2 (K.neg x1))) y1 = y2
    rw [hl]
    lib_ring
  have e2 := chord_poly K a1 a2 a3 a4 a6 l x1 y1 x2 x2
  rw [ey2, h2] at e2
  have e2' : K.add (K.mul (alpha K a1 a2 a3 a4 l x1 y1 x2) x2) (beta K a1 a2 a3 a6 l x1 y1 x2) = K.zero := by
    rw [← e2]
    lib_ring
  have ab := ab_zero K dom _ _ x1 x2 e1 e2' hd
  exact line_root K a1 a2 a3 a4 a6 l x1 y1 x2 ab.1 ab.2

/-- **The tangent sum lies on the curve** (x2 = x1, l F_y = -F_x at (x1, y1)). -/
theorem tan_on (a1 a2 a3 a4 a6 l x1 y1 : R) (h1 : wF K a1 a2 a3 a4 a6 x1 y1 = K.zero)
    (ht : K.mul l (K.add (K.add (K.add y1 y1) (K.mul a1 x1)) a3)
      = K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x1)) (K.mul x1 x1)) (K.add (K.mul a2 x1) (K.mul a2 x1)))
          (K.add a4 (K.neg (K.mul a1 y1)))) :
    wF K a1 a2 a3 a4 a6 (x3c K a1 a2 l x1 x1) (y3c K a1 a3 l x1 y1 (x3c K a1 a2 l x1 x1)) = K.zero := by
  have ha : alpha K a1 a2 a3 a4 l x1 y1 x1 = K.zero := by
    calc alpha K a1 a2 a3 a4 l x1 y1 x1
        = K.add (K.mul l (K.add (K.add (K.add y1 y1) (K.mul a1 x1)) a3))
            (K.neg (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x1)) (K.mul x1 x1))
              (K.add (K.mul a2 x1) (K.mul a2 x1))) (K.add a4 (K.neg (K.mul a1 y1))))) := by
          unfold alpha nu x3c
          lib_ring
      _ = K.zero := by
          rw [ht]
          lib_ring
  have e1 := at_x1 K a1 a2 a3 a4 a6 l x1 y1 x1 h1
  rw [ha] at e1
  have hb : beta K a1 a2 a3 a6 l x1 y1 x1 = K.zero := by
    rw [← e1]
    generalize beta K a1 a2 a3 a6 l x1 y1 x1 = b
    lib_ring
  exact line_root K a1 a2 a3 a4 a6 l x1 y1 x1 ha hb

end ChordOn

#print axioms ChordOn.chord_poly
#print axioms ChordOn.flip_y
#print axioms ChordOn.line_at
#print axioms ChordOn.line_root
#print axioms ChordOn.at_x1
#print axioms ChordOn.ab_zero
#print axioms ChordOn.chord_on
#print axioms ChordOn.tan_on
