/-
  lib/QuadFormula.lean — T46 shared library: the quadratic formula over any commutative ring in which 2a is a unit.
  f = c + bx + ax² (coefficient list [c, b, a]), disc2 a b c = b² − 4ac (lib/DiscRes).
    quad_complete   4a · f(x) = (2ax + b)² − disc2
    root_disc       f(x) = 0 ⇒ disc2 = (2ax + b)²   (a root forces the discriminant to be a square)
    lin_val         u · 2a = 1 ⇒ 2a · u(d − b) + b = d
    quad_root       u · 2a = 1, d² = disc2 ⇒ f(u(d − b)) = 0, and f(u(−d − b)) = 0   (quad_root')
    vieta_sum, vieta_prod   a (r₁ + r₂) = −b,  a r₁ r₂ = c  for those two roots
    quad_factor     f(x) = a (x − r₁)(x − r₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DiscRes

namespace LibQuadFormula
open DetChain LibRing LibPoly LibDiscRes

variable {R : Type} (K : CRing R)

/-- **Completing the square.** -/
theorem quad_complete (a b c x : R) :
    K.mul (castN K 4) (K.mul a (ev K [c, b, a] x))
      = K.add (K.mul (K.add (K.mul (K.mul (castN K 2) a) x) b) (K.add (K.mul (K.mul (castN K 2) a) x) b))
          (K.neg (disc2 K a b c)) := by
  show K.mul (castN K 4) (K.mul a (K.add c (K.mul x (K.add b (K.mul x (K.add a (K.mul x K.zero))))))) = _
  unfold disc2; lib_ring

/-- **A root makes the discriminant a square.** -/
theorem root_disc (a b c x : R) (h : ev K [c, b, a] x = K.zero) :
    disc2 K a b c = K.mul (K.add (K.mul (K.mul (castN K 2) a) x) b) (K.add (K.mul (K.mul (castN K 2) a) x) b) := by
  have e := quad_complete K a b c x
  rw [h] at e
  calc disc2 K a b c
      = K.add (K.mul (K.add (K.mul (K.mul (castN K 2) a) x) b) (K.add (K.mul (K.mul (castN K 2) a) x) b))
          (K.neg (K.add (K.mul (K.add (K.mul (K.mul (castN K 2) a) x) b) (K.add (K.mul (K.mul (castN K 2) a) x) b))
            (K.neg (disc2 K a b c)))) := by lib_ring
    _ = K.add (K.mul (K.add (K.mul (K.mul (castN K 2) a) x) b) (K.add (K.mul (K.mul (castN K 2) a) x) b))
          (K.neg (K.mul (castN K 4) (K.mul a K.zero))) := by rw [← e]
    _ = _ := by lib_ring

theorem lin_val (a b u d : R) (hu : K.mul u (K.mul (castN K 2) a) = K.one) :
    K.add (K.mul (K.mul (castN K 2) a) (K.mul u (K.add d (K.neg b)))) b = d := by
  calc K.add (K.mul (K.mul (castN K 2) a) (K.mul u (K.add d (K.neg b)))) b
      = K.add (K.mul (K.mul u (K.mul (castN K 2) a)) (K.add d (K.neg b))) b := by lib_ring
    _ = K.add (K.mul K.one (K.add d (K.neg b))) b := by rw [hu]
    _ = d := by lib_ring

/-- **The quadratic formula.** -/
theorem quad_root (a b c u d : R) (hu : K.mul u (K.mul (castN K 2) a) = K.one) (hd : K.mul d d = disc2 K a b c) :
    ev K [c, b, a] (K.mul u (K.add d (K.neg b))) = K.zero := by
  have e := quad_complete K a b c (K.mul u (K.add d (K.neg b)))
  rw [lin_val K a b u d hu, ← hd] at e
  calc ev K [c, b, a] (K.mul u (K.add d (K.neg b)))
      = K.mul (K.mul K.one K.one) (ev K [c, b, a] (K.mul u (K.add d (K.neg b)))) := by lib_ring
    _ = K.mul (K.mul (K.mul u (K.mul (castN K 2) a)) (K.mul u (K.mul (castN K 2) a)))
          (ev K [c, b, a] (K.mul u (K.add d (K.neg b)))) := by rw [hu]
    _ = K.mul (K.mul (K.mul u u) a) (K.mul (castN K 4) (K.mul a (ev K [c, b, a] (K.mul u (K.add d (K.neg b)))))) := by
        lib_ring
    _ = K.mul (K.mul (K.mul u u) a) (K.add (K.mul d d) (K.neg (K.mul d d))) := by rw [e]
    _ = K.zero := by lib_ring

theorem quad_root' (a b c u d : R) (hu : K.mul u (K.mul (castN K 2) a) = K.one) (hd : K.mul d d = disc2 K a b c) :
    ev K [c, b, a] (K.mul u (K.add (K.neg d) (K.neg b))) = K.zero :=
  quad_root K a b c u (K.neg d) hu ((show K.mul (K.neg d) (K.neg d) = K.mul d d by lib_ring).trans hd)

/-- **Vieta, sum.** -/
theorem vieta_sum (a b u d : R) (hu : K.mul u (K.mul (castN K 2) a) = K.one) :
    K.mul a (K.add (K.mul u (K.add d (K.neg b))) (K.mul u (K.add (K.neg d) (K.neg b)))) = K.neg b := by
  calc K.mul a (K.add (K.mul u (K.add d (K.neg b))) (K.mul u (K.add (K.neg d) (K.neg b))))
      = K.mul (K.mul u (K.mul (castN K 2) a)) (K.neg b) := by lib_ring
    _ = K.neg b := by rw [hu]; lib_ring

/-- **Vieta, product.** -/
theorem vieta_prod (a b c u d : R) (hu : K.mul u (K.mul (castN K 2) a) = K.one) (hd : K.mul d d = disc2 K a b c) :
    K.mul a (K.mul (K.mul u (K.add d (K.neg b))) (K.mul u (K.add (K.neg d) (K.neg b)))) = c := by
  calc K.mul a (K.mul (K.mul u (K.add d (K.neg b))) (K.mul u (K.add (K.neg d) (K.neg b))))
      = K.mul (K.mul (K.mul u u) a) (K.add (K.mul b b) (K.neg (K.mul d d))) := by lib_ring
    _ = K.mul (K.mul (K.mul u u) a) (K.add (K.mul b b) (K.neg (disc2 K a b c))) := by rw [hd]
    _ = K.mul (K.mul (K.mul u (K.mul (castN K 2) a)) (K.mul u (K.mul (castN K 2) a))) c := by unfold disc2; lib_ring
    _ = c := by rw [hu]; lib_ring

/-- **Factorisation f(x) = a (x − r₁)(x − r₂).** -/
theorem quad_factor (a b c u d x : R) (hu : K.mul u (K.mul (castN K 2) a) = K.one) (hd : K.mul d d = disc2 K a b c) :
    ev K [c, b, a] x = K.mul a (K.mul (K.add x (K.neg (K.mul u (K.add d (K.neg b)))))
      (K.add x (K.neg (K.mul u (K.add (K.neg d) (K.neg b)))))) := by
  have s := vieta_sum K a b u d hu
  have p := vieta_prod K a b c u d hu hd
  calc ev K [c, b, a] x
      = K.add (K.add (K.mul a (K.mul x x)) (K.neg (K.mul (K.neg b) x))) c := by
        show K.add c (K.mul x (K.add b (K.mul x (K.add a (K.mul x K.zero))))) = _; lib_ring
    _ = K.add (K.add (K.mul a (K.mul x x)) (K.neg (K.mul (K.mul a (K.add (K.mul u (K.add d (K.neg b)))
          (K.mul u (K.add (K.neg d) (K.neg b))))) x)))
          (K.mul a (K.mul (K.mul u (K.add d (K.neg b))) (K.mul u (K.add (K.neg d) (K.neg b))))) := by rw [s, p]
    _ = _ := by lib_ring

end LibQuadFormula

#print axioms LibQuadFormula.quad_complete
#print axioms LibQuadFormula.root_disc
#print axioms LibQuadFormula.lin_val
#print axioms LibQuadFormula.quad_root
#print axioms LibQuadFormula.quad_root'
#print axioms LibQuadFormula.vieta_sum
#print axioms LibQuadFormula.vieta_prod
#print axioms LibQuadFormula.quad_factor
