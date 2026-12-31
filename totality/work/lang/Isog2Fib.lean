/-
  lang/Isog2Fib — LGL Shimura step E10 (the 2-isogeny has degree 2). With X = y^2/x^2 (lang/Isog2Map) on
  E: y^2 = x (x^2 + a x + b) and x xi = 1:
      X x = x^2 + a x + b,  i.e. x is a root of t^2 + (a − X) t + b                              (fib_eq)
      x · (b/x) = b,   x + b/x = X − a                                                             (fib_prod, fib_sum)
  so the fibre of φ over X consists of the two roots x and x(P + T) = b/x (lang/Isog2Ker): φ has degree 2 on
  x-coordinates, with the two preimages exchanged by translation by the kernel point T.
    fib_eq, fib_prod, fib_sum
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace Isog2Fib

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **X x = x^2 + a x + b.** -/
theorem fib_eq (a b x y xi : R) (hy : K.mul y y = K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (hx : K.mul x xi = K.one) :
    K.mul (K.mul (K.mul y y) (K.mul xi xi)) x = (K.add (K.add (K.mul x x) (K.mul a x)) b) := by
  have e1 : K.mul (K.mul (K.mul y y) (K.mul xi xi)) x = K.mul (K.mul y y) (K.mul xi (K.mul x xi)) := by lib_ring
  rw [e1, hy]
  have e2 : K.mul (K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (K.mul xi (K.mul x xi)) = K.mul (K.add (K.add (K.mul x x) (K.mul a x)) b) (K.mul (K.mul x xi) (K.mul x xi)) := by lib_ring
  rw [e2, hx]
  lib_ring

/-- **x · (b/x) = b.** -/
theorem fib_prod (b x xi : R) (hx : K.mul x xi = K.one) : K.mul x (K.mul b xi) = b := by
  have e : K.mul x (K.mul b xi) = K.mul b (K.mul x xi) := by lib_ring
  rw [e, hx]
  lib_ring

/-- **x + b/x = X − a.** -/
theorem fib_sum (a b x y xi : R) (hy : K.mul y y = K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (hx : K.mul x xi = K.one) :
    K.add x (K.mul b xi) = K.add (K.mul (K.mul y y) (K.mul xi xi)) (K.neg a) := by
  rw [hy]
  have e2 : K.add (K.mul (K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (K.mul xi xi)) (K.neg a)
      = K.add (K.add (K.mul x (K.mul (K.mul x xi) (K.mul x xi))) (K.mul a (K.mul (K.mul x xi) (K.mul x xi)))) (K.add (K.mul (K.mul b xi) (K.mul x xi)) (K.neg a)) := by
    lib_ring
  rw [e2, hx]
  lib_ring

end

end Isog2Fib

#print axioms Isog2Fib.fib_eq
#print axioms Isog2Fib.fib_prod
#print axioms Isog2Fib.fib_sum
