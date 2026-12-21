/-
  lib/HSGeom.lean — T46 shared library, cycle 382 (G58): geometric-series form of complete homogeneous polynomials.

    hS_geom    (x − y)·h_n(x, y) = x^{n+1} − y^{n+1}
    det_geom   tridiagonal with diagonal x + y and bc = xy:  (x − y)·det T_n = x^{n+1} − y^{n+1}
  (With x = e^{iθ}, y = e^{−iθ}, this is the algebraic version of Chebyshev U_n(cos θ) = sin((n+1)θ)/sin θ.)
  Lean 4 core only, no axioms.
-/
import lib.CircleCount

namespace LibHSGeom
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibTridiag LibTridiagConst

variable {R : Type} (K : CRing R)

theorem hS_geom (x y : R) : ∀ n, K.mul (K.add x (K.neg y)) (hS K x y n) = K.add (pw K x (n + 1)) (K.neg (pw K y (n + 1)))
  | 0 => by show K.mul (K.add x (K.neg y)) K.one = K.add (K.mul K.one x) (K.neg (K.mul K.one y)); lib_ring
  | n + 1 => by
    show K.mul (K.add x (K.neg y)) (K.add (pw K x (n + 1)) (K.mul y (hS K x y n)))
      = K.add (K.mul (pw K x (n + 1)) x) (K.neg (K.mul (pw K y (n + 1)) y))
    have ih := hS_geom x y n
    have e : K.mul (K.add x (K.neg y)) (K.add (pw K x (n + 1)) (K.mul y (hS K x y n)))
        = K.add (K.mul (K.add x (K.neg y)) (pw K x (n + 1))) (K.mul y (K.mul (K.add x (K.neg y)) (hS K x y n))) := by
      lib_ring
    rw [e, ih]
    generalize pw K x (n + 1) = P
    generalize pw K y (n + 1) = Q
    lib_ring

/-- **(x − y) det T_n = x^{n+1} − y^{n+1}.** -/
theorem det_geom (x y b c : R) (hbc : K.mul b c = K.mul x y) (n : Nat) :
    K.mul (K.add x (K.neg y)) (det K n (tri K (fun _ => K.add x y) (fun _ => b) (fun _ => c)))
      = K.add (pw K x (n + 1)) (K.neg (pw K y (n + 1))) := by
  rw [(det_const K x y b c hbc n).1, hS_geom]

end LibHSGeom

#print axioms LibHSGeom.hS_geom
#print axioms LibHSGeom.det_geom
