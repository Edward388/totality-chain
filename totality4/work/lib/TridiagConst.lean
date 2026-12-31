/-
  lib/TridiagConst.lean — T46 shared library, cycle 376 (G51): determinant of constant tridiagonal matrices.

  Diagonal x + y, upper b, lower c, bc = xy:
    hS n          h_n(x, y) = Σ_{k ≤ n} x^k y^{n−k}   (hS 0 = 1, hS (n+1) = x^{n+1} + y·hS n)
    det_const     det T_n = h_n(x, y)
    det_two       x = y = 1 (diagonal 2, bc = 1) ⇒ det T_n = n + 1
  (Two-step induction via Tridiag.det_tri; determinant form of the discrete Laplacian / Chebyshev U_n.)
  Lean 4 core only, no axioms.
-/
import lib.Tridiag

namespace LibTridiagConst
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibTridiag

variable {R : Type} (K : CRing R)

/-- Complete homogeneous polynomial h_n(x, y). -/
def hS (x y : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.add (pw K x (n + 1)) (K.mul y (hS x y n))

theorem hS_rec (x y : R) (n : Nat) :
    hS K x y (n + 2) = K.add (K.mul (K.add x y) (hS K x y (n + 1))) (K.neg (K.mul (K.mul x y) (hS K x y n))) := by
  show K.add (pw K x (n + 2)) (K.mul y (K.add (pw K x (n + 1)) (K.mul y (hS K x y n))))
    = K.add (K.mul (K.add x y) (K.add (pw K x (n + 1)) (K.mul y (hS K x y n)))) (K.neg (K.mul (K.mul x y) (hS K x y n)))
  show K.add (K.mul (pw K x (n + 1)) x) _ = _
  generalize pw K x (n + 1) = P
  generalize hS K x y n = H
  lib_ring

/-- **bc = xy ⇒ det T_n = h_n(x, y).** -/
theorem det_const (x y b c : R) (hbc : K.mul b c = K.mul x y) :
    ∀ n, det K n (tri K (fun _ => K.add x y) (fun _ => b) (fun _ => c)) = hS K x y n
      ∧ det K (n + 1) (tri K (fun _ => K.add x y) (fun _ => b) (fun _ => c)) = hS K x y (n + 1)
  | 0 => by
    refine ⟨rfl, ?_⟩
    show K.add (K.mul (K.mul K.one (K.add x y)) K.one) K.zero = K.add (K.mul K.one x) (K.mul y K.one)
    lib_ring
  | n + 1 => by
    have ⟨ih1, ih2⟩ := det_const x y b c hbc n
    refine ⟨ih2, ?_⟩
    rw [det_tri K n]
    show K.add (K.mul (K.add x y) (det K (n + 1) (tri K (fun _ => K.add x y) (fun _ => b) (fun _ => c))))
      (K.neg (K.mul (K.mul b c) (det K n (tri K (fun _ => K.add x y) (fun _ => b) (fun _ => c))))) = _
    rw [ih1, ih2, hbc, hS_rec]

theorem hS_one : ∀ n, hS K K.one K.one n = castN K (n + 1)
  | 0 => by show K.one = K.add K.one K.zero; lib_ring
  | n + 1 => by
    show K.add (pw K K.one (n + 1)) (K.mul K.one (hS K K.one K.one n)) = K.add K.one (castN K (n + 1))
    rw [hS_one n, LibFinFourier.pw_one]; lib_ring

/-- **Diagonal 2, bc = 1 ⇒ det T_n = n + 1.** -/
theorem det_two (b c : R) (hbc : K.mul b c = K.one) (n : Nat) :
    det K n (tri K (fun _ => K.add K.one K.one) (fun _ => b) (fun _ => c)) = castN K (n + 1) := by
  rw [(det_const K K.one K.one b c (by rw [hbc]; lib_ring) n).1, hS_one]

end LibTridiagConst

#print axioms LibTridiagConst.hS_rec
#print axioms LibTridiagConst.det_const
#print axioms LibTridiagConst.det_two

#print axioms LibTridiagConst.hS_one
