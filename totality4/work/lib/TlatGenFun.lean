/-
  lib/TlatGenFun.lean — T46 shared library: finite generating functions of t and its trace sequence v
  (t_0 = 0, t_1 = 1, v_0 = 2, v_1 = a, x_{k+2} = a x_{k+1} − d x_k; lib/TlatUpClosed, lib/TlatVseq), with exact remainder.
  Write S_n(x) = Σ_{k ≤ n} x_k y^k (gsum).
    gsum_rec    (1 − a y + d y²) S_n(x) = x_0 + (x_1 − a x_0) y − x_{n+1} y^{n+1} + d x_n y^{n+2}
    gsum_t      (1 − a y + d y²) Σ_{k ≤ n} t_{k+1} y^k = 1 − t_{n+2} y^{n+1} + d t_{n+1} y^{n+2}
    gsum_v      (1 − a y + d y²) Σ_{k ≤ n} v_k y^k = 2 − a y − v_{n+1} y^{n+1} + d v_n y^{n+2}
    sum_t       (1 − a + d) Σ_{k ≤ n} t_{k+1} = 1 − t_{n+2} + d t_{n+1}
    gsum_root   if 1 − a y + d y² = 0 then t_{n+2} y^{n+1} = 1 + d t_{n+1} y^{n+2}
  gsum_t is the t-form of the identity of lib/EulerFactor2 (there for the pair sequence uw); gsum_rec covers every solution.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatVseq2

namespace LibTlatGenFun
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- Σ_{k ≤ n} x_k y^k. -/
def gsum (x : Nat → V) (y : V) : Nat → V
  | 0 => x 0
  | n + 1 => K.add (gsum x y n) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))

/-- 1 − a y + d y². -/
def eul (a d y : V) : V := K.add (K.add K.one (K.neg (K.mul a y))) (K.mul d (K.mul y y))

/-- **Finite generating function of a second-order recursion, with remainder.** -/
theorem gsum_rec (a d y : V) (x : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul a (x (k + 1))) (K.neg (K.mul d (x k)))) : ∀ n,
    K.mul (eul K a d y) (gsum K x y n)
      = K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul a (x 0)))) y))
          (K.neg (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
        (K.mul d (K.mul (x n) (LibTlatUpPow.pw K y (n + 2))))
  | 0 => by
    show K.mul (K.add (K.add K.one (K.neg (K.mul a y))) (K.mul d (K.mul y y))) (x 0)
      = K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul a (x 0)))) y)) (K.neg (K.mul (x 1) (K.mul K.one y))))
        (K.mul d (K.mul (x 0) (K.mul (K.mul K.one y) y)))
    lib_ring
  | n + 1 => by
    have ih := gsum_rec a d y x hx n
    show K.mul (eul K a d y) (K.add (gsum K x y n) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))) = _
    have e : K.mul (eul K a d y) (K.add (gsum K x y n) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1))))
        = K.add (K.mul (eul K a d y) (gsum K x y n)) (K.mul (eul K a d y) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))) := by
      lib_ring
    rw [e, ih, hx n]
    show K.add (K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul a (x 0)))) y))
          (K.neg (K.mul (x (n + 1)) (K.mul (LibTlatUpPow.pw K y n) y))))
        (K.mul d (K.mul (x n) (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y))))
        (K.mul (K.add (K.add K.one (K.neg (K.mul a y))) (K.mul d (K.mul y y))) (K.mul (x (n + 1)) (K.mul (LibTlatUpPow.pw K y n) y)))
      = K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul a (x 0)))) y))
          (K.neg (K.mul (K.add (K.mul a (x (n + 1))) (K.neg (K.mul d (x n)))) (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y))))
        (K.mul d (K.mul (x (n + 1)) (K.mul (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y) y)))
    lib_ring

/-- **Finite Euler factor:** the series of t_{k+1} against 1 − a y + d y². -/
theorem gsum_t (a d y : V) (n : Nat) :
    K.mul (eul K a d y) (gsum K (fun k => tseq K a d (k + 1)) y n)
      = K.add (K.add K.one (K.neg (K.mul (tseq K a d (n + 2)) (LibTlatUpPow.pw K y (n + 1)))))
        (K.mul d (K.mul (tseq K a d (n + 1)) (LibTlatUpPow.pw K y (n + 2)))) := by
  refine (gsum_rec K a d y (fun k => tseq K a d (k + 1)) (fun _ => rfl) n).trans ?_
  show K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.mul a K.one) (K.neg (K.mul d K.zero))) (K.neg (K.mul a K.one))) y))
      (K.neg (K.mul (tseq K a d (n + 2)) (LibTlatUpPow.pw K y (n + 1)))))
    (K.mul d (K.mul (tseq K a d (n + 1)) (LibTlatUpPow.pw K y (n + 2)))) = _
  lib_ring

/-- **Finite generating function of the trace sequence.** -/
theorem gsum_v (a d y : V) (n : Nat) :
    K.mul (eul K a d y) (gsum K (vseq K a d) y n)
      = K.add (K.add (K.add (K.add K.one K.one) (K.neg (K.mul a y)))
          (K.neg (K.mul (vseq K a d (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
        (K.mul d (K.mul (vseq K a d n) (LibTlatUpPow.pw K y (n + 2)))) := by
  refine (gsum_rec K a d y (vseq K a d) (fun _ => rfl) n).trans ?_
  show K.add (K.add (K.add (K.add K.one K.one) (K.mul (K.add a (K.neg (K.mul a (K.add K.one K.one)))) y))
      (K.neg (K.mul (vseq K a d (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
    (K.mul d (K.mul (vseq K a d n) (LibTlatUpPow.pw K y (n + 2)))) = _
  lib_ring

theorem pw_one : ∀ n, LibTlatUpPow.pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (LibTlatUpPow.pw K K.one n) K.one = K.one
    rw [pw_one n]; lib_ring

/-- **Partial sums of t** (y = 1). -/
theorem sum_t (a d : V) (n : Nat) :
    K.mul (K.add (K.add K.one (K.neg a)) d) (gsum K (fun k => tseq K a d (k + 1)) K.one n)
      = K.add (K.add K.one (K.neg (tseq K a d (n + 2)))) (K.mul d (tseq K a d (n + 1))) := by
  have h := gsum_t K a d K.one n
  rw [pw_one K (n + 1), pw_one K (n + 2)] at h
  have e : eul K a d K.one = K.add (K.add K.one (K.neg a)) d := by
    show K.add (K.add K.one (K.neg (K.mul a K.one))) (K.mul d (K.mul K.one K.one)) = _
    lib_ring
  rw [e] at h
  refine h.trans ?_
  lib_ring

/-- **At a root of the Euler factor.** -/
theorem gsum_root (a d y : V) (h : eul K a d y = K.zero) (n : Nat) :
    K.mul (tseq K a d (n + 2)) (LibTlatUpPow.pw K y (n + 1))
      = K.add K.one (K.mul d (K.mul (tseq K a d (n + 1)) (LibTlatUpPow.pw K y (n + 2)))) := by
  have g := gsum_t K a d y n
  rw [h] at g
  have e : K.mul (tseq K a d (n + 2)) (LibTlatUpPow.pw K y (n + 1))
      = K.add (K.mul (tseq K a d (n + 2)) (LibTlatUpPow.pw K y (n + 1)))
          (K.mul K.zero (gsum K (fun k => tseq K a d (k + 1)) y n)) := by lib_ring
  rw [e, g]; lib_ring
end

end LibTlatGenFun

#print axioms LibTlatGenFun.gsum_rec
#print axioms LibTlatGenFun.gsum_t
#print axioms LibTlatGenFun.gsum_v
#print axioms LibTlatGenFun.pw_one
#print axioms LibTlatGenFun.sum_t
#print axioms LibTlatGenFun.gsum_root
