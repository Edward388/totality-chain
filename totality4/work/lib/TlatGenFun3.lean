/-
  lib/TlatGenFun3.lean — T46 shared library: the finite generating function of a third-order recursion with exact
  remainder, and its use for the Sym² trace sequence of lib/TlatSym2Seq (partial sums of the local L-factor).
  With S_n(x) = Σ_{k ≤ n} x_k y^k (gsum of lib/TlatGenFun) and C(y) = 1 − P y + Q y² − R y³:
    gsum3_rec   x_{k+3} = P x_{k+2} − Q x_{k+1} + R x_k ⇒
                C(y) S_n(x) = x_0 + (x_1 − P x_0) y + (x_2 − P x_1 + Q x_0) y²
                              − x_{n+1} y^{n+1} + (P x_{n+1} − x_{n+2}) y^{n+2} − R x_n y^{n+3}
    sym2_gsum   the case of w_k = v_{2k} + d^k with (P, Q, R) = (a² − d, d(a² − d), d³), whose C(y) is the Sym²
                Euler factor of lib/TlatSymL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatGenFun
import lib.TlatSym2Seq

namespace LibTlatGenFun3
open DetChain LibRing LibTlatGenFun

section
variable {V : Type} (K : CRing V)

/-- 1 − P y + Q y² − R y³. -/
def eul3 (P Q R y : V) : V :=
  K.add (K.add (K.add K.one (K.neg (K.mul P y))) (K.mul Q (K.mul y y)))
    (K.neg (K.mul R (K.mul y (K.mul y y))))

/-- **Finite generating function of a third-order recursion, with exact remainder.** -/
theorem gsum3_rec (P Q R y : V) (x : Nat → V)
    (hx : ∀ k, x (k + 3) = K.add (K.add (K.mul P (x (k + 2))) (K.neg (K.mul Q (x (k + 1))))) (K.mul R (x k))) :
    ∀ n, K.mul (eul3 K P Q R y) (gsum K x y n)
      = K.add (K.add (K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul P (x 0)))) y))
            (K.mul (K.add (K.add (x 2) (K.neg (K.mul P (x 1)))) (K.mul Q (x 0))) (K.mul y y)))
          (K.neg (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
          (K.mul (K.add (K.mul P (x (n + 1))) (K.neg (x (n + 2)))) (LibTlatUpPow.pw K y (n + 2))))
        (K.neg (K.mul (K.mul R (x n)) (LibTlatUpPow.pw K y (n + 3))))
  | 0 => by
    show K.mul (eul3 K P Q R y) (x 0) = _
    show K.mul (K.add (K.add (K.add K.one (K.neg (K.mul P y))) (K.mul Q (K.mul y y)))
        (K.neg (K.mul R (K.mul y (K.mul y y))))) (x 0)
      = K.add (K.add (K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul P (x 0)))) y))
            (K.mul (K.add (K.add (x 2) (K.neg (K.mul P (x 1)))) (K.mul Q (x 0))) (K.mul y y)))
          (K.neg (K.mul (x 1) (K.mul K.one y))))
          (K.mul (K.add (K.mul P (x 1)) (K.neg (x 2))) (K.mul (K.mul K.one y) y)))
        (K.neg (K.mul (K.mul R (x 0)) (K.mul (K.mul (K.mul K.one y) y) y)))
    lib_ring
  | n + 1 => by
    have ih := gsum3_rec P Q R y x hx n
    have hn := hx n
    show K.mul (eul3 K P Q R y) (K.add (gsum K x y n) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))) = _
    have e : K.mul (eul3 K P Q R y) (K.add (gsum K x y n) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1))))
        = K.add (K.mul (eul3 K P Q R y) (gsum K x y n))
          (K.mul (eul3 K P Q R y) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))) := by lib_ring
    rw [e, ih, hn]
    show K.add (K.add (K.add (K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul P (x 0)))) y))
              (K.mul (K.add (K.add (x 2) (K.neg (K.mul P (x 1)))) (K.mul Q (x 0))) (K.mul y y)))
            (K.neg (K.mul (x (n + 1)) (K.mul (LibTlatUpPow.pw K y n) y))))
            (K.mul (K.add (K.mul P (x (n + 1))) (K.neg (x (n + 2)))) (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y)))
          (K.neg (K.mul (K.mul R (x n)) (K.mul (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y) y))))
        (K.mul (K.add (K.add (K.add K.one (K.neg (K.mul P y))) (K.mul Q (K.mul y y)))
            (K.neg (K.mul R (K.mul y (K.mul y y)))))
          (K.mul (x (n + 1)) (K.mul (LibTlatUpPow.pw K y n) y)))
      = K.add (K.add (K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul P (x 0)))) y))
            (K.mul (K.add (K.add (x 2) (K.neg (K.mul P (x 1)))) (K.mul Q (x 0))) (K.mul y y)))
          (K.neg (K.mul (x (n + 2)) (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y))))
          (K.mul (K.add (K.mul P (x (n + 2)))
            (K.neg (K.add (K.add (K.mul P (x (n + 2))) (K.neg (K.mul Q (x (n + 1))))) (K.mul R (x n)))))
            (K.mul (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y) y)))
        (K.neg (K.mul (K.mul R (x (n + 1))) (K.mul (K.mul (K.mul (K.mul (LibTlatUpPow.pw K y n) y) y) y) y)))
    lib_ring

/-- **The Sym² case:** C(y) is the Sym² Euler factor. -/
theorem sym2_gsum (a d y : V) (n : Nat) :
    K.mul (eul3 K (K.add (K.mul a a) (K.neg d)) (K.mul d (K.add (K.mul a a) (K.neg d))) (K.mul d (K.mul d d)) y)
        (gsum K (LibTlatSym2Seq.w K a d) y n)
      = K.add (K.add (K.add (K.add (K.add (LibTlatSym2Seq.w K a d 0)
            (K.mul (K.add (LibTlatSym2Seq.w K a d 1)
              (K.neg (K.mul (K.add (K.mul a a) (K.neg d)) (LibTlatSym2Seq.w K a d 0)))) y))
            (K.mul (K.add (K.add (LibTlatSym2Seq.w K a d 2)
              (K.neg (K.mul (K.add (K.mul a a) (K.neg d)) (LibTlatSym2Seq.w K a d 1))))
              (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (LibTlatSym2Seq.w K a d 0))) (K.mul y y)))
          (K.neg (K.mul (LibTlatSym2Seq.w K a d (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
          (K.mul (K.add (K.mul (K.add (K.mul a a) (K.neg d)) (LibTlatSym2Seq.w K a d (n + 1)))
            (K.neg (LibTlatSym2Seq.w K a d (n + 2)))) (LibTlatUpPow.pw K y (n + 2))))
        (K.neg (K.mul (K.mul (K.mul d (K.mul d d)) (LibTlatSym2Seq.w K a d n)) (LibTlatUpPow.pw K y (n + 3)))) := by
  refine gsum3_rec K (K.add (K.mul a a) (K.neg d)) (K.mul d (K.add (K.mul a a) (K.neg d))) (K.mul d (K.mul d d)) y
    (LibTlatSym2Seq.w K a d) (fun k => ?_) n
  exact LibTlatSym2Seq.sym2_rec K a d k
end

end LibTlatGenFun3

#print axioms LibTlatGenFun3.gsum3_rec
#print axioms LibTlatGenFun3.sym2_gsum
