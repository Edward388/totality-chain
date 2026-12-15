/-
  lib/TlatGenFun4.lean — T46 shared library: the finite generating function of a fourth-order recursion with exact
  remainder, and its use for the Rankin–Selberg sequence of lib/TlatRSSeq (partial sums of the degree-4 local factor).
  With S_n(x) = Σ_{k ≤ n} x_k y^k (gsum of lib/TlatGenFun) and C(y) = 1 − P y + Q y² − R y³ + S y⁴:
    gsum4_rec   x_{k+4} = P x_{k+3} − Q x_{k+2} + R x_{k+1} − S x_k ⇒
                C(y) S_n(x) = x_0 + (x_1 − P x_0) y + (x_2 − P x_1 + Q x_0) y² + (x_3 − P x_2 + Q x_1 − R x_0) y³
                              − x_{n+1} y^{n+1} + (P x_{n+1} − x_{n+2}) y^{n+2}
                              + (P x_{n+2} − Q x_{n+1} − x_{n+3}) y^{n+3} + S x_n y^{n+4}
    rs_gsum     the case of r_k = v_k(a₁,d₁) v_k(a₂,d₂), whose C(y) is the Rankin–Selberg factor of lib/TlatSymL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatGenFun
import lib.TlatRSSeq

namespace LibTlatGenFun4
open DetChain LibRing LibTlatGenFun

section
variable {V : Type} (K : CRing V)

/-- 1 − P y + Q y² − R y³ + S y⁴. -/
def eul4 (P Q R S y : V) : V :=
  K.add (K.add (K.add (K.add K.one (K.neg (K.mul P y))) (K.mul Q (K.mul y y)))
      (K.neg (K.mul R (K.mul y (K.mul y y)))))
    (K.mul S (K.mul (K.mul y y) (K.mul y y)))

/-- **Finite generating function of a fourth-order recursion, with exact remainder.** -/
theorem gsum4_rec (P Q R S y : V) (x : Nat → V)
    (hx : ∀ k, x (k + 4) = K.add (K.add (K.add (K.mul P (x (k + 3))) (K.neg (K.mul Q (x (k + 2)))))
      (K.mul R (x (k + 1)))) (K.neg (K.mul S (x k)))) :
    ∀ n, K.mul (eul4 K P Q R S y) (gsum K x y n)
      = K.add (K.add (K.add (K.add
            (K.add (K.add (K.add (x 0) (K.mul (K.add (x 1) (K.neg (K.mul P (x 0)))) y))
              (K.mul (K.add (K.add (x 2) (K.neg (K.mul P (x 1)))) (K.mul Q (x 0))) (K.mul y y)))
              (K.mul (K.add (K.add (K.add (x 3) (K.neg (K.mul P (x 2)))) (K.mul Q (x 1)))
                (K.neg (K.mul R (x 0)))) (K.mul y (K.mul y y))))
            (K.neg (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
            (K.mul (K.add (K.mul P (x (n + 1))) (K.neg (x (n + 2)))) (LibTlatUpPow.pw K y (n + 2))))
            (K.mul (K.add (K.add (K.mul P (x (n + 2))) (K.neg (K.mul Q (x (n + 1))))) (K.neg (x (n + 3))))
              (LibTlatUpPow.pw K y (n + 3))))
        (K.mul (K.mul S (x n)) (LibTlatUpPow.pw K y (n + 4)))
  | 0 => by
    have g0 : gsum K x y 0 = x 0 := rfl
    have j1 : x (0 + 1) = x 1 := rfl
    have j2 : x (0 + 2) = x 2 := rfl
    have j3 : x (0 + 3) = x 3 := rfl
    have q1 : LibTlatUpPow.pw K y (0 + 1) = K.mul K.one y := rfl
    have q2 : LibTlatUpPow.pw K y (0 + 2) = K.mul (K.mul K.one y) y := rfl
    have q3 : LibTlatUpPow.pw K y (0 + 3) = K.mul (K.mul (K.mul K.one y) y) y := rfl
    have q4 : LibTlatUpPow.pw K y (0 + 4) = K.mul (K.mul (K.mul (K.mul K.one y) y) y) y := rfl
    have ce : eul4 K P Q R S y = K.add (K.add (K.add (K.add K.one (K.neg (K.mul P y))) (K.mul Q (K.mul y y)))
        (K.neg (K.mul R (K.mul y (K.mul y y))))) (K.mul S (K.mul (K.mul y y) (K.mul y y))) := rfl
    rw [g0, j1, j2, j3, q1, q2, q3, q4, ce]
    lib_ring
  | n + 1 => by
    have ih := gsum4_rec P Q R S y x hx n
    have hn := hx n
    have hg : gsum K x y (n + 1) = K.add (gsum K x y n) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1))) := rfl
    have ix1 : x (n + 1 + 1) = x (n + 2) := rfl
    have ix2 : x (n + 1 + 2) = x (n + 3) := rfl
    have ix3 : x (n + 1 + 3) = x (n + 4) := rfl
    have iw1 : LibTlatUpPow.pw K y (n + 1 + 1) = K.mul (LibTlatUpPow.pw K y (n + 1)) y := rfl
    have iw2 : LibTlatUpPow.pw K y (n + 1 + 2) = K.mul (K.mul (LibTlatUpPow.pw K y (n + 1)) y) y := rfl
    have iw3 : LibTlatUpPow.pw K y (n + 1 + 3) = K.mul (K.mul (K.mul (LibTlatUpPow.pw K y (n + 1)) y) y) y := rfl
    have iw4 : LibTlatUpPow.pw K y (n + 1 + 4)
        = K.mul (K.mul (K.mul (K.mul (LibTlatUpPow.pw K y (n + 1)) y) y) y) y := rfl
    have ce : eul4 K P Q R S y = K.add (K.add (K.add (K.add K.one (K.neg (K.mul P y))) (K.mul Q (K.mul y y)))
        (K.neg (K.mul R (K.mul y (K.mul y y))))) (K.mul S (K.mul (K.mul y y) (K.mul y y))) := rfl
    have e : K.mul (eul4 K P Q R S y) (K.add (gsum K x y n) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1))))
        = K.add (K.mul (eul4 K P Q R S y) (gsum K x y n))
          (K.mul (eul4 K P Q R S y) (K.mul (x (n + 1)) (LibTlatUpPow.pw K y (n + 1)))) := by lib_ring
    rw [hg, e, ih, ix1, ix2, ix3, hn, iw1, iw2, iw3, iw4, ce]
    lib_ring

/-- The four coefficients of the Rankin–Selberg factor, in the shape of lib/TlatRSSeq.rs_rec. -/
def rsP (a1 a2 : V) : V := K.mul a1 a2
def rsQ (a1 d1 a2 d2 : V) : V :=
  K.add (K.add (K.mul d1 (K.mul a2 a2)) (K.mul d2 (K.mul a1 a1))) (K.neg (K.add (K.mul d1 d2) (K.mul d1 d2)))
def rsR (a1 d1 a2 d2 : V) : V := K.mul (K.mul a1 a2) (K.mul d1 d2)
def rsS (d1 d2 : V) : V := K.mul (K.mul d1 d1) (K.mul d2 d2)

/-- **The Rankin–Selberg case:** C(y) is the degree-4 factor of the tensor product. -/
theorem rs_gsum (a1 d1 a2 d2 y : V) (n : Nat) :
    K.mul (eul4 K (rsP K a1 a2) (rsQ K a1 d1 a2 d2) (rsR K a1 d1 a2 d2) (rsS K d1 d2) y)
        (gsum K (LibTlatRSSeq.r K a1 d1 a2 d2) y n)
      = K.add (K.add (K.add (K.add
            (K.add (K.add (K.add (LibTlatRSSeq.r K a1 d1 a2 d2 0)
              (K.mul (K.add (LibTlatRSSeq.r K a1 d1 a2 d2 1)
                (K.neg (K.mul (rsP K a1 a2) (LibTlatRSSeq.r K a1 d1 a2 d2 0)))) y))
              (K.mul (K.add (K.add (LibTlatRSSeq.r K a1 d1 a2 d2 2)
                (K.neg (K.mul (rsP K a1 a2) (LibTlatRSSeq.r K a1 d1 a2 d2 1))))
                (K.mul (rsQ K a1 d1 a2 d2) (LibTlatRSSeq.r K a1 d1 a2 d2 0))) (K.mul y y)))
              (K.mul (K.add (K.add (K.add (LibTlatRSSeq.r K a1 d1 a2 d2 3)
                (K.neg (K.mul (rsP K a1 a2) (LibTlatRSSeq.r K a1 d1 a2 d2 2))))
                (K.mul (rsQ K a1 d1 a2 d2) (LibTlatRSSeq.r K a1 d1 a2 d2 1)))
                (K.neg (K.mul (rsR K a1 d1 a2 d2) (LibTlatRSSeq.r K a1 d1 a2 d2 0)))) (K.mul y (K.mul y y))))
            (K.neg (K.mul (LibTlatRSSeq.r K a1 d1 a2 d2 (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
            (K.mul (K.add (K.mul (rsP K a1 a2) (LibTlatRSSeq.r K a1 d1 a2 d2 (n + 1)))
              (K.neg (LibTlatRSSeq.r K a1 d1 a2 d2 (n + 2)))) (LibTlatUpPow.pw K y (n + 2))))
            (K.mul (K.add (K.add (K.mul (rsP K a1 a2) (LibTlatRSSeq.r K a1 d1 a2 d2 (n + 2)))
              (K.neg (K.mul (rsQ K a1 d1 a2 d2) (LibTlatRSSeq.r K a1 d1 a2 d2 (n + 1)))))
              (K.neg (LibTlatRSSeq.r K a1 d1 a2 d2 (n + 3)))) (LibTlatUpPow.pw K y (n + 3))))
        (K.mul (K.mul (rsS K d1 d2) (LibTlatRSSeq.r K a1 d1 a2 d2 n)) (LibTlatUpPow.pw K y (n + 4))) :=
  gsum4_rec K (rsP K a1 a2) (rsQ K a1 d1 a2 d2) (rsR K a1 d1 a2 d2) (rsS K d1 d2) y
    (LibTlatRSSeq.r K a1 d1 a2 d2) (fun k => LibTlatRSSeq.rs_rec K a1 d1 a2 d2 k) n
end

end LibTlatGenFun4

#print axioms LibTlatGenFun4.gsum4_rec
#print axioms LibTlatGenFun4.rs_gsum
