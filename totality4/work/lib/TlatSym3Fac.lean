/-
  lib/TlatSym3Fac.lean — T46 shared library: the coefficients of the Sym³ recursion of lib/TlatSym3Seq are exactly
  those of the Sym³ Euler factor of lib/TlatSymL, and the partial sums of that factor (lib/TlatGenFun4 at Sym³).
    vseq3_val     v_3 = a³ − 3 a d
    coeff1        v_3 + a d = a(a² − 2d)
    coeff2        2d³ + v_3 a d = d(a² − d)(a² − 2d)
    coeff3        d³(v_3 + a d) = d³ a (a² − 2d)
    sym3_gsum     C(y) Σ_{k ≤ n} u_k y^k with exact remainder, for u_k = v_{3k} + d^k v_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatGenFun4
import lib.TlatSym3Seq

namespace LibTlatSym3Fac
open DetChain LibRing LibTlatVseq LibTlatGenFun LibTlatGenFun4

section
variable {V : Type} (K : CRing V)

/-- **v_3 = a³ − 3 a d.** -/
theorem vseq3_val (a d : V) :
    vseq K a d 3 = K.add (K.mul a (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a d))) := by
  show K.add (K.mul a (vseq K a d 2)) (K.neg (K.mul d (vseq K a d 1))) = _
  show K.add (K.mul a (K.add (K.mul a (vseq K a d 1)) (K.neg (K.mul d (vseq K a d 0))))) (K.neg (K.mul d a)) = _
  show K.add (K.mul a (K.add (K.mul a a) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d a)) = _
  lib_ring

/-- **First coefficient:** v_3 + a d = a(a² − 2d). -/
theorem coeff1 (a d : V) :
    K.add (vseq K a d 3) (K.mul a d) = K.mul a (K.add (K.mul a a) (K.neg (K.add d d))) := by
  rw [vseq3_val K a d]; lib_ring

/-- **Second coefficient:** 2d³ + v_3 a d = d(a² − d)(a² − 2d). -/
theorem coeff2 (a d : V) :
    K.add (K.add (K.mul d (K.mul d d)) (K.mul d (K.mul d d))) (K.mul (vseq K a d 3) (K.mul a d))
      = K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (K.add (K.mul a a) (K.neg (K.add d d))) := by
  rw [vseq3_val K a d]; lib_ring

/-- **Third coefficient:** d³(v_3 + a d) = d³ a (a² − 2d). -/
theorem coeff3 (a d : V) :
    K.add (K.mul (vseq K a d 3) (K.mul d (K.mul d d))) (K.mul (K.mul a d) (K.mul d (K.mul d d)))
      = K.mul (K.mul (K.mul d (K.mul d d)) a) (K.add (K.mul a a) (K.neg (K.add d d))) := by
  rw [vseq3_val K a d]; lib_ring

/-- The four coefficients of the Sym³ recursion, in the shape of lib/TlatSym3Seq.sym3_rec. -/
def s3P (a d : V) : V := K.add (vseq K a d 3) (K.mul a d)
def s3Q (a d : V) : V :=
  K.add (K.add (K.mul d (K.mul d d)) (K.mul d (K.mul d d))) (K.mul (vseq K a d 3) (K.mul a d))
def s3R (a d : V) : V :=
  K.add (K.mul (vseq K a d 3) (K.mul d (K.mul d d))) (K.mul (K.mul a d) (K.mul d (K.mul d d)))
def s3S (d : V) : V := K.mul (K.mul d (K.mul d d)) (K.mul d (K.mul d d))

/-- **Partial sums of the Sym³ local factor, with exact remainder.** -/
theorem sym3_gsum (a d y : V) (n : Nat) :
    K.mul (eul4 K (s3P K a d) (s3Q K a d) (s3R K a d) (s3S K d) y) (gsum K (LibTlatSym3Seq.u K a d) y n)
      = K.add (K.add (K.add (K.add
            (K.add (K.add (K.add (LibTlatSym3Seq.u K a d 0)
              (K.mul (K.add (LibTlatSym3Seq.u K a d 1)
                (K.neg (K.mul (s3P K a d) (LibTlatSym3Seq.u K a d 0)))) y))
              (K.mul (K.add (K.add (LibTlatSym3Seq.u K a d 2)
                (K.neg (K.mul (s3P K a d) (LibTlatSym3Seq.u K a d 1))))
                (K.mul (s3Q K a d) (LibTlatSym3Seq.u K a d 0))) (K.mul y y)))
              (K.mul (K.add (K.add (K.add (LibTlatSym3Seq.u K a d 3)
                (K.neg (K.mul (s3P K a d) (LibTlatSym3Seq.u K a d 2))))
                (K.mul (s3Q K a d) (LibTlatSym3Seq.u K a d 1)))
                (K.neg (K.mul (s3R K a d) (LibTlatSym3Seq.u K a d 0)))) (K.mul y (K.mul y y))))
            (K.neg (K.mul (LibTlatSym3Seq.u K a d (n + 1)) (LibTlatUpPow.pw K y (n + 1)))))
            (K.mul (K.add (K.mul (s3P K a d) (LibTlatSym3Seq.u K a d (n + 1)))
              (K.neg (LibTlatSym3Seq.u K a d (n + 2)))) (LibTlatUpPow.pw K y (n + 2))))
            (K.mul (K.add (K.add (K.mul (s3P K a d) (LibTlatSym3Seq.u K a d (n + 2)))
              (K.neg (K.mul (s3Q K a d) (LibTlatSym3Seq.u K a d (n + 1)))))
              (K.neg (LibTlatSym3Seq.u K a d (n + 3)))) (LibTlatUpPow.pw K y (n + 3))))
        (K.mul (K.mul (s3S K d) (LibTlatSym3Seq.u K a d n)) (LibTlatUpPow.pw K y (n + 4))) :=
  gsum4_rec K (s3P K a d) (s3Q K a d) (s3R K a d) (s3S K d) y (LibTlatSym3Seq.u K a d)
    (fun k => LibTlatSym3Seq.sym3_rec K a d k) n
end

end LibTlatSym3Fac

#print axioms LibTlatSym3Fac.vseq3_val
#print axioms LibTlatSym3Fac.coeff1
#print axioms LibTlatSym3Fac.coeff2
#print axioms LibTlatSym3Fac.coeff3
#print axioms LibTlatSym3Fac.sym3_gsum
