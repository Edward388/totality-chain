/-
  lib/SymNewton.lean — T46 shared library, cycle 506 (G168, G169): Newton identities for symmetric-square and symmetric-cube local factors.

  Any commutative ring, t, d (tr, det of A 2×2), s_k = Psum2.s t d k:
    sym2_newton1…3   Sym²: c = (−u, du, −d³), p_k = s_k² − d^k (= tr(Sym²A)^k), u = t² − d
    sym3_newton1…4   Sym³: c = (−e₁, e₂, −d³e₁, d⁶), p_k = s_k³ − 2s_k d^k (= tr(Sym³A)^k)
                     p_k + Σ_{i<k} c_{k−i} p_i + k c_k = 0
  (coefficients of Sym2Euler·Sym3Euler and traces of Sym2.tr_s2_pow·Sym3Mul.tr_s3_pow; polynomial identities, so lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.GL2Inv

namespace LibSymNewton
open DetChain LibRing

variable {R : Type} (K : CRing R) (t d : R)

theorem sym2_newton1 : (K.add (K.add (K.mul t t) (K.neg (K.mul K.one d))) (K.mul K.one (K.neg (K.add (K.mul t t) (K.neg d))))) = K.zero := by
  lib_ring

theorem sym2_newton2 : (K.add (K.add (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul (K.mul K.one d) d))) (K.add (K.mul (K.add K.one K.one) (K.mul d (K.add (K.mul t t) (K.neg d)))) (K.mul (K.neg (K.add (K.mul t t) (K.neg d))) (K.add (K.mul t t) (K.neg (K.mul K.one d)))))) = K.zero := by
  lib_ring

theorem sym2_newton3 : (K.add (K.add (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))) (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul (K.mul (K.mul K.one d) d) d))) (K.add (K.add (K.mul (K.add K.one (K.add K.one K.one)) (K.neg (K.mul (K.mul d d) d))) (K.mul (K.mul d (K.add (K.mul t t) (K.neg d))) (K.add (K.mul t t) (K.neg (K.mul K.one d))))) (K.mul (K.neg (K.add (K.mul t t) (K.neg d))) (K.add (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul (K.mul K.one d) d)))))) = K.zero := by
  lib_ring

theorem sym3_newton1 : (K.add (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t (K.mul K.one d))))) (K.mul K.one (K.neg (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d))))))) = K.zero := by
  lib_ring

theorem sym3_newton2 : (K.add (K.add (K.mul (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.mul (K.mul K.one d) d))))) (K.add (K.mul (K.add K.one K.one) (K.add (K.add (K.mul d (K.mul (K.mul t t) (K.mul t t))) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul t t) (K.mul d d))))) (K.mul (K.add K.one K.one) (K.mul (K.mul d d) d)))) (K.mul (K.neg (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d))))) (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t (K.mul K.one d)))))))) = K.zero := by
  lib_ring

theorem sym3_newton3 : (K.add (K.add (K.mul (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))) (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))) (K.mul (K.mul (K.mul K.one d) d) d))))) (K.add (K.add (K.mul (K.add K.one (K.add K.one K.one)) (K.neg (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d))))))) (K.mul (K.add (K.add (K.mul d (K.mul (K.mul t t) (K.mul t t))) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul t t) (K.mul d d))))) (K.mul (K.add K.one K.one) (K.mul (K.mul d d) d))) (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t (K.mul K.one d))))))) (K.mul (K.neg (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d))))) (K.add (K.mul (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.mul (K.mul K.one d) d)))))))) = K.zero := by
  lib_ring

theorem sym3_newton4 : (K.add (K.add (K.mul (K.mul (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))))) (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))))))) (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul d (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))))) (K.mul (K.mul (K.mul (K.mul K.one d) d) d) d))))) (K.add (K.add (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul (K.mul d d) d) (K.mul (K.mul d d) d))) (K.mul (K.neg (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d)))))) (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t (K.mul K.one d))))))) (K.mul (K.add (K.add (K.mul d (K.mul (K.mul t t) (K.mul t t))) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul t t) (K.mul d d))))) (K.mul (K.add K.one K.one) (K.mul (K.mul d d) d))) (K.add (K.mul (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))) (K.mul (K.mul K.one d) d))))))) (K.mul (K.neg (K.add (K.mul (K.mul t t) t) (K.neg (K.mul (K.add K.one K.one) (K.mul t d))))) (K.add (K.mul (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))) (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))) (K.mul (K.mul (K.mul K.one d) d) d)))))))) = K.zero := by
  lib_ring

end LibSymNewton

#print axioms LibSymNewton.sym2_newton1
#print axioms LibSymNewton.sym2_newton2
#print axioms LibSymNewton.sym2_newton3
#print axioms LibSymNewton.sym3_newton1
#print axioms LibSymNewton.sym3_newton2
#print axioms LibSymNewton.sym3_newton3
#print axioms LibSymNewton.sym3_newton4
