/-
  lib/CharTriSym.lean — T46 shared library, cycle 756 (G663, G664): Sym²·Sym³ coefficients and powers of a (triangularizable) upper-triangular 2×2.

    c_upper_lt      upper triangular within the size ⇒ c_k(M) = e_k(diagonal)
    s2_diag_tri, s3_diag_tri   T₁₀ = 0 ⇒ diagonal of Sym^m T = g_m(T₀₀, T₁₁)
    c_s2_tri, c_s3_tri         T₁₀ = 0 ⇒ c_k(Sym^m T) = e_k(g_m(T₀₀, T₁₁))
    c_s2_trz, c_s3_trz         PQ = I, (PAQ)₁₀ = 0 ⇒ c_k(Sym^m A) = e_k(g_m(diagonal of PAQ))
    c_pow_trz                  PQ = I, PAQ upper triangular (within n) ⇒ c_k(A^e) = e_k((PAQ)_ii^e)   (any n, k, e)
  Lean 4 core only, no axioms.
-/
import lib.CharSymKron

namespace LibCharTriSym
open DetChain LibRing LibSum LibDet LibMat LibSym2 LibSym3 LibCharTriPow

variable {R : Type} (K : CRing R)

/-- **Upper triangular within the size ⇒ c_k = e_k(diagonal).** -/
theorem c_upper_lt (k n : Nat) (M : Nat → Nat → R) (h : ∀ i j, j < i → i < n → M i j = K.zero) :
    LibCharPolyC.c K k n M = LibTriCoefAll.esym K n k (fun s => M s s) := by
  let M' : Nat → Nat → R := fun s t => cond (Nat.blt t s) K.zero (M s t)
  have hM : ∀ s t, s < n → t < n → M s t = M' s t := by
    intro s t hs _
    cases Nat.decLt t s with
    | isTrue h' => rw [h s t h' hs]; show K.zero = cond (Nat.blt t s) _ _; rw [blt_true t s h']; rfl
    | isFalse h' => show _ = cond (Nat.blt t s) _ _; rw [blt_false t s h']; rfl
  rw [LibCharDiagz.c_ext_all K k n M M' hM,
    LibTriCoefAll.c_upper K k n M' (fun s t h' => by show cond (Nat.blt t s) _ _ = _; rw [blt_true t s h']; rfl)]
  apply esym_ext_lt; intro s _
  show cond (Nat.blt s s) _ _ = _
  rw [blt_false s s (Nat.lt_irrefl s)]; rfl

theorem s2_diag_tri (T : Nat → Nat → R) (h10 : T 1 0 = K.zero) (s : Nat) (hs : s < 3) :
    s2 K T s s = LibCharSymDiag.g2 K (fun i => T i i) s := by
  rcases three s hs with rfl | rfl | rfl
  · show (K.mul (T 0 0) (T 0 0)) = (K.mul (T 0 0) (T 0 0))
    generalize T 0 0 = a; generalize T 0 1 = b; generalize T 1 1 = c; lib_ring
  · show (K.add (K.mul (T 0 0) (T 1 1)) (K.mul (T 0 1) (T 1 0))) = (K.mul (T 0 0) (T 1 1))
    rw [show (K.add (K.mul (T 0 0) (T 1 1)) (K.mul (T 0 1) (T 1 0))) = (K.add (K.mul (T 0 0) (T 1 1)) (K.mul (T 0 1) K.zero)) by rw [h10]]
    generalize T 0 0 = a; generalize T 0 1 = b; generalize T 1 1 = c; lib_ring
  · show (K.mul (T 1 1) (T 1 1)) = (K.mul (T 1 1) (T 1 1))
    generalize T 0 0 = a; generalize T 0 1 = b; generalize T 1 1 = c; lib_ring

theorem s3_diag_tri (T : Nat → Nat → R) (h10 : T 1 0 = K.zero) (s : Nat) (hs : s < 4) :
    s3 K T s s = LibCharSymDiag.g3 K (fun i => T i i) s := by
  rcases LibSym3Mul.four s hs with rfl | rfl | rfl | rfl
  · show (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul (T 0 0) (T 0 0)) (T 0 0))) (K.mul K.one K.one))) = (K.mul (K.mul (T 0 0) (T 0 0)) (T 0 0))
    generalize T 0 0 = a; generalize T 0 1 = b; generalize T 1 1 = c; lib_ring
  · show (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (T 0 0) (T 0 0))) (K.mul (T 1 1) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (T 1 0) (T 0 0)) (K.mul K.one (T 0 1))))) = (K.mul (K.mul (T 0 0) (T 0 0)) (T 1 1))
    rw [show (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (T 0 0) (T 0 0))) (K.mul (T 1 1) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (T 1 0) (T 0 0)) (K.mul K.one (T 0 1))))) = (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (T 0 0) (T 0 0))) (K.mul (T 1 1) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul K.zero (T 0 0)) (K.mul K.one (T 0 1))))) by rw [h10]]
    generalize T 0 0 = a; generalize T 0 1 = b; generalize T 1 1 = c; lib_ring
  · show (K.add (K.mul K.one (K.mul (K.mul K.one (T 0 0)) (K.mul (K.mul (T 1 1) (T 1 1)) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (T 1 0) K.one) (K.mul (T 1 1) (T 0 1))))) = (K.mul (K.mul (T 0 0) (T 1 1)) (T 1 1))
    rw [show (K.add (K.mul K.one (K.mul (K.mul K.one (T 0 0)) (K.mul (K.mul (T 1 1) (T 1 1)) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (T 1 0) K.one) (K.mul (T 1 1) (T 0 1))))) = (K.add (K.mul K.one (K.mul (K.mul K.one (T 0 0)) (K.mul (K.mul (T 1 1) (T 1 1)) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul K.zero K.one) (K.mul (T 1 1) (T 0 1))))) by rw [h10]]
    generalize T 0 0 = a; generalize T 0 1 = b; generalize T 1 1 = c; lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul (T 1 1) (T 1 1)) (T 1 1)) K.one))) = (K.mul (K.mul (T 1 1) (T 1 1)) (T 1 1))
    generalize T 0 0 = a; generalize T 0 1 = b; generalize T 1 1 = c; lib_ring

theorem c_s2_tri (k : Nat) (T : Nat → Nat → R) (h10 : T 1 0 = K.zero) :
    LibCharPolyC.c K k 3 (s2 K T) = LibTriCoefAll.esym K 3 k (LibCharSymDiag.g2 K (fun i => T i i)) := by
  rw [c_upper_lt K k 3 _ (LibSym2Tri.s2_tri K T h10)]
  exact esym_ext_lt K 3 k _ _ (s2_diag_tri K T h10)

theorem c_s3_tri (k : Nat) (T : Nat → Nat → R) (h10 : T 1 0 = K.zero) :
    LibCharPolyC.c K k 4 (s3 K T) = LibTriCoefAll.esym K 4 k (LibCharSymDiag.g3 K (fun i => T i i)) := by
  rw [c_upper_lt K k 4 _ (LibSym3Tri.s3_tri K T h10)]
  exact esym_ext_lt K 4 k _ _ (s3_diag_tri K T h10)

/-- **Triangularizable 2×2: c_k(Sym²A).** -/
theorem c_s2_trz (k : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (h10 : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero) :
    LibCharPolyC.c K k 3 (s2 K A)
      = LibTriCoefAll.esym K 3 k (LibCharSymDiag.g2 K (fun i => mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i i)) :=
  (LibCharSymConj.c_s2_sim K k P Q A hPQ).symm.trans (c_s2_tri K k _ h10)

theorem c_s3_trz (k : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (h10 : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero) :
    LibCharPolyC.c K k 4 (s3 K A)
      = LibTriCoefAll.esym K 4 k (LibCharSymDiag.g3 K (fun i => mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i i)) :=
  (LibCharSymConj.c_s3_sim K k P Q A hPQ).symm.trans (c_s3_tri K k _ h10)

/-- **Triangularizable: c_k(A^e) = e_k((PAQ)_ii^e).** -/
theorem c_pow_trz (n k e : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = K.zero) :
    LibCharPolyC.c K k n (mpow (toSemi K) n A e)
      = LibTriCoefAll.esym K n k (fun s => pw K (mmul (toSemi K) n (mmul (toSemi K) n P A) Q s s) e) := by
  have hQP := LibCharPowDiag.qp_of_pq K n P Q hPQ
  refine (LibCharSim.c_sim K n k P Q (mpow (toSemi K) n A e) hPQ).symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k n _ (mpow (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) e)
    (fun i j hi hj => (LibTracePowSim.pow_conj K n P A Q hPQ hQP e i j hi hj).symm)) ?_
  exact c_tri_pow K n k e _ hT

end LibCharTriSym

#print axioms LibCharTriSym.c_s2_trz
#print axioms LibCharTriSym.c_s3_trz
#print axioms LibCharTriSym.c_pow_trz

#print axioms LibCharTriSym.c_upper_lt
#print axioms LibCharTriSym.s2_diag_tri
#print axioms LibCharTriSym.s3_diag_tri
#print axioms LibCharTriSym.c_s2_tri
#print axioms LibCharTriSym.c_s3_tri
