/-
  lib/ChebDer.lean — T46 shared library: the derivative of a Chebyshev polynomial of the first kind,
  coefficientwise, over any commutative ring:
    tu_cf0, tu_cfs   lib/ChebU.T_eq_U read on coefficients
    der_T            T_(n+1)' ≡ (n+1) U_n
    demo_der_t3      T_3' = 3 U_2 over Int
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebU
import lib.DerMul

namespace LibChebDer
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly LibChebRec LibChebU
  LibPolyDer LibDerMul

variable {R : Type} (K : CRing R)

theorem tu_cf0 (n : Nat) : cf K (chT K (n + 1)) 0 = cf K (chU K (n + 1)) 0 := by
  rw [T_eq_U K n 0]; show cf K (addP K (chU K (n + 1)) (mulC K (K.neg K.one) (K.zero :: chU K n))) 0 = _
  rw [cf_addP, cf_mulC]; show K.add _ (K.mul _ K.zero) = _; lib_ring

theorem tu_cfs (n j : Nat) :
    cf K (chT K (n + 1)) (j + 1) = K.add (cf K (chU K (n + 1)) (j + 1)) (K.neg (cf K (chU K n) j)) := by
  rw [T_eq_U K n (j + 1)]; show cf K (addP K (chU K (n + 1)) (mulC K (K.neg K.one) (K.zero :: chU K n))) (j + 1) = _
  rw [cf_addP, cf_mulC]; show K.add _ (K.mul _ (cf K (chU K n) j)) = _; lib_ring

def D (n : Nat) : Prop := ∀ j, K.mul (castN K (j + 1)) (cf K (chT K (n + 1)) (j + 1)) = K.mul (castN K (n + 1)) (cf K (chU K n) j)

theorem d0 : D K 0 := fun j => by
  cases j with
  | zero => show K.mul (K.add K.one K.zero) K.one = K.mul (K.add K.one K.zero) K.one; rfl
  | succ j => show K.mul _ K.zero = K.mul _ K.zero; lib_ring

theorem d1 : D K 1 := fun j => by
  rcases j with _ | _ | j
  · show K.mul (castN K 1) (K.mul (two K) K.zero) = K.mul (castN K 2) K.zero; lib_ring
  · show K.mul (castN K 2) (K.mul (two K) K.one) = K.mul (castN K 2) (two K); lib_ring
  · show K.mul _ K.zero = K.mul _ K.zero; lib_ring

theorem alg (cj cn u1 u0 t : R) (h1 : K.mul (K.add K.one cj) t = K.mul cn u0)
    (h2 : K.mul cj (K.add (K.add (K.mul (two K) u1) (K.neg u0)) (K.neg u1)) = K.mul (K.add K.one cn) u1) :
    K.mul (K.add K.one cj) (K.add (K.mul (two K) (K.add (K.add (K.mul (two K) u1) (K.neg u0)) (K.neg u1))) (K.neg t))
      = K.mul (K.add K.one (K.add K.one cn)) (K.add (K.mul (two K) u1) (K.neg u0)) := by
  have g : K.mul (K.add K.one cj) (K.add (K.mul (two K) (K.add (K.add (K.mul (two K) u1) (K.neg u0)) (K.neg u1))) (K.neg t))
      = K.add (K.add (K.mul (two K) (K.add (K.add (K.mul (two K) u1) (K.neg u0)) (K.neg u1)))
          (K.mul (two K) (K.mul cj (K.add (K.add (K.mul (two K) u1) (K.neg u0)) (K.neg u1)))))
          (K.neg (K.mul (K.add K.one cj) t)) := by lib_ring
  rw [g, h1, h2]; unfold two; lib_ring

theorem d_step (n : Nat) (h0 : D K n) (h1 : D K (n + 1)) : D K (n + 2) := fun j => by
  cases j with
  | zero =>
    have a0 := h0 0
    have e : cf K (chT K (n + 1)) 1 = K.mul (castN K (n + 1)) (cf K (chU K n) 0) := by
      rw [← a0]; show _ = K.mul (K.add K.one K.zero) (cf K (chT K (n + 1)) 1); lib_ring
    show K.mul (K.add K.one K.zero) (cf K (chT K (n + 1 + 2)) 1) = K.mul (castN K (n + 3)) (cf K (chU K (n + 2)) 0)
    rw [cf_T2_succ, tu_cf0 K (n + 1), cf_U2_zero, e]
    show K.mul (K.add K.one K.zero) (K.add (K.mul (two K) (K.neg (cf K (chU K n) 0)))
        (K.neg (K.mul (castN K (n + 1)) (cf K (chU K n) 0))))
      = K.mul (K.add K.one (K.add K.one (castN K (n + 1)))) (K.neg (cf K (chU K n) 0))
    unfold two; lib_ring
  | succ j =>
    have a0 := h0 (j + 1)
    have a1 := h1 j
    have hT2 : K.mul (castN K (j + 1)) (cf K (chT K (n + 1 + 1)) (j + 1)) = K.mul (castN K (n + 2)) (cf K (chU K (n + 1)) j) := a1
    rw [tu_cfs K (n + 1) j, cf_U2_succ] at hT2
    show K.mul (castN K (j + 2)) (cf K (chT K (n + 1 + 2)) (j + 2)) = K.mul (castN K (n + 3)) (cf K (chU K (n + 2)) (j + 1))
    rw [cf_T2_succ, tu_cfs K (n + 1) j, cf_U2_succ]
    exact alg K (castN K (j + 1)) (castN K (n + 1)) _ _ _ a0 hT2

theorem d_pair : ∀ n : Nat, And (D K n) (D K (n + 1))
  | 0 => ⟨d0 K, d1 K⟩
  | n + 1 => ⟨(d_pair n).2, d_step K n (d_pair n).1 (d_pair n).2⟩

/-- **T_(n+1)' ≡ (n+1) U_n.** -/
theorem der_T (n : Nat) : CEq K (der K (chT K (n + 1))) (mulC K (castN K (n + 1)) (chU K n)) := fun j => by
  rw [cf_der, cf_mulC]; exact (d_pair K n).1 j

theorem demo_der_t3 : der LibInt.intR (chT LibInt.intR 3) = [-3, 0, 12] := by decide

theorem demo_3u2 : LibPoly.mulC LibInt.intR 3 (chU LibInt.intR 2) = [-3, 0, 12] := by decide

end LibChebDer

#print axioms LibChebDer.tu_cf0
#print axioms LibChebDer.tu_cfs
#print axioms LibChebDer.d0
#print axioms LibChebDer.d1
#print axioms LibChebDer.alg
#print axioms LibChebDer.d_step
#print axioms LibChebDer.d_pair
#print axioms LibChebDer.der_T
#print axioms LibChebDer.demo_der_t3
#print axioms LibChebDer.demo_3u2
