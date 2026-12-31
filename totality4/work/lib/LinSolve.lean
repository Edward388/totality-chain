/-
  lib/LinSolve.lean — T46 shared library, cycle 355 (G34): solutions of systems of linear equations.

  det A · d' = 1 (det A invertible):
    solve_exists   x = d'·adj(A) b solves A x = b             (i < n)
    solve_unique   A x = A y (i < n) ⇒ x = y (i < n)
  (Adjugate.inv_right, adj_left; Matrix.mvec_mmul.)
  Lean 4 core only, no axioms.
-/
import lib.FermatCurve
import lib.MatCert

namespace LibLinSolve
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibAdj

variable {R : Type} (K : CRing R) (n : Nat) (A : Nat → Nat → R) (d' : R) (hd : K.mul (det K n A) d' = K.one)

theorem mvec_congr (M : Nat → Nat → R) (v w : Nat → R) (i : Nat) (h : ∀ j, j < n → v j = w j) :
    mvec (toSemi K) n M v i = mvec (toSemi K) n M w i :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun j hj => by
    show K.mul (M i j) (v j) = K.mul (M i j) (w j); rw [h j (LibBinom.mem_rng hj)])

theorem mvec_congr_m (M M' : Nat → Nat → R) (v : Nat → R) (i : Nat) (h : ∀ j, j < n → M i j = M' i j) :
    mvec (toSemi K) n M v i = mvec (toSemi K) n M' v i :=
  sum_ext_mem (toSemi K) _ _ (rng n) (fun j hj => by
    show K.mul (M i j) (v j) = K.mul (M' i j) (v j); rw [h j (LibBinom.mem_rng hj)])

include hd in
/-- **Existence of a solution: A (d' adj A b) = b.** -/
theorem solve_exists (b : Nat → R) (i : Nat) (hi : i < n) :
    mvec (toSemi K) n A (mvec (toSemi K) n (fun j k => K.mul d' (adj K n A j k)) b) i = b i := by
  refine Eq.trans (mvec_mmul (toSemi K) n A (fun j k => K.mul d' (adj K n A j k)) b i).symm ?_
  rw [mvec_congr_m K n _ (idM K) b i (fun j hj => inv_right K n A d' hd i j hi hj)]
  exact LibMatCert.mvec_ident (toSemi K) n b hi

include hd in
/-- **Uniqueness of the solution.** -/
theorem solve_unique (x y : Nat → R) (h : ∀ i, i < n → mvec (toSemi K) n A x i = mvec (toSemi K) n A y i)
    (i : Nat) (hi : i < n) : x i = y i := by
  let Lm : Nat → Nat → R := fun j k => K.mul d' (adj K n A j k)
  have hL : ∀ j k, j < n → k < n → mmul (toSemi K) n Lm A j k = idM K j k := by
    intro j k hj hk
    have e := adj_left K n A d' hd j k hj hk
    show sum (toSemi K) (fun l => K.mul (K.mul d' (adj K n A j l)) (A l k)) (rng n) = idM K j k
    refine Eq.trans (sum_ext (toSemi K) _ (fun l => K.mul d' (K.mul (adj K n A j l) (A l k))) (fun l => by lib_ring) _) ?_
    refine Eq.trans (mul_sum (toSemi K) d' _ _).symm ?_
    show K.mul d' (mmul (toSemi K) n (adj K n A) A j k) = _
    rw [e]
    calc K.mul d' (K.mul (idM K j k) (det K n A)) = K.mul (idM K j k) (K.mul (det K n A) d') := by lib_ring
      _ = idM K j k := by rw [hd]; lib_ring
  have ex : x i = mvec (toSemi K) n Lm (mvec (toSemi K) n A x) i := by
    refine Eq.trans ?_ (mvec_mmul (toSemi K) n Lm A x i)
    rw [mvec_congr_m K n _ (idM K) x i (fun j hj => hL i j hi hj)]
    exact (LibMatCert.mvec_ident (toSemi K) n x hi).symm
  have ey : y i = mvec (toSemi K) n Lm (mvec (toSemi K) n A y) i := by
    refine Eq.trans ?_ (mvec_mmul (toSemi K) n Lm A y i)
    rw [mvec_congr_m K n _ (idM K) y i (fun j hj => hL i j hi hj)]
    exact (LibMatCert.mvec_ident (toSemi K) n y hi).symm
  rw [ex, ey]
  exact mvec_congr K n Lm _ _ i h

end LibLinSolve

#print axioms LibLinSolve.solve_exists
#print axioms LibLinSolve.solve_unique

#print axioms LibLinSolve.mvec_congr
#print axioms LibLinSolve.mvec_congr_m
