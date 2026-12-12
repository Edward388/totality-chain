/-
  lib/ChebPellCf.lean — T46 shared library: the Pell identity for Chebyshev polynomials as an identity of
  coefficient lists (not only of values), over any commutative ring:
    cassini        U_(n+1)^2 - U_n U_(n+2) ≡ 1                 (two Clebsch–Gordan sums of lib/ChebCG)
    cheb_pell_cf   T_(n+1)^2 - (x^2 - 1) U_n^2 ≡ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebCG

namespace LibChebPellCf
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly LibChebU LibChebCG

variable {R : Type} (K : CRing R)

theorem cf_zl (A B : List R) (j : Nat) : cf K (mulP K (K.zero :: A) B) j = cf K (K.zero :: mulP K A B) j := by
  show cf K (addP K (mulC K K.zero B) (K.zero :: mulP K A B)) j = _
  rw [cf_addP, cf_mulC]; lib_ring

theorem cons_ceq (c : R) (A B : List R) (h : CEq K A B) : CEq K (c :: A) (c :: B) := fun j => by
  cases j with
  | zero => rfl
  | succ j => exact h j

theorem cf_zz (A B : List R) (j : Nat) :
    cf K (mulP K (K.zero :: A) (K.zero :: B)) j = cf K (K.zero :: K.zero :: mulP K A B) j := by
  rw [cf_zl]
  cases j with
  | zero => rfl
  | succ j =>
    show cf K (mulP K A (K.zero :: B)) j = cf K (K.zero :: mulP K A B) j
    rw [LibResMulFirstAll.cf_mulP_comm, cf_zl]
    exact cons_ceq K K.zero _ _ (fun i => LibResMulFirstAll.cf_mulP_comm K B A i) j

theorem cf_x_cons (M : List R) (j : Nat) : cf K (mulP K [K.zero, K.one] M) j = cf K (K.zero :: M) j := by
  cases j with
  | zero => rw [cf_mul_x0]; rfl
  | succ j => rw [cf_mul_xs]; rfl

theorem cf_W (P : List R) (j : Nat) :
    cf K (mulP K [K.neg K.one, K.zero, K.one] P) j = K.add (K.neg (cf K P j)) (cf K (K.zero :: K.zero :: P) j) := by
  show cf K (addP K (mulC K (K.neg K.one) P) (K.zero :: mulP K [K.zero, K.one] P)) j = _
  rw [cf_addP, cf_mulC]
  rcases j with _ | _ | j
  · show K.add _ K.zero = K.add _ K.zero; lib_ring
  · show K.add _ (cf K (mulP K [K.zero, K.one] P) 0) = K.add _ K.zero
    rw [cf_mul_x0]; lib_ring
  · show K.add _ (cf K (mulP K [K.zero, K.one] P) (j + 1)) = K.add _ (cf K P j)
    rw [cf_mul_xs]; lib_ring

/-- **Cassini form.** `U_(n+1)^2 ≡ 1 + U_n U_(n+2)`. -/
theorem cassini (n : Nat) (j : Nat) :
    cf K (mulP K (chU K (n + 1)) (chU K (n + 1))) j = K.add (cf K [K.one] j) (cf K (mulP K (chU K n) (chU K (n + 2))) j) := by
  have h1 := cg_sum K (n + 1) 0 j
  have h2 := cg_sum K n 2 j
  rw [show n + 1 + 0 = n + 1 from rfl] at h1
  rw [h1, h2, cf_usum]; rfl

/-- **Pell identity, coefficientwise.** `T_(n+1)^2 − (x^2 − 1) U_n^2 ≡ 1`. -/
theorem cheb_pell_cf (n : Nat) :
    CEq K (addP K (mulP K (chT K (n + 1)) (chT K (n + 1)))
      (mulC K (K.neg K.one) (mulP K [K.neg K.one, K.zero, K.one] (mulP K (chU K n) (chU K n))))) [K.one] := fun j => by
  rw [cf_addP, cf_mulC, cf_W, cf_mulP_congr K _ (TU K n) _ (TU K n) (T_eq_U K n) (T_eq_U K n) j]
  show K.add (cf K (mulP K (addP K (chU K (n + 1)) (mulC K (K.neg K.one) (K.zero :: chU K n)))
      (addP K (chU K (n + 1)) (mulC K (K.neg K.one) (K.zero :: chU K n)))) j) _ = _
  rw [cf_mulP_addP_l, cf_mulP_addP_r, cf_mulP_addP_r, cf_mulP_mulC, cf_mulP_mulC,
    LibResMulFirstAll.cf_mulP_comm K (chU K (n + 1)) (mulC K (K.neg K.one) (K.zero :: chU K n)), cf_mulP_mulC,
    LibResMulFirstAll.cf_mulP_comm K (K.zero :: chU K n) (mulC K (K.neg K.one) (K.zero :: chU K n)), cf_mulP_mulC,
    cf_zz, cf_zl]
  have hU := cf_U2_mul K n (chU K n) j
  rw [cf_x_cons] at hU
  have hc : cf K (K.zero :: mulP K (chU K (n + 1)) (chU K n)) j = cf K (K.zero :: mulP K (chU K n) (chU K (n + 1))) j :=
    cons_ceq K K.zero _ _ (fun i => LibResMulFirstAll.cf_mulP_comm K _ _ i) j
  rw [hc] at hU
  have hs := cassini K n j
  rw [LibResMulFirstAll.cf_mulP_comm K (chU K n) (chU K (n + 2))] at hs
  rw [hs]
  have e : cf K (mulP K (chU K (n + 2)) (chU K n)) j
      = K.add (K.mul (two K) (cf K (K.zero :: mulP K (chU K n) (chU K (n + 1))) j)) (K.neg (cf K (mulP K (chU K n) (chU K n)) j)) := hU
  rw [e]; unfold two; lib_ring

end LibChebPellCf

#print axioms LibChebPellCf.cf_zl
#print axioms LibChebPellCf.cons_ceq
#print axioms LibChebPellCf.cf_zz
#print axioms LibChebPellCf.cf_x_cons
#print axioms LibChebPellCf.cf_W
#print axioms LibChebPellCf.cassini
#print axioms LibChebPellCf.cheb_pell_cf
