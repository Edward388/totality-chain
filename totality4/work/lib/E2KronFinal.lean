/-
  lib/E2KronFinal.lean — T46 shared library, cycle 731 (G621, G358, G381): exact e2(A⊗B) (no division by 2).

    e2_DO       e2(A) = D_A − O_A
    sq_split    (tr A)² = Σ A_aa² + 2 D_A
    T2_split    Σ_{b,b'} B_bb'B_b'b = Σ B_bb² + 2 O_B
    e2_kron     e2(A⊗B) = (tr A)² e2(B) + (tr B)² e2(A) − 2 e2(A) e2(B)   (any n, m, any commutative ring)
  Lean 4 core only, no axioms.
-/
import lib.E2KronExact

namespace LibE2KronFinal
open DetChain LibRing LibSum LibLegSum LibSymSplit LibE2KronExact

variable {R : Type} (K : CRing R)

abbrev Dg (n : Nat) (A : Nat → Nat → R) : R := SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a) (A a' a')))
abbrev Of (n : Nat) (A : Nat → Nat → R) : R := SS K (rng n) (rng n) (fun a a' => K.mul (Ilt K a a') (K.mul (A a a') (A a' a)))
abbrev Sq (n : Nat) (A : Nat → Nat → R) : R := sum (toSemi K) (fun a => K.mul (A a a) (A a a)) (rng n)
abbrev Tr (n : Nat) (A : Nat → Nat → R) : R := sum (toSemi K) (fun a => A a a) (rng n)

theorem e2_DO (n : Nat) (A : Nat → Nat → R) : LibCharQuad.e2 K n A = K.add (Dg K n A) (K.neg (Of K n A)) := by
  rw [LibE2Minors.e2_minors]
  show SS K (rng n) (rng n) (fun b b' => K.mul (indK (toSemi K) (decide (b < b'))) (LibE2Minors.m2 K A b b')) = _
  rw [SS_congr K _ _ _ (fun b b' => K.add (K.mul (Ilt K b b') (K.mul (A b b) (A b' b'))) (K.neg (K.mul (Ilt K b b') (K.mul (A b b') (A b' b)))))
    (fun b b' => by
      show K.mul (Ilt K b b') (K.add (K.mul (A b b) (A b' b')) (K.neg (K.mul (A b b') (A b' b)))) = _
      generalize Ilt K b b' = i; generalize A b b = y1; generalize A b' b' = y2; generalize A b b' = y3; generalize A b' b = y4; lib_ring),
    SS_add, SS_neg]

theorem sq_split (n : Nat) (A : Nat → Nat → R) : K.mul (Tr K n A) (Tr K n A) = K.add (Sq K n A) (K.add (Dg K n A) (Dg K n A)) := by
  rw [← SS_prod]
  exact sym_split K n (fun a a' => K.mul (A a a) (A a' a')) (fun a b => by generalize A a a = x; generalize A b b = y; lib_ring)

theorem T2_split (n : Nat) (A : Nat → Nat → R) :
    SS K (rng n) (rng n) (fun b b' => K.mul (A b b') (A b' b)) = K.add (Sq K n A) (K.add (Of K n A) (Of K n A)) :=
  sym_split K n (fun b b' => K.mul (A b b') (A b' b)) (fun a b => by generalize A a b = x; generalize A b a = y; lib_ring)

/-- **Exact e2(A⊗B).** -/
theorem e2_kron (n m' : Nat) (A B : Nat → Nat → R) :
    LibCharQuad.e2 K ((m' + 1) * n) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B))
      = K.add (K.add (K.mul (K.mul (Tr K n A) (Tr K n A)) (LibCharQuad.e2 K (m' + 1) B))
                     (K.mul (K.mul (Tr K (m' + 1) B) (Tr K (m' + 1) B)) (LibCharQuad.e2 K n A)))
          (K.neg (K.mul (K.add K.one K.one) (K.mul (LibCharQuad.e2 K n A) (LibCharQuad.e2 K (m' + 1) B)))) := by
  rw [e2_kron_parts]
  change K.add (K.add (K.mul (Dg K n A) (K.mul (Tr K (m' + 1) B) (Tr K (m' + 1) B))) (K.neg (K.mul (Of K n A) (SS K (rng (m' + 1)) (rng (m' + 1)) (fun b b' => K.mul (B b b') (B b' b))))))
      (K.mul (Sq K n A) (LibCharQuad.e2 K (m' + 1) B)) = _
  rw [T2_split, sq_split, sq_split, e2_DO K n A, e2_DO K (m' + 1) B]
  generalize Dg K n A = Da; generalize Of K n A = Oa; generalize Sq K n A = SqA
  generalize Dg K (m' + 1) B = Db; generalize Of K (m' + 1) B = Ob; generalize Sq K (m' + 1) B = SqB
  lib_ring

end LibE2KronFinal

#print axioms LibE2KronFinal.sq_split
#print axioms LibE2KronFinal.e2_kron

#print axioms LibE2KronFinal.e2_DO
#print axioms LibE2KronFinal.T2_split
