/-
  lib/EsymAltKSum.lean — T46 shared library: the exterior power of a direct sum of root lists,
    Lambda^k (A ++ B) ~ sum over i + j = k of Lambda^i A (x) Lambda^j B   (a permutation of lists).
    cva          cva A B j a = Lambda^a A (x) Lambda^j B ++ Lambda^(a+1) A (x) Lambda^(j-1) B ++ ... (down to j = 0)
    swap_mid     A ++ B ++ (C ++ D) ~ A ++ C ++ (B ++ D)
    pl_one       prodList [1] N = N
    cva_cons     (cva A B j a) scaled by x ++ cva A B j (a+1) ~ cva (x :: A) B j (a+1)
    altk_app     Lambda^k (A ++ B) ~ cva A B k 0
    cvs, esym_app_conv   e_k(A ++ B) = sum over i + j = k of e_i(A) e_j(B)   (trace of altk_app)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltK

namespace LibEsymAltKSum
open DetChain LibRing LibNewton LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymSymPowH
  LibEsymSymPowTr LibEsymAltK

section
variable {V : Type} (K : CRing V)

/-- cva A B j a = concatenation over t = 0..j of Lambda^(a+t) A (x) Lambda^(j-t) B. -/
def cva (A B : List V) : Nat → Nat → List V
  | 0, a => prodList K (altk K A a) (altk K B 0)
  | j + 1, a => prodList K (altk K A a) (altk K B (j + 1)) ++ cva A B j (a + 1)

theorem swap_mid (A B C D : List V) : List.Perm (A ++ B ++ (C ++ D)) (A ++ C ++ (B ++ D)) := by
  rw [app_assoc' A B, app_assoc' A C]
  refine perm_app_left' A ?_
  rw [← app_assoc' B C D, ← app_assoc' C B D]
  exact perm_app_right' D (perm_app_comm' B C)

theorem pl_one (N : List V) : prodList K [K.one] N = N := by
  show N.map (K.mul K.one) ++ [] = N
  rw [app_nil', map_one]

theorem cva_cons (x : V) (A B : List V) : ∀ (j a : Nat),
    List.Perm ((cva K A B j a).map (K.mul x) ++ cva K A B j (a + 1)) (cva K (x :: A) B j (a + 1))
  | 0, a => by
    show List.Perm ((prodList K (altk K A a) (altk K B 0)).map (K.mul x) ++ prodList K (altk K A (a + 1)) (altk K B 0))
      (prodList K ((altk K A a).map (K.mul x) ++ altk K A (a + 1)) (altk K B 0))
    rw [prod_app_left K, prod_map_left K x]
  | j + 1, a => by
    show List.Perm ((prodList K (altk K A a) (altk K B (j + 1)) ++ cva K A B j (a + 1)).map (K.mul x)
        ++ (prodList K (altk K A (a + 1)) (altk K B (j + 1)) ++ cva K A B j (a + 1 + 1)))
      (prodList K ((altk K A a).map (K.mul x) ++ altk K A (a + 1)) (altk K B (j + 1)) ++ cva K (x :: A) B j (a + 1 + 1))
    rw [map_app', prod_app_left K, prod_map_left K x]
    exact List.Perm.trans (swap_mid _ _ _ _) (perm_app_left' _ (cva_cons x A B j (a + 1)))

/-- **Exterior power of a direct sum.** -/
theorem altk_app (B : List V) : ∀ (A : List V) (k : Nat), List.Perm (altk K (A ++ B) k) (cva K A B k 0)
  | [], 0 => by
    show List.Perm (altk K B 0) (prodList K [K.one] (altk K B 0))
    rw [pl_one]
  | [], k + 1 => by
    show List.Perm (altk K B (k + 1)) (prodList K [K.one] (altk K B (k + 1)) ++ cva K [] B k 1)
    rw [pl_one]
    have h : ∀ (j a : Nat), cva K [] B j (a + 1) = [] := by
      intro j
      induction j with
      | zero => intro a; rfl
      | succ j ih => intro a; show [] ++ cva K [] B j (a + 1 + 1) = []; rw [ih (a + 1)]; rfl
    rw [h k 0, app_nil']
  | x :: A, 0 => by
    show List.Perm [K.one] (prodList K [K.one] (altk K B 0))
    rw [pl_one, altk_zero]
  | x :: A, k + 1 => by
    show List.Perm ((altk K (A ++ B) k).map (K.mul x) ++ altk K (A ++ B) (k + 1))
      (prodList K [K.one] (altk K B (k + 1)) ++ cva K (x :: A) B k (0 + 1))
    have e : cva K A B (k + 1) 0 = altk K B (k + 1) ++ cva K A B k 1 := by
      show prodList K (altk K A 0) (altk K B (k + 1)) ++ cva K A B k (0 + 1) = _
      rw [altk_zero, pl_one]
    have h1 := altk_app B A (k + 1)
    rw [e] at h1
    rw [pl_one]
    refine List.Perm.trans (perm_app_right' _ (perm_map' (K.mul x) (altk_app B A k))) ?_
    refine List.Perm.trans (perm_app_left' _ h1) ?_
    rw [← app_assoc']
    refine List.Perm.trans (perm_app_right' _ (perm_app_comm' _ _)) ?_
    rw [app_assoc']
    exact perm_app_left' _ (cva_cons K x A B k 0)

/-- cvs A B j a = sum over t = 0..j of e_(a+t)(A) e_(j-t)(B). -/
def cvs (A B : List V) : Nat → Nat → V
  | 0, a => K.mul (esym K A a) (esym K B 0)
  | j + 1, a => K.add (K.mul (esym K A a) (esym K B (j + 1))) (cvs A B j (a + 1))

theorem tr_cva (A B : List V) : ∀ (j a : Nat), tr K (cva K A B j a) = cvs K A B j a
  | 0, a => by
    show tr K (prodList K (altk K A a) (altk K B 0)) = _
    rw [tr_prod, tr_altk, tr_altk]; rfl
  | j + 1, a => by
    show tr K (prodList K (altk K A a) (altk K B (j + 1)) ++ cva K A B j (a + 1)) = _
    rw [tr_app, tr_prod, tr_altk, tr_altk, tr_cva A B j (a + 1)]; rfl

/-- **e_k(A ++ B) = sum over i + j = k of e_i(A) e_j(B).** -/
theorem esym_app_conv (A B : List V) (k : Nat) : esym K (A ++ B) k = cvs K A B k 0 := by
  rw [← tr_altk K (A ++ B) k, tr_perm K (altk_app K B A k), tr_cva]
end

end LibEsymAltKSum

#print axioms LibEsymAltKSum.swap_mid
#print axioms LibEsymAltKSum.pl_one
#print axioms LibEsymAltKSum.cva_cons
#print axioms LibEsymAltKSum.altk_app
#print axioms LibEsymAltKSum.tr_cva
#print axioms LibEsymAltKSum.esym_app_conv
