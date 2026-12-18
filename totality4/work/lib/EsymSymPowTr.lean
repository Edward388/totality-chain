/-
  lib/EsymSymPowTr.lean — T46 shared library: traces of tensor products and of list convolutions, and the
  addition law for complete homogeneous sums.
    tr_perm     permuted lists have the same trace
    tr_prod     tr (A ⊗ B) = tr A · tr B
    tr_cvl      tr (cvl A B k) = Σ_(i+j=k) tr (A i) · tr (B j)      (Newton.cv)
    hh_app      h_k(L ++ M) = Σ_(i+j=k) h_i(L) h_j(M)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPowApp

namespace LibEsymSymPowTr
open DetChain LibRing LibNewton LibHDual LibEsymProdL LibEsymSymPow LibEsymSymPowH LibEsymSymPowApp

section
variable {V : Type} (K : CRing V)

theorem tr_perm {A B : List V} (h : List.Perm A B) : tr K A = tr K B := by
  induction h with
  | nil => rfl
  | cons x _ ih => show K.add x (tr K _) = K.add x (tr K _); rw [ih]
  | swap x y l => show K.add y (K.add x (tr K l)) = K.add x (K.add y (tr K l)); lib_ring
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem tr_prod (B : List V) : ∀ A : List V, tr K (prodList K A B) = K.mul (tr K A) (tr K B)
  | [] => by show K.zero = K.mul K.zero (tr K B); lib_ring
  | x :: A => by
    show tr K (B.map (K.mul x) ++ prodList K A B) = K.mul (K.add x (tr K A)) (tr K B)
    rw [tr_app, tr_map, tr_prod B A]; lib_ring

theorem tr_cvl (B : Nat → List V) : ∀ (k : Nat) (A : Nat → List V),
    tr K (cvl K A B k) = cv K (fun i => tr K (A i)) (fun j => tr K (B j)) k
  | 0, A => tr_prod K (B 0) (A 0)
  | k + 1, A => by
    show tr K (prodList K (A 0) (B (k + 1)) ++ cvl K (fun j => A (j + 1)) B k)
      = K.add (K.mul (tr K (A 0)) (tr K (B (k + 1)))) (cv K (fun i => tr K (A (i + 1))) (fun j => tr K (B j)) k)
    rw [tr_app, tr_prod, tr_cvl B k (fun j => A (j + 1))]

/-- **Addition law: h_k(L ++ M) = Σ_(i+j=k) h_i(L) h_j(M).** -/
theorem hh_app (L M : List V) (k : Nat) : hh K (L ++ M) k = cv K (hh K L) (hh K M) k := by
  rw [← tr_symk K (L ++ M) k, tr_perm K (symk_app K M L k), tr_cvl K (symk K M) k (symk K L)]
  exact cv_ext K k _ _ _ _ (fun i => tr_symk K L i) (fun j => tr_symk K M j)
end

end LibEsymSymPowTr

#print axioms LibEsymSymPowTr.tr_perm
#print axioms LibEsymSymPowTr.tr_prod
#print axioms LibEsymSymPowTr.tr_cvl
#print axioms LibEsymSymPowTr.hh_app
