/-
  lib/EsymAdams.lean — T46 shared library: Adams operations on root lists (entrywise j-th powers).
    psi             psi j L = entrywise j-th powers
    psi_app         psi j (A ⊕ B) = psi j A ⊕ psi j B
    psi_prod        psi j (A ⊗ B) = psi j A ⊗ psi j B
    psi_psi         psi k (psi j L) = psi (j k) L;  psi_one: psi 1 L = L scaled by 1
    pj_app, pj_prod p_j(A ⊕ B) = p_j(A) + p_j(B);  p_j(A ⊗ B) = p_j(A) p_j(B)
    pj_alt2_prod    p_j(A)^2 p_j(B)^2 = p_(2j)(A) p_(2j)(B) + 2 p_j(Lambda^2 (A ⊗ B))
    pj_sym2_prod    2 p_j(Sym^2 (A ⊗ B)) = p_j(A)^2 p_j(B)^2 + p_(2j)(A) p_(2j)(B)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKNewton

namespace LibEsymAdams
open DetChain LibRing LibNewton LibEsymProdL LibEsymSymPowH LibEsymAltKChar LibEsymSymPow LibEsymAltK

section
variable {V : Type} (K : CRing V)

def psi (j : Nat) (L : List V) : List V := L.map (fun x => LibTlatUpPow.pw K x j)

theorem psi_app (j : Nat) (A B : List V) : psi K j (A ++ B) = psi K j A ++ psi K j B :=
  LibEsymProdAlg.map_app' _ A B

theorem psi_prod (j : Nat) (B : List V) : ∀ A : List V, psi K j (prodList K A B) = prodList K (psi K j A) (psi K j B)
  | [] => rfl
  | a :: A => by
    show psi K j (B.map (K.mul a) ++ prodList K A B) = (psi K j B).map (K.mul (LibTlatUpPow.pw K a j)) ++ prodList K (psi K j A) (psi K j B)
    rw [psi_app, psi_prod j B A]
    show (B.map (K.mul a)).map (fun x => LibTlatUpPow.pw K x j) ++ _ = _
    rw [LibEsymAltKQBinEe.map_pw_mul]
    rfl

theorem psi_psi (j k : Nat) : ∀ L : List V, psi K k (psi K j L) = psi K (j * k) L
  | [] => rfl
  | x :: L => by
    show LibTlatUpPow.pw K (LibTlatUpPow.pw K x j) k :: psi K k (psi K j L) = LibTlatUpPow.pw K x (j * k) :: psi K (j * k) L
    rw [psi_psi j k L, LibEsymAltKNewton.pw_pw]

theorem psi_one : ∀ L : List V, psi K 1 L = L.map (K.mul K.one)
  | [] => rfl
  | x :: L => by
    show K.mul K.one x :: psi K 1 L = K.mul K.one x :: L.map (K.mul K.one)
    rw [psi_one L]

theorem pj_app (A B : List V) (j : Nat) : pj K (A ++ B) j = K.add (pj K A j) (pj K B j) := by
  show tr K (psi K j (A ++ B)) = _
  rw [psi_app, tr_app]; rfl

theorem pj_prod (A B : List V) (j : Nat) : pj K (prodList K A B) j = K.mul (pj K A j) (pj K B j) := by
  show tr K (psi K j (prodList K A B)) = _
  rw [psi_prod, LibEsymSymPowTr.tr_prod]; rfl

theorem pj_alt2_prod (A B : List V) (j : Nat) :
    K.mul (K.mul (pj K A j) (pj K B j)) (K.mul (pj K A j) (pj K B j))
      = K.add (K.mul (pj K A (j + j)) (pj K B (j + j)))
          (K.add (pj K (altk K (prodList K A B) 2) j) (pj K (altk K (prodList K A B) 2) j)) := by
  rw [← pj_prod K A B j, ← pj_prod K A B (j + j), pj_alt2]

theorem pj_sym2_prod (A B : List V) (j : Nat) :
    K.add (pj K (symk K (prodList K A B) 2) j) (pj K (symk K (prodList K A B) 2) j)
      = K.add (K.mul (K.mul (pj K A j) (pj K B j)) (K.mul (pj K A j) (pj K B j))) (K.mul (pj K A (j + j)) (pj K B (j + j))) := by
  rw [← pj_prod K A B j, ← pj_prod K A B (j + j), pj_sym2]
end

end LibEsymAdams

#print axioms LibEsymAdams.psi_app
#print axioms LibEsymAdams.psi_prod
#print axioms LibEsymAdams.psi_psi
#print axioms LibEsymAdams.psi_one
#print axioms LibEsymAdams.pj_app
#print axioms LibEsymAdams.pj_prod
#print axioms LibEsymAdams.pj_alt2_prod
#print axioms LibEsymAdams.pj_sym2_prod
