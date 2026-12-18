/-
  lib/EsymHermitePerm.lean — T46 shared library: Hermite reciprocity on root lists, every m and n:
    Sym^k(Sym^n [a, b]) ~ Sym^n(Sym^k [a, b])        (a permutation; so the same e_k, local factors, traces)
    S n k        symk (rts n 0) k
    S_rec1       S (n+1) (k+1) = a^(n+1) · S (n+1) k ++ b^(k+1) · S n (k+1)
    S_rec2       S (n+1) (k+1) ~ b^(n+1) · S (n+1) k ++ a^(k+1) · S n (k+1)
    S_symm       S n k ~ S k n
    hermite_perm, hermite_ee
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymHermite
import lib.EsymSymPowPerm
import lib.EsymProdDet

namespace LibEsymHermitePerm
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymSymPow
  LibEsymPieri

section
variable {V : Type} (K : CRing V) (a b : V)

def S (n k : Nat) : List V := symk K (rts K a b n 0) k

theorem S_zero (n : Nat) : S K a b n 0 = [K.one] := symk_zero K _

theorem S_base (k : Nat) : S K a b 0 k = [K.one] := by
  show symk K [LibTlatUpPow.pw K b 0] k = [K.one]
  rw [symk_single, show LibTlatUpPow.pw K b 0 = K.one from rfl, LibEsymProdDet.one_pw]

theorem S_rec1 (n k : Nat) :
    S K a b (n + 1) (k + 1) = (S K a b (n + 1) k).map (K.mul (K.mul (LibTlatUpPow.pw K a (n + 1)) K.one))
      ++ (S K a b n (k + 1)).map (K.mul (LibTlatUpPow.pw K b (k + 1))) := by
  show (symk K (K.mul (LibTlatUpPow.pw K a (n + 1)) K.one :: rts K a b n 1) k).map
      (K.mul (K.mul (LibTlatUpPow.pw K a (n + 1)) K.one)) ++ symk K (rts K a b n 1) (k + 1) = _
  rw [show symk K (rts K a b n 1) (k + 1)
      = (symk K (rts K a b n 0) (k + 1)).map (K.mul (LibTlatUpPow.pw K b (k + 1))) from by
    rw [LibEsymCGStep.rts_shift_be K a b n 0, symk_map]]
  rfl

theorem S_rec2 (n k : Nat) : List.Perm (S K a b (n + 1) (k + 1))
    ((S K a b (n + 1) k).map (K.mul (LibTlatUpPow.pw K b (n + 1)))
      ++ (S K a b n (k + 1)).map (K.mul (LibTlatUpPow.pw K a (k + 1)))) := by
  have hp : List.Perm (rts K a b (n + 1) 0)
      (LibTlatUpPow.pw K b (n + 1) :: (rts K a b n 0).map (K.mul a)) := by
    rw [LibEsymSymLBridge.rts_snoc K a b n 0]
    have h := perm_middle' (LibTlatUpPow.pw K b (n + 1 + 0)) [] ((rts K a b n 0).map (K.mul a))
    rw [app_nil'] at h
    exact List.Perm.symm h
  refine List.Perm.trans (LibEsymSymPowPerm.symk_perm K hp (k + 1)) ?_
  show List.Perm ((symk K (LibTlatUpPow.pw K b (n + 1) :: (rts K a b n 0).map (K.mul a)) k).map
      (K.mul (LibTlatUpPow.pw K b (n + 1))) ++ symk K ((rts K a b n 0).map (K.mul a)) (k + 1)) _
  rw [symk_map]
  exact perm_app_right' _ (perm_map' _ (LibEsymSymPowPerm.symk_perm K (List.Perm.symm hp) k))

theorem S_symm_succ (n : Nat) (ih : ∀ k, List.Perm (S K a b n k) (S K a b k n)) :
    ∀ k, List.Perm (S K a b (n + 1) k) (S K a b k (n + 1))
  | 0 => by rw [S_zero, S_base]
  | k + 1 => by
    rw [S_rec1]
    refine List.Perm.trans ?_ (List.Perm.symm (S_rec2 K a b k n))
    rw [map_c K (show K.mul (LibTlatUpPow.pw K a (n + 1)) K.one = LibTlatUpPow.pw K a (n + 1) from by lib_ring)]
    refine List.Perm.trans (perm_app_comm' _ _) ?_
    exact List.Perm.trans (perm_app_right' _ (perm_map' _ (ih (k + 1))))
      (perm_app_left' _ (perm_map' _ (S_symm_succ n ih k)))

theorem S_symm : ∀ n k : Nat, List.Perm (S K a b n k) (S K a b k n)
  | 0, k => by rw [S_base, S_zero]
  | n + 1, k => S_symm_succ K a b n (S_symm n) k

/-- **Hermite reciprocity: Sym^k(Sym^n) ~ Sym^n(Sym^k) on root lists.** -/
theorem hermite_perm (n k : Nat) :
    List.Perm (symk K (symk K [a, b] n) k) (symk K (symk K [a, b] k) n) := by
  rw [symk_std K, symk_std K]
  exact S_symm K a b n k

theorem hermite_ee (n k : Nat) : ee K (symk K (symk K [a, b] n) k) (symk K (symk K [a, b] k) n) :=
  LibSymPerm.esym_perm K (hermite_perm K a b n k)
end

end LibEsymHermitePerm

#print axioms LibEsymHermitePerm.S_zero
#print axioms LibEsymHermitePerm.S_base
#print axioms LibEsymHermitePerm.S_rec1
#print axioms LibEsymHermitePerm.S_rec2
#print axioms LibEsymHermitePerm.S_symm_succ
#print axioms LibEsymHermitePerm.S_symm
#print axioms LibEsymHermitePerm.hermite_perm
#print axioms LibEsymHermitePerm.hermite_ee
