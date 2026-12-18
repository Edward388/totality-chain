/-
  lib/EsymHermite.lean — T46 shared library: Hermite reciprocity in trace form for every m and n,
    tr Sym^k(Sym^n [a, b]) = tr Sym^n(Sym^k [a, b]),
  i.e. h_k(a^n, a^(n-1) b, ..., b^n) is symmetric in n and k (the two q-Pascal recursions).
    hh_map     h_k(c · L) = c^k h_k(L)
    H          H n k = h_k(Sym^n roots)
    H_rec1     H (n+1) (k+1) = b^(k+1) H n (k+1) + a^(n+1) H (n+1) k
    H_rec2     H (n+1) (k+1) = a^(k+1) H n (k+1) + b^(n+1) H (n+1) k
    H_symm     H n k = H k n
    hermite    tr Sym^k(Sym^n [a, b]) = tr Sym^n(Sym^k [a, b])
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPowTr
import lib.EsymSymLBridge
import lib.SymPerm

namespace LibEsymHermite
open DetChain LibRing LibNewton LibHDual LibTlatSymEsym LibEsymProdAlg LibEsymPermCG LibEsymSymPow LibEsymSymPowH

section
variable {V : Type} (K : CRing V)

theorem hh_map (c : V) (L : List V) (k : Nat) :
    hh K (L.map (K.mul c)) k = K.mul (LibTlatUpPow.pw K c k) (hh K L k) := by
  rw [← tr_symk K, ← tr_symk K, symk_map, tr_map]

variable (a b : V)

def H (n k : Nat) : V := hh K (rts K a b n 0) k

theorem H_zero (n : Nat) : H K a b n 0 = K.one := hh_zero K _

theorem H_base (k : Nat) : H K a b 0 k = K.one := by
  show hh K [K.one] k = K.one
  induction k with
  | zero => rfl
  | succ k ih =>
    show K.add (hh K [] (k + 1)) (K.mul K.one (hh K [K.one] k)) = K.one
    rw [ih]; show K.add K.zero (K.mul K.one K.one) = K.one; lib_ring

theorem H_rec1 (n k : Nat) :
    H K a b (n + 1) (k + 1) = K.add (K.mul (LibTlatUpPow.pw K b (k + 1)) (H K a b n (k + 1)))
      (K.mul (K.mul (LibTlatUpPow.pw K a (n + 1)) K.one) (H K a b (n + 1) k)) := by
  show K.add (hh K (rts K a b n 1) (k + 1))
    (K.mul (K.mul (LibTlatUpPow.pw K a (n + 1)) K.one) (hh K (rts K a b (n + 1) 0) k)) = _
  rw [LibEsymCGStep.rts_shift_be K a b n 0, hh_map]
  rfl

theorem H_rec2 (n k : Nat) :
    H K a b (n + 1) (k + 1) = K.add (K.mul (LibTlatUpPow.pw K a (k + 1)) (H K a b n (k + 1)))
      (K.mul (LibTlatUpPow.pw K b (n + 1)) (H K a b (n + 1) k)) := by
  have hp : List.Perm (rts K a b (n + 1) 0)
      (LibTlatUpPow.pw K b (n + 1) :: (rts K a b n 0).map (K.mul a)) := by
    rw [LibEsymSymLBridge.rts_snoc K a b n 0]
    have h := perm_middle' (LibTlatUpPow.pw K b (n + 1 + 0)) [] ((rts K a b n 0).map (K.mul a))
    rw [app_nil'] at h
    exact List.Perm.symm h
  show hh K (rts K a b (n + 1) 0) (k + 1) = K.add _ (K.mul _ (hh K (rts K a b (n + 1) 0) k))
  rw [LibSymPerm.hh_perm K hp (k + 1), LibSymPerm.hh_perm K hp k]
  show K.add (hh K ((rts K a b n 0).map (K.mul a)) (k + 1)) _ = _
  rw [hh_map]
  rfl

theorem H_symm_succ (n : Nat) (ih : ∀ k, H K a b n k = H K a b k n) :
    ∀ k, H K a b (n + 1) k = H K a b k (n + 1)
  | 0 => by rw [H_base, H_zero]
  | k + 1 => by
    rw [H_rec1, H_rec2 K a b k n, ih (k + 1), H_symm_succ n ih k]
    lib_ring

/-- **h_k of the Sym^n roots is symmetric in n and k.** -/
theorem H_symm : ∀ n k : Nat, H K a b n k = H K a b k n
  | 0, k => by rw [H_base, H_zero]
  | n + 1, k => H_symm_succ K a b n (H_symm n) k

/-- **Hermite reciprocity (trace form): tr Sym^k(Sym^n) = tr Sym^n(Sym^k).** -/
theorem hermite (n k : Nat) :
    tr K (symk K (symk K [a, b] n) k) = tr K (symk K (symk K [a, b] k) n) := by
  rw [symk_std K, symk_std K, tr_symk, tr_symk]
  exact H_symm K a b n k
end

end LibEsymHermite

#print axioms LibEsymHermite.hh_map
#print axioms LibEsymHermite.H_zero
#print axioms LibEsymHermite.H_base
#print axioms LibEsymHermite.H_rec1
#print axioms LibEsymHermite.H_rec2
#print axioms LibEsymHermite.H_symm_succ
#print axioms LibEsymHermite.H_symm
#print axioms LibEsymHermite.hermite
