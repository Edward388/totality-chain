/-
  lib/EsymAltKQBinEe.lean — T46 shared library: the q-binomial symmetry as an equality of all elementary symmetric
  sums of root lists (over a ring where 1, 2, 3, ... are invertible):
    Lambda^(k+1) Sym^(n+k) [a, b]  and  (ab)^tri(k) · Sym^(k+1) Sym^n [a, b]  have the same e_t for every t,
  i.e. Lambda^(k+1) Sym^(n+k) = det^(k(k+1)/2) ⊗ Sym^(k+1) Sym^n as GL2 representations (on characters).
    pw_same      LibRing.pw = LibTlatUpPow.pw
    psum_tr      p_i(L) = tr of the entrywise i-th powers
    map_pw_mul   entrywise i-th powers of c · M are c^i times those of M
    ee_qbin      the equality of all e_t (from lib/EsymAltKPow.pj_qbin and lib/EsymPsumEe.esym_of_psum)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKPow
import lib.EsymPsumEe

namespace LibEsymAltKQBinEe
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSymPow LibEsymSymPowH LibEsymAltK LibEsymSymDet

section
variable {V : Type} (K : CRing V)

theorem pw_same (x : V) : ∀ n : Nat, LibRing.pw K x n = LibTlatUpPow.pw K x n
  | 0 => rfl
  | n + 1 => by
    show K.mul (LibRing.pw K x n) x = K.mul (LibTlatUpPow.pw K x n) x
    rw [pw_same x n]

theorem psum_tr (i : Nat) : ∀ L : List V, psum K L i = tr K (L.map (fun x => LibTlatUpPow.pw K x i))
  | [] => rfl
  | x :: L => by
    show K.add (LibRing.pw K x i) (psum K L i) = K.add (LibTlatUpPow.pw K x i) (tr K (L.map (fun x => LibTlatUpPow.pw K x i)))
    rw [pw_same, psum_tr i L]

theorem map_pw_mul (c : V) (i : Nat) : ∀ M : List V,
    (M.map (K.mul c)).map (fun x => LibTlatUpPow.pw K x i)
      = (M.map (fun x => LibTlatUpPow.pw K x i)).map (K.mul (LibTlatUpPow.pw K c i))
  | [] => rfl
  | x :: M => by
    show LibTlatUpPow.pw K (K.mul c x) i :: (M.map (K.mul c)).map (fun x => LibTlatUpPow.pw K x i)
      = K.mul (LibTlatUpPow.pw K c i) (LibTlatUpPow.pw K x i)
        :: (M.map (fun x => LibTlatUpPow.pw K x i)).map (K.mul (LibTlatUpPow.pw K c i))
    rw [map_pw_mul c i M, pw_mul]

/-- **Lambda^(k+1) Sym^(n+k) and det^tri(k) · Sym^(k+1) Sym^n have the same elementary symmetric sums.** -/
theorem ee_qbin (hinv : ∀ k : Nat, ∃ u : V, K.mul (castN K (k + 1)) u = K.one) (a b : V) (n k : Nat) :
    ∀ t, esym K (altk K (rts K a b (n + k) 0) (k + 1)) t
      = esym K ((symk K (rts K a b n 0) (k + 1)).map (K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)))) t := by
  refine LibEsymPsumEe.esym_of_psum K _ _ hinv (fun i => ?_)
  rw [psum_tr, psum_tr, map_pw_mul, tr_map, LibEsymAltKPow.pj_qbin]
end

end LibEsymAltKQBinEe

#print axioms LibEsymAltKQBinEe.pw_same
#print axioms LibEsymAltKQBinEe.psum_tr
#print axioms LibEsymAltKQBinEe.map_pw_mul
#print axioms LibEsymAltKQBinEe.ee_qbin
