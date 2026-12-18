/-
  lib/EsymSymLBridge.lean — T46 shared library: bridge to window 1's local Sym^n data (lang/SymNLocal, lang/GLnLocal).
    pw_eq        Frobenius.pw = LibTlatUpPow.pw
    cf_pf        GLnLocal.cf l k (coefficient of Π(1 − x T)) = pf l k of lib/EsymLocalFac
    rts_snoc     rts (k+1) j = (rts k j) scaled by al ++ [be^(k+1+j)]
    symL_ee      SymNLocal.symL α β n and rts α β n 0 have the same e_k (every n)
    symL_pf      cf (symL α β n) k = pf (rts α β n 0) k, so SymNLocal.Q n k = pf (rts n 0) k
    cf_cg        the Satake polynomial of Sym^(m+n) tensor Sym^n (root list prodList) is pf of the Clebsch-Gordan list
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymLocalFac
import lang.SymNLocal

namespace LibEsymSymLBridge
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPieri LibEsymProdAlg LibEsymPermCG LibEsymCGAll
  LibEsymCGStep LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

theorem pw_eq (x : V) : ∀ k, Frobenius.pw K x k = LibTlatUpPow.pw K x k
  | 0 => rfl
  | k + 1 => by show K.mul (Frobenius.pw K x k) x = K.mul (LibTlatUpPow.pw K x k) x; rw [pw_eq x k]

/-- **window 1's Satake coefficients are the local-factor coefficients of lib/EsymLocalFac.** -/
theorem cf_pf : ∀ (l : List V) (k : Nat), GLnLocal.cf K l k = pf K l k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | a :: l, 0 => by
    show GLnLocal.cf K l 0 = esym K (K.mul (K.neg K.one) a :: l.map (K.mul (K.neg K.one))) 0
    rw [SymNLocal.cf_zero K l]; rfl
  | a :: l, k + 1 => by
    show K.add (GLnLocal.cf K l (k + 1)) (K.neg (K.mul a (GLnLocal.cf K l k)))
      = esym K (K.mul (K.neg K.one) a :: l.map (K.mul (K.neg K.one))) (k + 1)
    rw [esym_cons, cf_pf l (k + 1), cf_pf l k]
    show _ = K.add (pf K l (k + 1)) (K.mul (K.mul (K.neg K.one) a) (pf K l k))
    lib_ring

variable (al be : V)

theorem rts_snoc : ∀ k j : Nat,
    rts K al be (k + 1) j = (rts K al be k j).map (K.mul al) ++ [LibTlatUpPow.pw K be (k + 1 + j)]
  | 0, j => by
    show [K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j), LibTlatUpPow.pw K be (j + 1)]
      = [K.mul al (LibTlatUpPow.pw K be j), LibTlatUpPow.pw K be (0 + 1 + j)]
    rw [show 0 + 1 + j = j + 1 from by lib_nat,
      show K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j) = K.mul al (LibTlatUpPow.pw K be j) from by
        show K.mul (K.mul K.one al) _ = _; lib_ring]
  | k + 1, j => by
    show K.mul (LibTlatUpPow.pw K al (k + 2)) (LibTlatUpPow.pw K be j) :: rts K al be (k + 1) (j + 1)
      = K.mul al (K.mul (LibTlatUpPow.pw K al (k + 1)) (LibTlatUpPow.pw K be j))
        :: ((rts K al be k (j + 1)).map (K.mul al) ++ [LibTlatUpPow.pw K be (k + 1 + 1 + j)])
    rw [rts_snoc k (j + 1), show k + 1 + (j + 1) = k + 1 + 1 + j from by lib_nat,
      show K.mul (LibTlatUpPow.pw K al (k + 2)) (LibTlatUpPow.pw K be j)
        = K.mul al (K.mul (LibTlatUpPow.pw K al (k + 1)) (LibTlatUpPow.pw K be j)) from by
        show K.mul (K.mul (LibTlatUpPow.pw K al (k + 1)) al) _ = _; lib_ring]

/-- Sym^(n+2) roots: the two extreme roots and det times Sym^n. -/
theorem rts_two (n : Nat) : List.Perm (rts K al be (n + 2) 0)
    ([LibTlatUpPow.pw K al (n + 2), LibTlatUpPow.pw K be (n + 2)] ++ (rts K al be n 0).map (K.mul (K.mul al be))) := by
  rw [rts_succ_split K al be (n + 1), rts_snoc K al be n 0, map_app', ← map_mul_mul K,
    map_c K (show K.mul be al = K.mul al be from by lib_ring),
    show K.mul (LibTlatUpPow.pw K al (n + 1 + 1)) (LibTlatUpPow.pw K be 0) = LibTlatUpPow.pw K al (n + 2) from by
      show K.mul (LibTlatUpPow.pw K al (n + 2)) K.one = LibTlatUpPow.pw K al (n + 2); lib_ring]
  show List.Perm (LibTlatUpPow.pw K al (n + 2) :: ((rts K al be n 0).map (K.mul (K.mul al be))
      ++ [K.mul be (LibTlatUpPow.pw K be (n + 1 + 0))]))
    (LibTlatUpPow.pw K al (n + 2) :: LibTlatUpPow.pw K be (n + 2) :: (rts K al be n 0).map (K.mul (K.mul al be)))
  rw [show K.mul be (LibTlatUpPow.pw K be (n + 1 + 0)) = LibTlatUpPow.pw K be (n + 2) from by
    show K.mul be (LibTlatUpPow.pw K be (n + 1)) = K.mul (LibTlatUpPow.pw K be (n + 1)) be; lib_ring]
  refine List.Perm.cons _ ?_
  have h := perm_middle' (LibTlatUpPow.pw K be (n + 2)) [] ((rts K al be n 0).map (K.mul (K.mul al be)))
  exact List.Perm.symm (by rw [app_nil'] at h; exact h)

/-- **window 1's Sym^n Satake list and the root list rts have the same e_k.** -/
theorem symL_ee : ∀ n : Nat, ee K (SymNLocal.symL K al be n) (rts K al be n 0)
  | 0 => ee_refl K _
  | 1 => by
    show ee K [al, be] (rts K al be 1 0)
    rw [LibEsymSym2Std.rts1_val K al be]; exact ee_refl K _
  | n + 2 => by
    show ee K ([Frobenius.pw K al (n + 2), Frobenius.pw K be (n + 2)] ++ (SymNLocal.symL K al be n).map (K.mul (K.mul al be)))
      (rts K al be (n + 2) 0)
    rw [pw_eq K al, pw_eq K be]
    refine ee_trans K (ee_app_left K _ (LibEsymPlethClosed.ee_map K _ (symL_ee n))) ?_
    exact LibSymPerm.esym_perm K (List.Perm.symm (rts_two K al be n))

theorem symL_pf (n k : Nat) : GLnLocal.cf K (SymNLocal.symL K al be n) k = pf K (rts K al be n 0) k := by
  rw [cf_pf K]; exact pf_ee K (symL_ee K al be n) k

/-- **window 1's Q_n(t, d) is the local factor of the root list.** -/
theorem Q_pf (n k : Nat) : SymNLocal.Q K (K.add al be) (K.mul al be) n k = pf K (rts K al be n 0) k := by
  rw [← SymNLocal.symn_poly K al be n k]; exact symL_pf K al be n k

/-- **The Satake polynomial of Sym^(m+n) tensor Sym^n is the local factor of the Clebsch-Gordan list.** -/
theorem cf_cg (n m k : Nat) :
    GLnLocal.cf K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) k = pf K (cgl K al be m n) k := by
  rw [cf_pf K]; exact pf_cg K al be n m k
end

end LibEsymSymLBridge

#print axioms LibEsymSymLBridge.pw_eq
#print axioms LibEsymSymLBridge.cf_pf
#print axioms LibEsymSymLBridge.rts_snoc
#print axioms LibEsymSymLBridge.rts_two
#print axioms LibEsymSymLBridge.symL_ee
#print axioms LibEsymSymLBridge.symL_pf
#print axioms LibEsymSymLBridge.Q_pf
#print axioms LibEsymSymLBridge.cf_cg
