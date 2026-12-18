/-
  lib/EsymCGAdams.lean — T46 shared library: Adams operations and symmetric functions of the
  Clebsch–Gordan decomposition Sym^(m+n) ⊗ Sym^n = ⊕_t det^t Sym^(m+2(n−t)) (lib/EsymCGAll.cgl).
    pj_perm       p_j is invariant under permutations
    pj_cg         p_j(Sym^(m+n) ⊗ Sym^n) = p_j(cgl m n)
    pj_cgl_succ   p_j(cgl m (n+1)) = p_j(Sym^(m+2n+2)) + (ab)^j p_j(cgl m n)
    pj_cg_mul     p_j(Sym^(m+n)) p_j(Sym^n) = p_j(cgl m n)
    esym_cgl_succ e_k(cgl m (n+1)) = Σ_(i+l=k) e_i(Sym^(m+2n+2)) (ab)^l e_l(cgl m n)
    hh_cg, hh_cgl_succ  the same for h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams3
import lib.EsymCGAll

namespace LibEsymCGAdams
open DetChain LibRing LibNewton LibHDual LibEsymProdL LibEsymSymPowH LibEsymAltKChar LibTlatSymEsym LibEsymCGAll
  LibEsymAdams

section
variable {V : Type} (K : CRing V)

theorem pj_perm {L L' : List V} (h : List.Perm L L') (j : Nat) : pj K L j = pj K L' j :=
  LibEsymSymPowTr.tr_perm K (LibEsymPermCG.perm_map' _ h)

variable (al be : V)

theorem pj_cg (m n j : Nat) :
    pj K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) j = pj K (cgl K al be m n) j :=
  pj_perm K (cg_perm K al be n m) j

theorem pj_cgl_succ (m n j : Nat) :
    pj K (cgl K al be m (n + 1)) j
      = K.add (pj K (rts K al be (m + n + n + 2) 0) j) (K.mul (LibTlatUpPow.pw K (K.mul al be) j) (pj K (cgl K al be m n) j)) := by
  show pj K (rts K al be (m + n + n + 2) 0 ++ (cgl K al be m n).map (K.mul (K.mul al be))) j = _
  rw [pj_app, LibEsymAdams3.pj_scale]

/-- **Clebsch–Gordan for the Adams operations.** -/
theorem pj_cg_mul (m n j : Nat) :
    K.mul (pj K (rts K al be (m + n) 0) j) (pj K (rts K al be n 0) j) = pj K (cgl K al be m n) j := by
  rw [← pj_prod, pj_cg]

theorem esym_cgl_succ (m n k : Nat) :
    esym K (cgl K al be m (n + 1)) k
      = cv K (esym K (rts K al be (m + n + n + 2) 0))
          (fun l => K.mul (LibTlatUpPow.pw K (K.mul al be) l) (esym K (cgl K al be m n) l)) k := by
  show esym K (rts K al be (m + n + n + 2) 0 ++ (cgl K al be m n).map (K.mul (K.mul al be))) k = _
  rw [LibEsymApp.esym_app]
  exact cv_ext K k _ _ _ _ (fun _ => rfl) (fun l => LibTlatSymScale.esym_map_scale K _ _ l)

theorem hh_cg (m n k : Nat) :
    hh K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) k = hh K (cgl K al be m n) k :=
  LibSymPerm.hh_perm K (cg_perm K al be n m) k

theorem hh_cgl_succ (m n k : Nat) :
    hh K (cgl K al be m (n + 1)) k
      = cv K (hh K (rts K al be (m + n + n + 2) 0))
          (fun l => K.mul (LibTlatUpPow.pw K (K.mul al be) l) (hh K (cgl K al be m n) l)) k := by
  show hh K (rts K al be (m + n + n + 2) 0 ++ (cgl K al be m n).map (K.mul (K.mul al be))) k = _
  rw [LibEsymSymPowTr.hh_app]
  exact cv_ext K k _ _ _ _ (fun _ => rfl) (fun l => LibEsymHermite.hh_map K _ _ l)
end

end LibEsymCGAdams

#print axioms LibEsymCGAdams.pj_perm
#print axioms LibEsymCGAdams.pj_cg
#print axioms LibEsymCGAdams.pj_cgl_succ
#print axioms LibEsymCGAdams.pj_cg_mul
#print axioms LibEsymCGAdams.esym_cgl_succ
#print axioms LibEsymCGAdams.hh_cg
#print axioms LibEsymCGAdams.hh_cgl_succ
