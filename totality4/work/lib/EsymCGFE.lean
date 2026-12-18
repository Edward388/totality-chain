/-
  lib/EsymCGFE.lean — T46 shared library: the Clebsch-Gordan list satisfies the functional equation with the
  constant det^(m+2n), block by block (Sym^(m+2n-2t) twisted by det^t is paired with constant det^(m+2n)).
    pw_two         c (c' x) style constant: (D (be al)) D^k = D^(k+2)
    cgl_paired     cgl al be m n and cgl be al m n are paired with constant (al be)^(m+n+n)
    cgl_pr_pair    Π(cgl al be m n) Π(cgl be al m n) = ((al be)^(m+n+n))^|cgl|
    cgl_fe         e_k(cgl be al) Π(cgl al be) = ((al be)^(m+n+n))^k e_r(cgl al be),  k + r = (m+n+1)(n+1)
    cg_fe          the same for the product list Sym^(m+n) tensor Sym^n (via the Clebsch-Gordan permutation)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCGComm
import lib.EsymProdFE

namespace LibEsymCGFE
open DetChain LibRing LibNewton LibEsymDual LibEsymProdL LibTlatSymEsym LibEsymCGAll LibEsymCGComm

section
variable {V : Type} (K : CRing V)
variable (al be : V)

theorem pw_two (k : Nat) : K.mul (K.mul (K.mul al be) (K.mul be al)) (LibTlatUpPow.pw K (K.mul al be) k)
    = LibTlatUpPow.pw K (K.mul al be) (k + 2) := by
  show _ = K.mul (K.mul (LibTlatUpPow.pw K (K.mul al be) k) (K.mul al be)) (K.mul al be)
  lib_ring

/-- **The Clebsch-Gordan list is paired with constant det^(m+2n).** -/
theorem cgl_paired : ∀ n m : Nat,
    paired K (LibTlatUpPow.pw K (K.mul al be) (m + n + n)) (cgl K al be m n) (cgl K be al m n)
  | 0, m => by
    have h := LibTlatSymFE.paired_rts K al be m 0
    exact h
  | n + 1, m => by
    have hA := LibTlatSymFE.paired_rts K al be (m + n + n + 2) 0
    have hB := LibEsymProdFE.paired_map K (K.mul (K.mul al be) (K.mul be al)) _ (K.mul al be) (K.mul be al) rfl
      (cgl K al be m n) (cgl K be al m n) (cgl_paired n m)
    rw [pw_two K al be] at hB
    rw [show m + (n + 1) + (n + 1) = m + n + n + 2 + 0 from by lib_nat]
    rw [show m + n + n + 2 = m + n + n + 2 + 0 from rfl] at hB
    exact LibEsymProdFE.paired_append K _ _ _ _ _ hA hB

theorem cgl_pr_pair (n m : Nat) :
    K.mul (LibNewtonLast.pr K (cgl K al be m n)) (LibNewtonLast.pr K (cgl K be al m n))
      = LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (m + n + n)) ((m + n + 1) * (n + 1)) := by
  rw [pr_paired K _ _ _ (cgl_paired K al be n m), cgl_len K al be n m]

/-- **Functional equation of the Clebsch-Gordan list.** -/
theorem cgl_fe (n m k r : Nat) (h : (m + n + 1) * (n + 1) = k + r) :
    K.mul (esym K (cgl K be al m n) k) (LibNewtonLast.pr K (cgl K al be m n))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (m + n + n)) k) (esym K (cgl K al be m n) r) :=
  esym_dual K _ k r _ _ (cgl_paired K al be n m) ((cgl_len K al be n m).trans h)

/-- **Functional equation of Sym^(m+n) tensor Sym^n, read off the Clebsch-Gordan list.** -/
theorem cg_fe (n m k r : Nat) (h : (m + n + 1) * (n + 1) = k + r) :
    K.mul (esym K (prodList K (rts K be al (m + n) 0) (rts K be al n 0)) k) (LibNewtonLast.pr K (cgl K al be m n))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (m + n + n)) k)
          (esym K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) r) := by
  rw [cg_all K be al n m k, cg_all K al be n m r]
  exact cgl_fe K al be n m k r h
end

end LibEsymCGFE

#print axioms LibEsymCGFE.pw_two
#print axioms LibEsymCGFE.cgl_paired
#print axioms LibEsymCGFE.cgl_pr_pair
#print axioms LibEsymCGFE.cgl_fe
#print axioms LibEsymCGFE.cg_fe
