/-
  lib/EsymCGPr.lean — T46 shared library: the product of all roots is invariant under permutation, so the
  functional equation of Sym^(m+n) tensor Sym^n can be stated with its own product of roots; and the trace
  recursion of the Clebsch-Gordan list.
    pr_perm     l ~ l' ⇒ Π l = Π l'
    cg_pr       Π(Sym^(m+n) tensor Sym^n) = Π(cgl m n)
    cg_fe'      e_k(prodList, al ↔ be) Π(prodList) = ((al be)^(m+2n))^k e_r(prodList),  k + r = (m+n+1)(n+1)
    cgl_e1      e_1(cgl m (n+1)) = e_1(Sym^(m+2n+2)) + al be · e_1(cgl m n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCGFE

namespace LibEsymCGPr
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymCGAll

section
variable {V : Type} (K : CRing V)

theorem pr_perm {l l' : List V} (h : List.Perm l l') : LibNewtonLast.pr K l = LibNewtonLast.pr K l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => show K.mul x _ = K.mul x _; rw [ih]
  | swap x y l => show K.mul y (K.mul x _) = K.mul x (K.mul y _); lib_ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

variable (al be : V)

theorem cg_pr (n m : Nat) :
    LibNewtonLast.pr K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) = LibNewtonLast.pr K (cgl K al be m n) :=
  pr_perm K (cg_perm K al be n m)

/-- **Functional equation of Sym^(m+n) tensor Sym^n with its own product of roots.** -/
theorem cg_fe' (n m k r : Nat) (h : (m + n + 1) * (n + 1) = k + r) :
    K.mul (esym K (prodList K (rts K be al (m + n) 0) (rts K be al n 0)) k)
        (LibNewtonLast.pr K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (m + n + n)) k)
          (esym K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) r) := by
  rw [cg_pr K al be n m]
  exact LibEsymCGFE.cg_fe K al be n m k r h

/-- **Trace recursion of the Clebsch-Gordan list.** -/
theorem cgl_e1 (n m : Nat) :
    esym K (cgl K al be m (n + 1)) 1
      = K.add (esym K (rts K al be (m + n + n + 2) 0) 1) (K.mul (K.mul al be) (esym K (cgl K al be m n) 1)) := by
  show esym K (rts K al be (m + n + n + 2) 0 ++ (cgl K al be m n).map (K.mul (K.mul al be))) 1 = _
  rw [esym1_app, LibTlatSymScale.esym_map_scale K (K.mul al be) (cgl K al be m n) 1,
    show LibTlatUpPow.pw K (K.mul al be) 1 = K.mul al be from by show K.mul K.one _ = _; lib_ring]
end

end LibEsymCGPr

#print axioms LibEsymCGPr.pr_perm
#print axioms LibEsymCGPr.cg_pr
#print axioms LibEsymCGPr.cg_fe'
#print axioms LibEsymCGPr.cgl_e1
