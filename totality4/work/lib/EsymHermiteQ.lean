/-
  lib/EsymHermiteQ.lean — T46 shared library: Hermite reciprocity in window 1's Satake form,
    GLnLocal.cf (Sym^k (SymNLocal.symL α β n)) = GLnLocal.cf (Sym^n (SymNLocal.symL α β k)),
  so the local factors of Sym^k ∘ Sym^n and Sym^n ∘ Sym^k agree at every unramified place.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymHermitePerm
import lib.EsymSymPowQ

namespace LibEsymHermiteQ
open DetChain LibEsymSymPow

section
variable {V : Type} (K : CRing V) (al be : V)

theorem symk_symL (n k : Nat) :
    List.Perm (symk K (SymNLocal.symL K al be n) k) (symk K (symk K [al, be] n) k) := by
  rw [symk_std K]
  exact LibEsymSymPowPerm.symk_perm K (LibEsymSymLPerm.symL_perm K al be n) k

/-- **Hermite reciprocity for window 1's Satake polynomials.** -/
theorem cf_hermite (n k i : Nat) :
    GLnLocal.cf K (symk K (SymNLocal.symL K al be n) k) i = GLnLocal.cf K (symk K (SymNLocal.symL K al be k) n) i :=
  LibEsymSymPowQ.cf_perm K (List.Perm.trans (symk_symL K al be n k)
    (List.Perm.trans (LibEsymHermitePerm.hermite_perm K al be n k) (List.Perm.symm (symk_symL K al be k n)))) i
end

end LibEsymHermiteQ

#print axioms LibEsymHermiteQ.symk_symL
#print axioms LibEsymHermiteQ.cf_hermite
