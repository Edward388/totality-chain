/-
  lib/EsymSymPowQ.lean — T46 shared library: Sym^n of the Satake pair in window 1's Satake form.
    cf_symk_std   GLnLocal.cf (Sym^n [α, β]) k = SymNLocal.Q (α + β) (αβ) n k
    cf_symk_perm  GLnLocal.cf is the same for permuted root lists, so Sym^n [β, α] gives the same Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymLPerm
import lib.EsymSymPowPerm

namespace LibEsymSymPowQ
open DetChain LibRing LibEsymSymPow LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

theorem cf_perm {L L' : List V} (h : List.Perm L L') (k : Nat) : GLnLocal.cf K L k = GLnLocal.cf K L' k := by
  rw [LibEsymSymLBridge.cf_pf K, LibEsymSymLBridge.cf_pf K]
  exact pf_ee K (LibSymPerm.esym_perm K h) k

variable (al be : V)

/-- **The Satake coefficients of Sym^n [α, β] are window 1's Q_n(α + β, αβ).** -/
theorem cf_symk_std (n k : Nat) :
    GLnLocal.cf K (symk K [al, be] n) k = SymNLocal.Q K (K.add al be) (K.mul al be) n k := by
  rw [symk_std K, LibEsymSymLBridge.cf_pf K, LibEsymSymLBridge.Q_pf K]

theorem cf_symk_swap (n k : Nat) :
    GLnLocal.cf K (symk K [be, al] n) k = SymNLocal.Q K (K.add al be) (K.mul al be) n k := by
  rw [cf_perm K (LibEsymSymPowPerm.symk_perm K (List.Perm.swap al be []) n), cf_symk_std]
end

end LibEsymSymPowQ

#print axioms LibEsymSymPowQ.cf_perm
#print axioms LibEsymSymPowQ.cf_symk_std
#print axioms LibEsymSymPowQ.cf_symk_swap
