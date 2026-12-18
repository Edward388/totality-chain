/-
  lib/EsymSymKNewton.lean — T46 shared library: Newton's identity for the power-sum characters of symmetric powers,
    k · p_j(Sym^k L) = Σ_(i ≥ 1) p_(ij)(L) · p_j(Sym^(k−i) L)
  (lib/HNewton.h_newton for the list of j-th powers, transported by lib/EsymAltKPow.symk_hom).
    hh_pow        h_k(L^j) = p_j(Sym^k L)
    newton_symk   the identity above, in the form Dg (p_j ∘ Sym^·) k = cv (pp L^j) (p_j ∘ Sym^·) k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKNewton
import lib.HNewton

namespace LibEsymSymKNewton
open DetChain LibRing LibNewton LibHDual LibEsymSymPow LibEsymSymPowH LibEsymAltKChar LibHNewton

section
variable {V : Type} (K : CRing V)

theorem hh_pow (L : List V) (j k : Nat) : hh K (L.map (fun x => LibTlatUpPow.pw K x j)) k = pj K (symk K L k) j := by
  rw [← tr_symk, LibEsymAltKPow.symk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j)]
  rfl

/-- **Newton's identity for the characters of the symmetric powers.** -/
theorem newton_symk (L : List V) (j k : Nat) :
    Dg K (fun i => pj K (symk K L i) j) k
      = cv K (pp K (L.map (fun x => LibTlatUpPow.pw K x j))) (fun i => pj K (symk K L i) j) k := by
  have h := h_newton K (L.map (fun x => LibTlatUpPow.pw K x j)) k
  show K.mul (castN K k) (pj K (symk K L k) j) = _
  rw [← hh_pow]
  refine h.trans (cv_ext K k _ _ _ _ (fun _ => rfl) (fun i => hh_pow K L j i))
end

end LibEsymSymKNewton

#print axioms LibEsymSymKNewton.hh_pow
#print axioms LibEsymSymKNewton.newton_symk
