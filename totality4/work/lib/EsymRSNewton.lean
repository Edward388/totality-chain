/-
  lib/EsymRSNewton.lean — T46 shared library: Newton's identities for Rankin–Selberg root lists A ⊗ B.
    psum_pj      psum L i = p_i(L)
    pp_prod      pp (A ⊗ B) i = pp A i · pp B i
    pp_app       pp (A ⊕ B) i = pp A i + pp B i
    pp_twist     pp (A ⊗ [y]) i = y^i · pp A i
    rs_newton_h  k h_k(A ⊗ B) = Σ_(i ≥ 1) p_i(A) p_i(B) h_(k−i)(A ⊗ B)
    rs_newton_e  k (−1)^k e_k(A ⊗ B) = −Σ_(i ≥ 1) p_i(A) p_i(B) (−1)^(k−i) e_(k−i)(A ⊗ B)
    h1_prod      h_1(A ⊗ B) = p_1(A) p_1(B)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams
import lib.HNewton
import lib.EsymAltKQBinEe

namespace LibEsymRSNewton
open DetChain LibRing LibNewton LibHDual LibEsymProdL LibEsymSymPowH LibEsymAltKChar LibEsymAdams LibHNewton

section
variable {V : Type} (K : CRing V)

theorem psum_pj (L : List V) (i : Nat) : psum K L i = pj K L i := LibEsymAltKQBinEe.psum_tr K i L

/-- The power-sum sequence pp L of lib/HNewton, as a product, for A ⊗ B. -/
def ppm (A B : List V) : Nat → V
  | 0 => K.zero
  | i + 1 => K.mul (pj K A (i + 1)) (pj K B (i + 1))

theorem pp_prod (A B : List V) : ∀ i, pp K (prodList K A B) i = ppm K A B i
  | 0 => rfl
  | i + 1 => (psum_pj K _ (i + 1)).trans (pj_prod K A B (i + 1))

theorem pp_app (A B : List V) : ∀ i, pp K (A ++ B) i = K.add (pp K A i) (pp K B i)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | i + 1 => by
    show psum K (A ++ B) (i + 1) = K.add (psum K A (i + 1)) (psum K B (i + 1))
    rw [psum_pj, psum_pj, psum_pj, pj_app]

theorem pp_twist (y : V) (A : List V) : ∀ i,
    pp K (prodList K A [y]) i = K.mul (LibTlatUpPow.pw K y i) (pp K A i)
  | 0 => by show K.zero = K.mul _ K.zero; lib_ring
  | i + 1 => by
    show psum K (prodList K A [y]) (i + 1) = K.mul _ (psum K A (i + 1))
    rw [psum_pj, psum_pj, pj_prod]
    show K.mul (pj K A (i + 1)) (K.add (LibTlatUpPow.pw K y (i + 1)) K.zero) = _
    lib_ring

/-- **Rankin–Selberg Newton identity for h.** -/
theorem rs_newton_h (A B : List V) (k : Nat) :
    Dg K (hh K (prodList K A B)) k = cv K (ppm K A B) (hh K (prodList K A B)) k :=
  (h_newton K (prodList K A B) k).trans (cv_ext K k _ _ _ _ (pp_prod K A B) (fun _ => rfl))

/-- **Rankin–Selberg Newton identity for e (signed).** -/
theorem rs_newton_e (A B : List V) (k : Nat) :
    Dg K (esg K (prodList K A B)) k = K.neg (cv K (ppm K A B) (esg K (prodList K A B)) k) := by
  rw [esg_newton, cv_ext K k _ _ _ _ (pp_prod K A B) (fun _ => rfl)]

theorem h1_prod (A B : List V) : hh K (prodList K A B) 1 = K.mul (pj K A 1) (pj K B 1) := by
  have e : K.mul (castN K 1) (hh K (prodList K A B) 1) = K.add (K.mul K.zero (hh K (prodList K A B) 1))
      (K.mul (ppm K A B 1) (hh K (prodList K A B) 0)) := rs_newton_h K A B 1
  rw [hh_zero] at e
  have e2 : hh K (prodList K A B) 1 = K.add (K.mul K.zero (hh K (prodList K A B) 1)) (K.mul (ppm K A B 1) K.one) := by
    rw [← e]; show _ = K.mul (K.add K.one K.zero) (hh K (prodList K A B) 1); lib_ring
  rw [e2]; show K.add (K.mul K.zero _) (K.mul (K.mul (pj K A 1) (pj K B 1)) K.one) = _; lib_ring
end

end LibEsymRSNewton

#print axioms LibEsymRSNewton.psum_pj
#print axioms LibEsymRSNewton.pp_prod
#print axioms LibEsymRSNewton.pp_app
#print axioms LibEsymRSNewton.pp_twist
#print axioms LibEsymRSNewton.rs_newton_h
#print axioms LibEsymRSNewton.rs_newton_e
#print axioms LibEsymRSNewton.h1_prod
