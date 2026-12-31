/-
  lib/SumCoeff.lean — T46 shared library, cycle 265: sum over a finite field = top coefficient.

  finite field data (LibFFSum), q = n + 2:
    pad p k          p ++ [0, …, 0] (k zeros),  ev unchanged
    sum_is_coeff     for all f: ∃ P, |P| = q, (∀ x, P(x) = f(x)) ∧ Σ_x f(x) = −[x^(q−1)] P
  (write f as a polynomial via FunPoly, pad with zeros to length q, then FFPoly.coeff_top.)
  Lean 4 core only, no axioms.
-/
import lib.FunPoly

namespace LibSumCoeff
open DetChain LibRing LibSum LibSemi LibPoly LibFFSum LibFFPoly LibDist LibLegSum

section
variable {R : Type} (K : CRing R)

def zs : Nat → List R
  | 0 => []
  | k + 1 => K.zero :: zs k

theorem ev_zs (x : R) : ∀ k, ev K (zs K k) x = K.zero
  | 0 => rfl
  | k + 1 => by show K.add K.zero (K.mul x (ev K (zs K k) x)) = K.zero; rw [ev_zs x k]; lib_ring

theorem ev_pad (x : R) (k : Nat) : ∀ p : List R, ev K (p ++ zs K k) x = ev K p x
  | [] => ev_zs K x k
  | c :: p => by show K.add c (K.mul x (ev K (p ++ zs K k) x)) = K.add c (K.mul x (ev K p x)); rw [ev_pad x k p]

theorem len_zs : ∀ k, (zs K k).length = k
  | 0 => rfl
  | k + 1 => by show (zs K k).length + 1 = k + 1; rw [len_zs k]
end

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- **Σ_x f(x) = −[x^(q−1)] P_f.** -/
theorem sum_is_coeff (f : R → R) :
    ∃ P : List R, P.length = n + 2 ∧ (∀ x, ev K P x = f x) ∧ sum (toSemi K) f els = K.neg (coeff K P (n + 1)) := by
  obtain ⟨P0, hl, hv⟩ := LibFunPoly.fun_poly K hK h10 els hd hall n hlen hfer f
  obtain ⟨k, hk⟩ := LibNatSub.le_ex hl
  let P := P0 ++ zs K k
  have hP : P.length = n + 2 := by
    show (P0 ++ zs K k).length = n + 2
    rw [LibEulerFF.len_app, len_zs, ← hk]
  have hvP : ∀ x, ev K P x = f x := fun x => by show ev K (P0 ++ zs K k) x = f x; rw [ev_pad, hv]
  refine ⟨P, hP, hvP, ?_⟩
  rw [← coeff_top K hK h10 els hd hall n hlen hfer hq P hP]
  exact sum_ext (toSemi K) _ _ (fun x => (hvP x).symm) els

end LibSumCoeff

#print axioms LibSumCoeff.ev_pad
#print axioms LibSumCoeff.sum_is_coeff

#print axioms LibSumCoeff.ev_zs
#print axioms LibSumCoeff.len_zs
