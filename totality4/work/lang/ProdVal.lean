/-
  lang/ProdVal — T49 (O3') (v3), abstract: **the valuation of a product of powers is the sum over the factors
  divisible by P**. Entries (x, n, f): f = true ⇒ x = P·U with U a unit, f = false ⇒ x a unit. Then
    pv        Π x^n = P^(Σ_(f = true) n) · U for a unit U
  With exactly one flagged factor (lang/NormEval, ExactOne) the valuation of φ_(z^c)(σ_(−1)B) is that factor's exponent.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ValArith
import lang.FinChoice

namespace ProdVal

open Frobenius

variable {R : Type} (K : DetChain.CRing R) (P : R)

def prd : List (R × Nat × Bool) → R
  | [] => K.one
  | e :: es => K.mul (pw K e.1 e.2.1) (prd es)

def fexp : List (R × Nat × Bool) → Nat
  | [] => 0
  | e :: es => (if e.2.2 = true then e.2.1 else 0) + fexp es

def Ok : List (R × Nat × Bool) → Prop
  | [] => True
  | e :: es => (e.2.2 = true → ∃ U w, e.1 = K.mul P U ∧ K.mul U w = K.one) ∧
      (e.2.2 = false → ∃ w, K.mul e.1 w = K.one) ∧ Ok es

theorem unit_pw (x w : R) (h : K.mul x w = K.one) : ∀ n, K.mul (pw K x n) (pw K w n) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | n + 1 => by
    show K.mul (K.mul (pw K x n) x) (K.mul (pw K w n) w) = K.one
    calc K.mul (K.mul (pw K x n) x) (K.mul (pw K w n) w) = K.mul (K.mul (pw K x n) (pw K w n)) (K.mul x w) := by
          lib_ring
      _ = K.one := by rw [unit_pw x w h n, h]; lib_ring

/-- **Π x^n = P^(flagged exponent sum) · unit**. -/
theorem pv : ∀ es, Ok K P es → ∃ U w, prd K es = K.mul (pw K P (fexp es)) U ∧ K.mul U w = K.one
  | [], _ => ⟨K.one, K.one, by show K.one = K.mul K.one K.one; lib_ring, by lib_ring⟩
  | e :: es, ⟨h1, h2, h3⟩ => by
    obtain ⟨U, w, hU, hw⟩ := pv es h3
    cases hf : e.2.2 with
    | true =>
      obtain ⟨V, v, hV, hv⟩ := h1 hf
      refine ⟨K.mul (pw K V e.2.1) U, K.mul (pw K v e.2.1) w, ?_, ?_⟩
      · show K.mul (pw K e.1 e.2.1) (prd K es) = K.mul (pw K P ((if e.2.2 = true then e.2.1 else 0) + fexp es)) _
        rw [hf, FinChoice.ite_t _ _ rfl, hU, hV, pw_mul, SymProdW.pw_add]
        generalize pw K P e.2.1 = A
        generalize pw K P (fexp es) = B
        lib_ring
      · calc K.mul (K.mul (pw K V e.2.1) U) (K.mul (pw K v e.2.1) w)
            = K.mul (K.mul (pw K V e.2.1) (pw K v e.2.1)) (K.mul U w) := by lib_ring
          _ = K.one := by rw [unit_pw K V v hv, hw]; lib_ring
    | false =>
      obtain ⟨v, hv⟩ := h2 hf
      refine ⟨K.mul (pw K e.1 e.2.1) U, K.mul (pw K v e.2.1) w, ?_, ?_⟩
      · show K.mul (pw K e.1 e.2.1) (prd K es) = K.mul (pw K P ((if e.2.2 = true then e.2.1 else 0) + fexp es)) _
        rw [hf, FinChoice.ite_f _ _ (fun h => Bool.noConfusion h), hU, show 0 + fexp es = fexp es by lib_nat]
        lib_ring
      · calc K.mul (K.mul (pw K e.1 e.2.1) U) (K.mul (pw K v e.2.1) w)
            = K.mul (K.mul (pw K e.1 e.2.1) (pw K v e.2.1)) (K.mul U w) := by lib_ring
          _ = K.one := by rw [unit_pw K e.1 v hv, hw]; lib_ring

end ProdVal

#print axioms ProdVal.unit_pw
#print axioms ProdVal.pv
