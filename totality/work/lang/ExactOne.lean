/-
  lang/ExactOne — T49 (general primary α, step (O1')): **a product equal to P with P² = 0 has exactly one factor
  divisible by P**. Abstract form over any commutative ring R with P·P = 0, P ≠ 0 and P not a unit, for a list of
  factors each flagged (d x = true ⇒ x ∈ P·R, d x = false ⇒ x a unit):
    pr, cnt          product and number of flagged factors
    pr_form          pr xs = P^(cnt xs)·w
    pr_unit          cnt xs = 0 ⇒ pr xs is a unit
    exact_one        pr xs = P ⇒ cnt xs = 1
  Use: R = ℤ/p², P = p, xs = (ι_c(α))_c with Π_c ι_c(α) = ι(N(α)) = p — exactly one P_c divides α, once
  (test: work/data/t49/normp_test.py).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.SymProdW

namespace ExactOne

open FTAChain YMChain FiniteRecChain

variable {R : Type} (K : DetChain.CRing R)

def pr : List R → R
  | [] => K.one
  | x :: xs => K.mul x (pr xs)

def cnt (d : R → Bool) : List R → Nat
  | [] => 0
  | x :: xs => (if d x = true then 1 else 0) + cnt d xs

variable (P : R) (d : R → Bool) (hP : ∀ x, d x = true → ∃ y, x = K.mul P y)
  (hU : ∀ x, d x = false → ∃ w, K.mul x w = K.one)

include hP in
theorem pr_form : ∀ xs : List R, ∃ w, pr K xs = K.mul (Frobenius.pw K P (cnt d xs)) w
  | [] => ⟨K.one, by show K.one = K.mul (Frobenius.pw K P 0) K.one; show K.one = K.mul K.one K.one; lib_ring⟩
  | x :: xs => by
    obtain ⟨w, hw⟩ := pr_form xs
    show ∃ w', K.mul x (pr K xs) = K.mul (Frobenius.pw K P ((if d x = true then 1 else 0) + cnt d xs)) w'
    rw [hw]
    cases hx : d x with
    | true =>
      obtain ⟨y, hy⟩ := hP x hx
      refine ⟨K.mul y w, ?_⟩
      have e : 1 + cnt d xs = cnt d xs + 1 := by lib_nat
      rw [ite_pos' _ _ rfl, e, SymProdW.pw_add, hy]
      show K.mul (K.mul P y) (K.mul (Frobenius.pw K P (cnt d xs)) w)
        = K.mul (K.mul (Frobenius.pw K P (cnt d xs)) (K.mul K.one P)) (K.mul y w)
      lib_ring
    | false =>
      refine ⟨K.mul x w, ?_⟩
      have e : 0 + cnt d xs = cnt d xs := by lib_nat
      rw [ite_neg' _ _ (fun h => Bool.noConfusion h), e]
      lib_ring

include hU in
theorem pr_unit : ∀ xs : List R, cnt d xs = 0 → ∃ w, K.mul (pr K xs) w = K.one
  | [], _ => ⟨K.one, by show K.mul K.one K.one = K.one; lib_ring⟩
  | x :: xs, h => by
    cases hx : d x with
    | true =>
      have h' : (if d x = true then 1 else 0) + cnt d xs = 0 := h
      rw [hx, ite_pos' _ _ rfl] at h'
      have e : cnt d xs + 1 = 0 := (show cnt d xs + 1 = 1 + cnt d xs by lib_nat).trans h'
      exact Nat.noConfusion e
    | false =>
      have h' : (if d x = true then 1 else 0) + cnt d xs = 0 := h
      have e : 0 + cnt d xs = cnt d xs := by lib_nat
      rw [hx, ite_neg' _ _ (fun h => Bool.noConfusion h), e] at h'
      obtain ⟨w, hw⟩ := pr_unit xs h'
      obtain ⟨u, hu⟩ := hU x hx
      refine ⟨K.mul w u, ?_⟩
      show K.mul (K.mul x (pr K xs)) (K.mul w u) = K.one
      calc K.mul (K.mul x (pr K xs)) (K.mul w u) = K.mul (K.mul (pr K xs) w) (K.mul x u) := by lib_ring
        _ = K.one := by rw [hw, hu]; lib_ring

include hP hU in
/-- **exactly one factor is divisible by P** when the product is P, P² = 0, P ≠ 0, P not a unit. -/
theorem exact_one (hPP : K.mul P P = K.zero) (hP0 : P ≠ K.zero) (hPu : ∀ w, K.mul P w ≠ K.one)
    (xs : List R) (hx : pr K xs = P) : cnt d xs = 1 := by
  obtain ⟨w, hw⟩ := pr_form K P d hP xs
  match hc : cnt d xs with
  | 0 =>
    obtain ⟨u, hu⟩ := pr_unit K d hU xs hc
    rw [hx] at hu
    exact absurd hu (hPu u)
  | 1 => rfl
  | c + 2 =>
    rw [hc] at hw
    have h0 : Frobenius.pw K P (c + 2) = K.zero := by
      show K.mul (K.mul (Frobenius.pw K P c) P) P = K.zero
      rw [K.mul_assoc, hPP]; lib_ring
    rw [h0, hx] at hw
    exact (hP0 (hw.trans (show K.mul K.zero w = K.zero by lib_ring))).elim

end ExactOne

#print axioms ExactOne.pr_form
#print axioms ExactOne.pr_unit
#print axioms ExactOne.exact_one
