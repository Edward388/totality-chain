/-
  lang/ExactOneK — T49 (O3') (v3): **a product equal to P has exactly one factor divisible by P** when every
  1 − P·t is a unit (instead of P² = 0 in lang/ExactOne), so the count also holds in ℤ/p^n, n ≥ 2:
    exact_one_k    pr xs = P, P ≠ 0, P not a unit, (1 − P t) a unit for all t ⇒ cnt xs = 1
    others_unit    pr (x :: xs) = P with x flagged and cnt = 1 ⇒ pr xs is a unit and x = P·U, U a unit
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ExactOne

namespace ExactOneK

open FTAChain YMChain FiniteRecChain ExactOne

variable {R : Type} (K : DetChain.CRing R) (P : R) (d : R → Bool) (hP : ∀ x, d x = true → ∃ y, x = K.mul P y)
  (hU : ∀ x, d x = false → ∃ w, K.mul x w = K.one)

include hP hU in
/-- **exactly one factor is divisible by P** when the product is P and every 1 − P t is a unit. -/
theorem exact_one_k (hT : ∀ t, ∃ v, K.mul (K.add K.one (K.neg (K.mul P t))) v = K.one) (hP0 : P ≠ K.zero)
    (hPu : ∀ w, K.mul P w ≠ K.one) (xs : List R) (hx : pr K xs = P) : cnt d xs = 1 := by
  obtain ⟨w, hw⟩ := pr_form K P d hP xs
  match hc : cnt d xs with
  | 0 =>
    obtain ⟨u, hu⟩ := pr_unit K d hU xs hc
    rw [hx] at hu
    exact absurd hu (hPu u)
  | 1 => rfl
  | c + 2 =>
    rw [hc, hx] at hw
    have hpw : Frobenius.pw K P (c + 2) = K.mul (K.mul (Frobenius.pw K P c) P) P := rfl
    rw [hpw] at hw
    obtain ⟨v, hv⟩ := hT (K.mul (Frobenius.pw K P c) w)
    refine (hP0 ?_).elim
    generalize Frobenius.pw K P c = Q at hw hv
    have h1 : K.mul P (K.add K.one (K.neg (K.mul P (K.mul Q w)))) = K.zero := by
      calc K.mul P (K.add K.one (K.neg (K.mul P (K.mul Q w))))
          = K.add P (K.neg (K.mul (K.mul (K.mul Q P) P) w)) := by lib_ring
        _ = K.add P (K.neg P) := by rw [← hw]
        _ = K.zero := by lib_ring
    calc P = K.mul P K.one := by lib_ring
      _ = K.mul P (K.mul (K.add K.one (K.neg (K.mul P (K.mul Q w)))) v) := by rw [hv]
      _ = K.mul (K.mul P (K.add K.one (K.neg (K.mul P (K.mul Q w))))) v := by lib_ring
      _ = K.mul K.zero v := by rw [h1]
      _ = K.zero := by lib_ring

include hU in
/-- **the flagged factor is P times a unit** when it is the only flagged one. -/
theorem others_unit (x : R) (xs : List R) (hx : pr K (x :: xs) = P) (hd : d x = true)
    (hc : cnt d (x :: xs) = 1) : ∃ U w, x = K.mul P U ∧ K.mul U w = K.one := by
  have h0 : cnt d xs = 0 := by
    have h' : (if d x = true then 1 else 0) + cnt d xs = 1 := hc
    rw [hd, ite_pos' _ _ rfl] at h'
    exact Nat.succ.inj ((show cnt d xs + 1 = 1 + cnt d xs by lib_nat).trans h')
  obtain ⟨w, hw⟩ := pr_unit K d hU xs h0
  have hx' : K.mul x (pr K xs) = P := hx
  refine ⟨w, pr K xs, ?_, ?_⟩
  · calc x = K.mul (K.mul x (pr K xs)) w := by rw [show K.mul (K.mul x (pr K xs)) w = K.mul x (K.mul (pr K xs) w) by lib_ring, hw]; lib_ring
      _ = K.mul P w := by rw [hx']
  · rw [show K.mul w (pr K xs) = K.mul (pr K xs) w by lib_ring]
    exact hw

end ExactOneK

#print axioms ExactOneK.exact_one_k
#print axioms ExactOneK.others_unit
