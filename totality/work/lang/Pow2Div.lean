/-
  lang/Pow2Div — divisors of a power of two (LGL P2d-0, T4, Tr23e-3: irreducible polynomials of degree 2^m over
  𝔽_ℓ). For natural numbers,
      d q = 2^(m+1)  ⇒  d = 2^(m+1)  or  2^m = d q′ for some q′,                                  (pow2_dvd)
  i.e. a divisor of 2^(m+1) that does not divide 2^m is 2^(m+1). Parity of q and d (parity, odd_ne_even, split2),
  halving (half), and induction on m.
    parity, odd_ne_even, half, add_zero_r, one_prod, split2, pow2_dvd
  Lean 4 core plus lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lib.Semi

namespace Pow2Div

theorem parity : ∀ n : Nat, Exists fun k => n = 2 * k ∨ n = 2 * k + 1
  | 0 => Exists.intro 0 (Or.inl rfl)
  | n + 1 =>
    match parity n with
    | ⟨k, Or.inl h⟩ => Exists.intro k (Or.inr (congrArg Nat.succ h))
    | ⟨k, Or.inr h⟩ => Exists.intro (k + 1) (Or.inl (by rw [h]; lib_nat))

theorem odd_ne_even : ∀ (b a : Nat), 2 * a + 1 = 2 * b → False
  | 0, _, h => Nat.noConfusion h
  | b + 1, a, h => by
    have h0 : 2 * a + 1 = 2 * b + 1 + 1 := h.trans (by lib_nat)
    have h1 : 2 * a = 2 * b + 1 := Nat.succ.inj h0
    cases a with
    | zero => exact Nat.noConfusion h1
    | succ a =>
      have h2 : 2 * a + 1 + 1 = 2 * b + 1 := (by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans h1
      exact odd_ne_even b a (Nat.succ.inj h2)

theorem half : ∀ (a b : Nat), 2 * a = 2 * b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => Nat.noConfusion ((h.symm.trans (by lib_nat : 2 * 0 = 0)).symm.trans (by lib_nat : 2 * (b + 1) = 2 * b + 1 + 1))
  | a + 1, 0, h => Nat.noConfusion ((by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans (h.trans (by lib_nat : 2 * 0 = 0)))
  | a + 1, b + 1, h => by
    have h1 : 2 * a + 1 + 1 = 2 * b + 1 + 1 := (by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans (h.trans (by lib_nat))
    rw [half a b (Nat.succ.inj (Nat.succ.inj h1))]

theorem add_zero_r : ∀ (a b : Nat), a + b = 0 → b = 0
  | _, 0, _ => rfl
  | _, _ + 1, h => Nat.noConfusion h

theorem one_prod (e k : Nat) (h : e * (2 * k + 1) = 1) : e = 1 := by
  cases e with
  | zero =>
    have h0 : 0 * (2 * k + 1) = 0 := by lib_nat
    exact Nat.noConfusion (h0.symm.trans h)
  | succ e =>
    have h1 : e * (2 * k + 1) + 2 * k + 1 = 0 + 1 := (by lib_nat : e * (2 * k + 1) + 2 * k + 1 = (e + 1) * (2 * k + 1)).trans h
    have h2 : e * (2 * k + 1) + 2 * k = 0 := Nat.succ.inj h1
    have hk : k = 0 := half k 0 ((add_zero_r _ _ h2).trans (by lib_nat))
    rw [hk] at h2
    have he : e = 0 := (by lib_nat : e = e * (2 * 0 + 1) + 2 * 0).trans h2
    exact congrArg Nat.succ he

/-- d q = 2 P: d divides P, or d = 2 e with e (2k + 1) = P. -/
theorem split2 (d q P : Nat) (h2 : d * q = 2 * P) :
    (Exists fun q' => P = d * q') ∨ Exists fun e => Exists fun k => d = 2 * e ∧ e * (2 * k + 1) = P := by
  obtain ⟨k, hk⟩ := parity q
  cases hk with
  | inl hq =>
    rw [hq] at h2
    exact Or.inl (Exists.intro k (half _ _ (h2.symm.trans (by lib_nat))))
  | inr hq =>
    rw [hq] at h2
    obtain ⟨e, he⟩ := parity d
    cases he with
    | inr hd =>
      rw [hd] at h2
      exact (odd_ne_even P (2 * e * k + e + k) ((by lib_nat : 2 * (2 * e * k + e + k) + 1 = (2 * e + 1) * (2 * k + 1)).trans h2)).elim
    | inl hd =>
      rw [hd] at h2
      exact Or.inr (Exists.intro e (Exists.intro k (And.intro hd
        (half _ _ ((by lib_nat : 2 * (e * (2 * k + 1)) = 2 * e * (2 * k + 1)).trans h2)))))

/-- **a divisor of 2^(m+1) is 2^(m+1) or divides 2^m.** -/
theorem pow2_dvd : ∀ (m d q : Nat), d * q = 2 ^ (m + 1) → d = 2 ^ (m + 1) ∨ Exists fun q' => 2 ^ m = d * q'
  | 0, d, q, h =>
    match split2 d q 1 h with
    | Or.inl h1 => Or.inr h1
    | Or.inr ⟨e, k, hd, h3⟩ => Or.inl (hd.trans (congrArg (fun x => 2 * x) (one_prod e k h3)))
  | m + 1, d, q, h =>
    match split2 d q (2 ^ (m + 1)) (h.trans (by show 2 ^ (m + 1) * 2 = 2 * 2 ^ (m + 1); lib_nat)) with
    | Or.inl h1 => Or.inr h1
    | Or.inr ⟨e, k, hd, h3⟩ =>
      match pow2_dvd m e (2 * k + 1) h3 with
      | Or.inl h4 => Or.inl (by
          rw [hd, h4]
          show 2 * 2 ^ (m + 1) = 2 ^ (m + 1) * 2
          lib_nat)
      | Or.inr ⟨q', hq'⟩ => Or.inr (Exists.intro q' (by
          rw [hd]
          show 2 ^ m * 2 = 2 * e * q'
          rw [hq']
          lib_nat))

end Pow2Div

#print axioms Pow2Div.parity
#print axioms Pow2Div.odd_ne_even
#print axioms Pow2Div.half
#print axioms Pow2Div.add_zero_r
#print axioms Pow2Div.one_prod
#print axioms Pow2Div.split2
#print axioms Pow2Div.pow2_dvd
