/-
  bsd/HeckeInert.lean — T39 goal BB-1q-5b-5b-4 (the Hecke coefficient at an inert prime): a square is 0 or 1 modulo 4
  (sq4), so a sum of two squares is never 3 modulo 4 (two_sq_ne); hence no Gaussian integer has norm 4q + 3
  (no_norm), the filtered box of bsd/HeckeCoef at n = 4q + 3 is empty, and
      hc (4q + 3) = 0                                                             (hc_inert)
  so at every prime p = 3 (mod 4) the Hecke coefficient of y^2 = x^3 - x vanishes, matching a_p(E32) = 0
  (bsd/BB1c.ap32_inert).
    sq4          a * a = 4m or 4m + 1
    ne_three     4x + r /= 4q + 3 for r < 3
    two_sq_ne    a * a + b * b /= 4q + 3
    no_norm      normN u /= 4q + 3
    sum_empty    a list without members sums to 0
    hc_inert     the statement
  Lean 4 core plus bsd/HeckeCoef, bsd/TorsionImage. Proofs by hand.
-/
import bsd.HeckeCoef
import bsd.TorsionImage

namespace HeckeInert
open LibInt EulerMatch GaussEuclid GaussBox HeckeCoef

/-- **A square is 0 or 1 modulo 4.** -/
theorem sq4 (a : Nat) : ∃ m, a * a = 4 * m ∨ a * a = 4 * m + 1 := by
  obtain ⟨k, hk⟩ := TorsionImage.parity a
  cases hk with
  | inl e =>
    refine ⟨k * k, Or.inl ?_⟩
    rw [e]
    lib_nat
  | inr e =>
    refine ⟨k * k + k, Or.inr ?_⟩
    rw [e]
    lib_nat

/-- **4x + r is never 4q + 3 when r < 3.** -/
theorem ne_three (r : Nat) (hr : r < 3) : ∀ x q : Nat, 4 * x + r ≠ 4 * q + 3
  | 0, 0, h => by
    have h' : r = 3 := (show r = 4 * 0 + r by lib_nat).trans (h.trans (by lib_nat))
    rw [h'] at hr
    exact Nat.lt_irrefl 3 hr
  | 0, q + 1, h => by
    have h' : r = (4 * q + 4) + 3 := (show r = 4 * 0 + r by lib_nat).trans (h.trans (by lib_nat))
    have h3 : 3 ≤ r := by
      rw [h']
      exact Nat.le_add_left 3 (4 * q + 4)
    exact Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt h3 hr)
  | x + 1, 0, h => by
    have h' : (4 * x + r) + 4 = 3 := (show (4 * x + r) + 4 = 4 * (x + 1) + r by lib_nat).trans (h.trans (by lib_nat))
    have h4 : 4 ≤ 3 := by
      rw [← h']
      exact Nat.le_add_left 4 (4 * x + r)
    exact Nat.lt_irrefl 3 h4
  | x + 1, q + 1, h => by
    have h' : (4 * x + r) + 1 + 1 + 1 + 1 = (4 * q + 3) + 1 + 1 + 1 + 1 :=
      (show (4 * x + r) + 1 + 1 + 1 + 1 = 4 * (x + 1) + r by lib_nat).trans
        (h.trans (show 4 * (q + 1) + 3 = (4 * q + 3) + 1 + 1 + 1 + 1 by lib_nat))
    exact ne_three r hr x q (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h'))))

/-- **A sum of two squares is never 3 modulo 4.** -/
theorem two_sq_ne (a b q : Nat) : a * a + b * b ≠ 4 * q + 3 := by
  obtain ⟨m, hm⟩ := sq4 a
  obtain ⟨n, hn⟩ := sq4 b
  cases hm with
  | inl ea =>
    cases hn with
    | inl eb =>
      rw [ea, eb, show 4 * m + 4 * n = 4 * (m + n) + 0 by lib_nat]
      exact ne_three 0 (Nat.zero_lt_succ 2) (m + n) q
    | inr eb =>
      rw [ea, eb, show 4 * m + (4 * n + 1) = 4 * (m + n) + 1 by lib_nat]
      exact ne_three 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (m + n) q
  | inr ea =>
    cases hn with
    | inl eb =>
      rw [ea, eb, show 4 * m + 1 + 4 * n = 4 * (m + n) + 1 by lib_nat]
      exact ne_three 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (m + n) q
    | inr eb =>
      rw [ea, eb, show 4 * m + 1 + (4 * n + 1) = 4 * (m + n) + 2 by lib_nat]
      exact ne_three 2 (Nat.lt_succ_self 2) (m + n) q

/-- **No Gaussian integer has norm 4q + 3.** -/
theorem no_norm (q : Nat) (u : Int × Int) : normN u ≠ 4 * q + 3 :=
  two_sq_ne (absN u.1) (absN u.2) q

/-- A list without members sums to 0. -/
theorem sum_empty : ∀ l : List (Int × Int), (∀ x, ¬ (x ∈ l)) → gsumL l = (0, 0)
  | [], _ => rfl
  | x :: _, h => absurd (List.Mem.head _) (h x)

/-- **At n = 4q + 3 the Hecke coefficient vanishes.** -/
theorem hc_inert (q : Nat) : hc (4 * q + 3) = (0, 0) :=
  sum_empty (primL (4 * q + 3)) (fun x hx => no_norm q x ((mem_primL (4 * q + 3) x).1 hx).1)

end HeckeInert

#print axioms HeckeInert.sq4
#print axioms HeckeInert.ne_three
#print axioms HeckeInert.two_sq_ne
#print axioms HeckeInert.no_norm
#print axioms HeckeInert.sum_empty
#print axioms HeckeInert.hc_inert
