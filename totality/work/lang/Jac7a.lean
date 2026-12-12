/-
  lang/Jac7a — T48, cycle 732: integer and ℤ[√−2] lemmas for the end of the 256a Jacobsthal route.
    par        2S² + T² = 8p ⇒ S = 2a, T = 4b, a² + 2b² = p
    uniq_re    nrm π = p prime, a² + 2b² = p ⇒ a² = (Re π)²       (Sq2Prime8.factor3 at k = 1, units ±1)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Sq2Prime8
import lang.Sq2Unique

namespace Jac7a

open FTAChain DetChain LibInt Frobenius

theorem odd_sq_even (k t : Int) (h : (2 * k + 1) * (2 * k + 1) = 2 * t) : False :=
  GaussInt.int_odd_ne_even (2 * (k * k) + 2 * k) t (by rw [← h]; lib_int)

theorem kill (k : Nat) (W : Int) (h : Int.ofNat (k + 1) * W = 0) : W = 0 :=
  JacobiNorm.int_cancel W 0 k (by
    calc W * Int.ofNat (k + 1) = Int.ofNat (k + 1) * W := by lib_int
      _ = 0 := h
      _ = 0 * Int.ofNat (k + 1) := by lib_int)

theorem par (S T p : Int) (h : 2 * (S * S) + T * T = 8 * p) : ∃ a b : Int, S = 2 * a ∧ T = 4 * b ∧ a * a + 2 * (b * b) = p := by
  rcases GaussInt.int_even_odd T with ⟨t, ht⟩ | ⟨t, ht⟩
  · rcases GaussInt.int_even_odd S with ⟨a, ha⟩ | ⟨k, hk⟩
    · rcases GaussInt.int_even_odd t with ⟨b, hb⟩ | ⟨c, hc⟩
      · refine ⟨a, b, ha, by rw [ht, hb]; lib_int, ?_⟩
        have e : Int.ofNat (7 + 1) * (a * a + 2 * (b * b) + -p) = 0 := by
          rw [show Int.ofNat (7 + 1) * (a * a + 2 * (b * b) + -p) = 2 * (S * S) + T * T + -(8 * p) by rw [ha, ht, hb]; show (8 : Int) * _ = _; lib_int, h]; lib_int
        have e2 := kill 7 _ e
        calc a * a + 2 * (b * b) = (a * a + 2 * (b * b) + -p) + p := by lib_int
          _ = p := by rw [e2]; lib_int
      · exfalso
        -- 8a² + 4(2c+1)² = 8p ⇒ (2c+1)² = 2(p − a²)·... : (2c+1)² = 2(p − a² − ... ) impossible
        have e : Int.ofNat (3 + 1) * ((2 * c + 1) * (2 * c + 1) + -(2 * (p + -(a * a)))) = 0 := by
          rw [show Int.ofNat (3 + 1) * ((2 * c + 1) * (2 * c + 1) + -(2 * (p + -(a * a)))) = 2 * (S * S) + T * T + -(8 * p) by rw [ha, ht, hc]; show (4 : Int) * _ = _; lib_int, h]; lib_int
        have e2 := kill 3 _ e
        exact odd_sq_even c (p + -(a * a)) (by
          calc (2 * c + 1) * (2 * c + 1) = ((2 * c + 1) * (2 * c + 1) + -(2 * (p + -(a * a)))) + 2 * (p + -(a * a)) := by lib_int
            _ = _ := by rw [e2]; lib_int)
    · exfalso
      have e : Int.ofNat (1 + 1) * ((2 * k + 1) * (2 * k + 1) + -(2 * (2 * p + -(t * t)))) = 0 := by
        rw [show Int.ofNat (1 + 1) * ((2 * k + 1) * (2 * k + 1) + -(2 * (2 * p + -(t * t)))) = 2 * (S * S) + T * T + -(8 * p) by rw [hk, ht]; show (2 : Int) * _ = _; lib_int, h]; lib_int
      have e2 := kill 1 _ e
      exact odd_sq_even k (2 * p + -(t * t)) (by
        calc (2 * k + 1) * (2 * k + 1) = ((2 * k + 1) * (2 * k + 1) + -(2 * (2 * p + -(t * t)))) + 2 * (2 * p + -(t * t)) := by lib_int
          _ = _ := by rw [e2]; lib_int)
  · exfalso
    exact odd_sq_even t (4 * p + -(S * S)) (by rw [← ht, show 2 * (4 * p + -(S * S)) = 8 * p + -(2 * (S * S)) by lib_int, ← h]; lib_int)


theorem no_sum (x : Nat) (h : x + 1 + 1 = 1) : False := Nat.noConfusion (Nat.succ.inj h)

theorem pow1 (n : Nat) : n ^ 1 = n := by show 1 * n = n; lib_nat

theorem fst_neg (z : Int × Int) : ((Quad.quad LibInt.intR (-2)).neg z).1 = -z.1 := rfl

/-- **a² + 2b² = p ⇒ a² = (Re π)²** for π of prime norm p in ℤ[√−2]. -/
theorem uniq_re (P : Nat) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : Sq2Euclid.nrm π = P + 1 + 1)
    (a b : Int) (hab : a * a + 2 * (b * b) = Int.ofNat (P + 1 + 1)) : a * a = π.1 * π.1 := by
  have hα : Sq2Euclid.nrm (a, b) = (P + 1 + 1) ^ 1 := by
    rw [pow1]; exact Int.ofNat.inj (by rw [Sq2Euclid.nrm_cast]; exact hab)
  obtain ⟨u, j, l, hu, hjl, he⟩ := Sq2Prime8.factor3 P hp π hπ 1 (a, b) hα
  have hu' : u = (Quad.quad LibInt.intR (-2)).one ∨ u = (Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one := by
    rcases Sq2Unique.unit_pm u (Sq2Prime8.nrm_one_eq u hu) with e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; rfl)
  have ha : a = (a, b).1 := rfl
  match j, l, hjl with
  | 1, 0, _ =>
    have e2 : (a, b) = (Quad.quad LibInt.intR (-2)).mul u π := by rw [he]; show (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one π) (Quad.quad LibInt.intR (-2)).one) = _; lib_ring
    rcases hu' with eu | eu
    · rw [ha, e2, eu, show (Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one π = π by lib_ring]
    · rw [ha, e2, eu, show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one) π = (Quad.quad LibInt.intR (-2)).neg π by lib_ring, fst_neg]; lib_int
  | 0, 1, _ =>
    have e2 : (a, b) = (Quad.quad LibInt.intR (-2)).mul u (Sq2Euclid.cj π) := by rw [he]; show (Quad.quad LibInt.intR (-2)).mul u ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one ((Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one (Sq2Euclid.cj π))) = _; lib_ring
    rcases hu' with eu | eu
    · rw [ha, e2, eu, show (Quad.quad LibInt.intR (-2)).mul (Quad.quad LibInt.intR (-2)).one (Sq2Euclid.cj π) = Sq2Euclid.cj π by lib_ring]; rfl
    · rw [ha, e2, eu, show (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).neg (Quad.quad LibInt.intR (-2)).one) (Sq2Euclid.cj π) = (Quad.quad LibInt.intR (-2)).neg (Sq2Euclid.cj π) by lib_ring, fst_neg]
      show -π.1 * -π.1 = _; lib_int
  | 0, 0, h => exact absurd h (fun e => Nat.noConfusion e)
  | j + 2, l, h => exact (no_sum (j + l) (by rw [show j + l + 1 + 1 = j + 2 + l by lib_nat]; exact h)).elim
  | 1, l + 1, h => exact (no_sum l (by rw [show l + 1 + 1 = 1 + (l + 1) by lib_nat]; exact h)).elim
  | 0, l + 2, h => exact (no_sum l (by rw [show l + 1 + 1 = 0 + (l + 2) by lib_nat]; exact h)).elim

end Jac7a
#print axioms Jac7a.odd_sq_even
#print axioms Jac7a.kill
#print axioms Jac7a.par
#print axioms Jac7a.no_sum
#print axioms Jac7a.pow1
#print axioms Jac7a.fst_neg
#print axioms Jac7a.uniq_re
