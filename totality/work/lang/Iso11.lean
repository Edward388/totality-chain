/-
  lang/Iso11 — T51 / G4 (b2), step (E1b-i): **every conic y² = ax² + bx + c (a ≠ 0, b² − 4ac ≠ 0) has an 𝔽_p-point**,
  p = 2m + 3 prime. Used with (a, b, c) = (−1, −1, −3): a² + b² + b + 3 = 0 has a solution, so the quaternion
  x = a + (b + θ)j of Λ = O + Oj has p | N x and x ∉ pΛ — the zero divisor that splits Λ/pΛ.
    ex_ne         Σ F ≠ Σ (−1) over a list ⇒ some F x ≠ −1
    ex_delta      Σ_y [g y = v] ≠ 0 ⇒ some g y = v
    chi_cases     χ(x) ∈ {0, 1, −1}
    ne_P          −χ(a) ≠ −p
    conic_exists  ∃ x y, y² = ax² + bx + c      (PencilClosed.quad_sum_a: Σ_x χ(ax² + bx + c) = −χ(a); QuadDiagonal.sq_count)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.PencilClosed

namespace Iso11

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum JacobMoment
open FiniteRecChain (ite_pos' ite_neg')

theorem ex_ne {A : Type} (F : A → Int) : ∀ l : List A,
    sumK LibInt.intR F l ≠ sumK LibInt.intR (fun _ => (-1 : Int)) l → ∃ x, memL x l ∧ F x ≠ -1
  | [], h => absurd rfl h
  | a :: l, h => by
    by_cases e : F a = -1
    · have h' : sumK LibInt.intR F l ≠ sumK LibInt.intR (fun _ => (-1 : Int)) l := fun e2 => h (by
        show LibInt.intR.add (F a) (sumK LibInt.intR F l) = LibInt.intR.add (-1) (sumK LibInt.intR (fun _ => (-1 : Int)) l)
        rw [e, e2])
      match ex_ne F l h' with
      | ⟨x, hx, hf⟩ => exact ⟨x, Or.inr hx, hf⟩
    · exact ⟨a, Or.inl rfl, e⟩

theorem ex_delta {A G : Type} [DecidableEq G] (g : A → G) (v : G) : ∀ l : List A,
    sumK LibInt.intR (fun y => delta LibInt.intR (g y) v) l ≠ 0 → ∃ y, memL y l ∧ g y = v
  | [], h => absurd rfl h
  | a :: l, h => by
    by_cases e : g a = v
    · exact ⟨a, Or.inl rfl, e⟩
    · have h' : sumK LibInt.intR (fun y => delta LibInt.intR (g y) v) l ≠ 0 := fun e2 => h (by
        show LibInt.intR.add (delta LibInt.intR (g a) v) (sumK LibInt.intR (fun y => delta LibInt.intR (g y) v) l) = 0
        rw [e2]
        unfold delta
        rw [ite_neg' _ _ e]
        rfl)
      match ex_delta g v l h' with
      | ⟨y, hy, hg⟩ => exact ⟨y, Or.inr hy, hg⟩

variable (m : Nat)

theorem chi_cases (x : Zp (2 * m + 1 + 1)) : chi m x = 0 ∨ chi m x = 1 ∨ chi m x = -1 := by
  unfold chi
  by_cases h1 : x = (ring (2 * m + 1 + 1)).zero
  · rw [ite_pos' _ _ h1]; exact Or.inl rfl
  · rw [ite_neg' _ _ h1]
    by_cases h2 : Frobenius.pw (ring (2 * m + 1 + 1)) x (m + 1) = (ring (2 * m + 1 + 1)).one
    · rw [ite_pos' _ _ h2]; exact Or.inr (Or.inl rfl)
    · rw [ite_neg' _ _ h2]; exact Or.inr (Or.inr rfl)

theorem ne_P (a : Zp (2 * m + 1 + 1)) : -chi m a ≠ -1 * P m := fun h => by
  have hc : chi m a = Int.ofNat (2 * m + 1 + 1 + 1) := by
    calc chi m a = -(-chi m a) := by lib_int
      _ = -(-1 * P m) := by rw [h]
      _ = P m := by lib_int
  cases chi_cases m a with
  | inl h0 => exact Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 0 = Int.ofNat (2 * m + 1 + 1 + 1) from h0.symm.trans hc))
  | inr h' =>
    cases h' with
    | inl h1 => exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj (show Int.ofNat 1 = Int.ofNat (2 * m + 1 + 1 + 1) from h1.symm.trans hc)))
    | inr h2 => exact Int.noConfusion (show Int.negSucc 0 = Int.ofNat (2 * m + 1 + 1 + 1) from h2.symm.trans hc)

theorem sum_m1 : sumK LibInt.intR (fun _ => (-1 : Int)) (L m) = -1 * P m :=
  (sumK_ext LibInt.intR (fun _ => (-1 : Int)) (fun _ => -1 * 1) (fun _ => by lib_int) (L m)).trans
    ((QuadDiagonal.sI_mul (-1) (fun _ => (1 : Int)) (L m)).trans (by rw [sum_one]))

/-- **every non-degenerate conic y² = ax² + bx + c over 𝔽_p has a point.** -/
theorem conic_exists (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b c : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero)
    (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul a c))) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ x y : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c) := by
  have hs := PencilClosed.quad_sum_a m hpr a b c ha hD
  match ex_ne (fun x => chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) (L m) (fun e => ne_P m a (hs.symm.trans (e.trans (sum_m1 m)))) with
  | ⟨x, _, hx⟩ =>
    have h1 : 1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c)) ≠ 0 := fun e => hx (by
      calc chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c)) = (1 + chi m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))) - 1 := by lib_int
        _ = 0 - 1 := by rw [e]
        _ = -1 := by lib_int)
    have hsq := QuadDiagonal.sq_count m hpr ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c))
    match ex_delta (fun y => (ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b x) c)) (L m) (fun e => h1 (hsq.symm.trans e)) with
    | ⟨y, _, hy⟩ => exact ⟨x, y, hy⟩

end Iso11

#print axioms Iso11.ex_ne
#print axioms Iso11.ex_delta
#print axioms Iso11.chi_cases
#print axioms Iso11.ne_P
#print axioms Iso11.sum_m1
#print axioms Iso11.conic_exists
