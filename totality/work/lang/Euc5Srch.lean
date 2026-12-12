/-
  lang/Euc5Srch — T49 (ℓ = 5, factorization step 3): **bounded search, without choice**. A property of integers (or of
  quadruples of integers) that is decided pointwise (P z ∨ ¬P z) is decided on the box |z| ≤ B (resp. |z_i| ≤ B):
  either a witness in the box or none in the box.
    sgn, srchK, srch, srch4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntRing

namespace Euc5Srch

theorem sgn (x : Int) : x = Int.ofNat (Int.natAbs x) ∨ x = -Int.ofNat (Int.natAbs x) := by
  cases x with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

theorem srchK (P : Int → Prop) (dec : ∀ z, P z ∨ ¬P z) :
    ∀ K : Nat, (∃ k, k ≤ K ∧ (P (Int.ofNat k) ∨ P (-Int.ofNat k))) ∨ (∀ k, k ≤ K → ¬P (Int.ofNat k) ∧ ¬P (-Int.ofNat k))
  | 0 =>
    match dec (Int.ofNat 0) with
    | .inl h => .inl ⟨0, Nat.le_refl 0, .inl h⟩
    | .inr h1 =>
      match dec (-Int.ofNat 0) with
      | .inl h => .inl ⟨0, Nat.le_refl 0, .inr h⟩
      | .inr h2 => .inr (fun k hk => by
          have e : k = 0 := Nat.le_antisymm hk (Nat.zero_le k)
          rw [e]
          exact ⟨h1, h2⟩)
  | K + 1 =>
    match srchK P dec K with
    | .inl ⟨k, hk, h⟩ => .inl ⟨k, Nat.le_trans hk (Nat.le_succ K), h⟩
    | .inr hn =>
      match dec (Int.ofNat (K + 1)) with
      | .inl h => .inl ⟨K + 1, Nat.le_refl _, .inl h⟩
      | .inr h1 =>
        match dec (-Int.ofNat (K + 1)) with
        | .inl h => .inl ⟨K + 1, Nat.le_refl _, .inr h⟩
        | .inr h2 => .inr (fun k hk =>
            match Nat.lt_or_eq_of_le hk with
            | .inl hl => hn k (Nat.le_of_lt_succ hl)
            | .inr he => by
              rw [he]
              exact ⟨h1, h2⟩)

/-- **Search on |z| ≤ B.** -/
theorem srch (P : Int → Prop) (dec : ∀ z, P z ∨ ¬P z) (B : Nat) :
    (∃ z : Int, Int.natAbs z ≤ B ∧ P z) ∨ (∀ z : Int, Int.natAbs z ≤ B → ¬P z) :=
  match srchK P dec B with
  | .inl ⟨k, hk, .inl h⟩ => .inl ⟨Int.ofNat k, hk, h⟩
  | .inl ⟨k, hk, .inr h⟩ => .inl ⟨-Int.ofNat k, by
      cases k with
      | zero => exact Nat.zero_le B
      | succ k' => exact hk, h⟩
  | .inr hn => .inr (fun z hz hP =>
      match sgn z with
      | .inl e => (hn _ hz).1 (by rw [← e]; exact hP)
      | .inr e => (hn _ hz).2 (by rw [← e]; exact hP))

/-- **Search on the box |z_i| ≤ B in ℤ⁴.** -/
theorem srch4 (P : Int × Int × Int × Int → Prop) (dec : ∀ z, P z ∨ ¬P z) (B : Nat) :
    (∃ z : Int × Int × Int × Int, Int.natAbs z.1 ≤ B ∧ Int.natAbs z.2.1 ≤ B ∧ Int.natAbs z.2.2.1 ≤ B ∧
      Int.natAbs z.2.2.2 ≤ B ∧ P z) ∨
    (∀ z : Int × Int × Int × Int, Int.natAbs z.1 ≤ B → Int.natAbs z.2.1 ≤ B → Int.natAbs z.2.2.1 ≤ B →
      Int.natAbs z.2.2.2 ≤ B → ¬P z) :=
  match srch (fun a => ∃ b c d : Int, Int.natAbs b ≤ B ∧ Int.natAbs c ≤ B ∧ Int.natAbs d ≤ B ∧ P (a, b, c, d))
    (fun a => match srch (fun b => ∃ c d : Int, Int.natAbs c ≤ B ∧ Int.natAbs d ≤ B ∧ P (a, b, c, d))
        (fun b => match srch (fun c => ∃ d : Int, Int.natAbs d ≤ B ∧ P (a, b, c, d))
            (fun c => match srch (fun d => P (a, b, c, d)) (fun d => dec (a, b, c, d)) B with
              | .inl ⟨d, hd, h⟩ => .inl ⟨d, hd, h⟩
              | .inr hn => .inr (fun ⟨d, hd, h⟩ => hn d hd h)) B with
          | .inl ⟨c, hc, d, hd, h⟩ => .inl ⟨c, d, hc, hd, h⟩
          | .inr hn => .inr (fun ⟨c, d, hc, hd, h⟩ => hn c hc ⟨d, hd, h⟩)) B with
      | .inl ⟨b, hb, c, d, hc, hd, h⟩ => .inl ⟨b, c, d, hb, hc, hd, h⟩
      | .inr hn => .inr (fun ⟨b, c, d, hb, hc, hd, h⟩ => hn b hb ⟨c, d, hc, hd, h⟩)) B with
  | .inl ⟨a, ha, b, c, d, hb, hc, hd, h⟩ => .inl ⟨(a, b, c, d), ha, hb, hc, hd, h⟩
  | .inr hn => .inr (fun z h1 h2 h3 h4 hP => hn z.1 h1 ⟨z.2.1, z.2.2.1, z.2.2.2, h2, h3, h4, hP⟩)

end Euc5Srch

#print axioms Euc5Srch.sgn
#print axioms Euc5Srch.srchK
#print axioms Euc5Srch.srch
#print axioms Euc5Srch.srch4
