/-
  lang/Prim7 — T48/T50, cycle 640: **the primary class of 49a's Hecke character** in ℤ[θ], θ = (1 + √−7)/2:
  ρ(a + bθ) = a + 4b is the reduction mod √−7 (θ ≡ 4), multiplicative mod 7; H7 = {ρ ≡ 1, 2, 4 (mod 7)} (the squares).
  (Numerically: π ∈ H7 of norm p gives 2a + b = a_p(y² = x³ − 35x − 98) for all split p < 140.)
    prim7_mul, prim7_cj      closed under products and conjugation
    unit_pm7                 N(u) = 1 ⇒ u = ±1
    normalize7               7 ∤ N(α) ⇒ ±α ∈ H7          (N ≡ ρ² mod 7, −1 is not a square mod 7)
    unit_one7                N(u) = 1, α, uα ∈ H7 ⇒ u = 1
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Cop7
import lang.Sq2Prim8

namespace Prim7

open FTAChain DetChain LibInt Euc7

def rho (z : Int × Int) : Int := z.1 + 4 * z.2

def Prim7 (z : Int × Int) : Prop := ∃ e : Int, rho z = 7 * e + 1 ∨ rho z = 7 * e + 2 ∨ rho z = 7 * e + 4

theorem rho_mul (x y : Int × Int) : rho ((Ring7.ring7 LibInt.intR).mul x y) = rho x * rho y + -(14 * (x.2 * y.2)) := by
  show x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2) + 4 * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2) = (x.1 + 4 * x.2) * (y.1 + 4 * y.2) + -(14 * (x.2 * y.2))
  lib_int

theorem prim7_mul (x y : Int × Int) (hx : Prim7 x) (hy : Prim7 y) : Prim7 ((Ring7.ring7 LibInt.intR).mul x y) := by
  obtain ⟨e, hx⟩ := hx
  obtain ⟨f, hy⟩ := hy
  rw [Prim7, rho_mul]
  generalize x.2 * y.2 = w
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
  · exact ⟨e + (7) * e * f + f + (-2) * w, Or.inl (by lib_int)⟩
  · exact ⟨(2) * e + (7) * e * f + f + (-2) * w, Or.inr (Or.inl (by lib_int))⟩
  · exact ⟨(4) * e + (7) * e * f + f + (-2) * w, Or.inr (Or.inr (by lib_int))⟩
  · exact ⟨e + (7) * e * f + (2) * f + (-2) * w, Or.inr (Or.inl (by lib_int))⟩
  · exact ⟨(2) * e + (7) * e * f + (2) * f + (-2) * w, Or.inr (Or.inr (by lib_int))⟩
  · exact ⟨(1) + (4) * e + (7) * e * f + (2) * f + (-2) * w, Or.inl (by lib_int)⟩
  · exact ⟨e + (7) * e * f + (4) * f + (-2) * w, Or.inr (Or.inr (by lib_int))⟩
  · exact ⟨(1) + (2) * e + (7) * e * f + (4) * f + (-2) * w, Or.inl (by lib_int)⟩
  · exact ⟨(2) + (4) * e + (7) * e * f + (4) * f + (-2) * w, Or.inr (Or.inl (by lib_int))⟩

theorem prim7_cj (z : Int × Int) (hz : Prim7 z) : Prim7 (cj z) := by
  obtain ⟨e, h⟩ := hz
  have hr : rho (cj z) = rho z + -(7 * z.2) := by show z.1 + z.2 + 4 * -z.2 = z.1 + 4 * z.2 + -(7 * z.2); lib_int
  refine ⟨e + -z.2, ?_⟩
  rw [hr]
  rcases h with h | h | h
  · exact Or.inl (by rw [h]; lib_int)
  · exact Or.inr (Or.inl (by rw [h]; lib_int))
  · exact Or.inr (Or.inr (by rw [h]; lib_int))

theorem unit_pm7 (u : Int × Int) (h : en u = 1) : u = (Ring7.ring7 LibInt.intR).one ∨ u = (-1, 0) := by
  have h4 := four_nrm u
  have hn : nrm u = 1 := Int.ofNat.inj (by rw [nrm_cast, h]; rfl)
  rw [hn] at h4
  have hB : Int.natAbs u.2 * Int.natAbs u.2 = 0 := by
    cases hb : Int.natAbs u.2 * Int.natAbs u.2 with
    | zero => rfl
    | succ t => rw [hb, show Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 7 * (t + 1) = (Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) + 7 * t + 3) + 4 by lib_nat] at h4
                exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h4))))
  have b0 : u.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  rw [hB] at h4
  have hT : Int.natAbs (2 * u.1 + u.2) * Int.natAbs (2 * u.1 + u.2) = 2 * 2 := h4.symm
  have hT2 : Int.natAbs (2 * u.1 + u.2) = 2 := by
    match hx : Int.natAbs (2 * u.1 + u.2) with
    | 0 => rw [hx] at hT; exact Nat.noConfusion hT
    | 1 => rw [hx] at hT; exact Nat.noConfusion (Nat.succ.inj hT)
    | 2 => rfl
    | t + 3 => rw [hx, show (t + 3) * (t + 3) = (t * t + 6 * t + 5) + 4 by lib_nat] at hT; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hT))))
  rw [b0] at hT2
  obtain ⟨a, b⟩ := u
  show (a, b) = (1, 0) ∨ (a, b) = (-1, 0)
  have b0' : b = 0 := b0
  rcases EisEuclid.sgn (2 * a + 0) with s | s <;> rw [hT2] at s
  · exact Or.inl (Prod.ext (W36Mul.two_cancel_int a 1 (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')
  · exact Or.inr (Prod.ext (W36Mul.two_cancel_int a (-1) (by rw [show 2 * a = 2 * a + 0 by lib_int, s]; rfl)) b0')

theorem neg_mul7 (z : Int × Int) : (Ring7.ring7 LibInt.intR).mul (-1, 0) z = (-z.1, -z.2) :=
  Prod.ext (by show -1 * z.1 + -(0 * z.2 + 0 * z.2) = -z.1; lib_int) (by show -1 * z.2 + 0 * z.1 + 0 * z.2 = -z.2; lib_int)

theorem rho_neg (z : Int × Int) : rho (-z.1, -z.2) = -rho z := by
  show -z.1 + 4 * -z.2 = -(z.1 + 4 * z.2); lib_int

/-- 7 ∤ N(α) ⇒ ±α ∈ H7. -/
theorem normalize7 (α : Int × Int) (h7 : ∀ k, en α ≠ 7 * k) : ∃ u, en u = 1 ∧ Prim7 ((Ring7.ring7 LibInt.intR).mul u α) := by
  obtain ⟨q, r, hq, hr⟩ := GaussEuclid.rnd (rho α) 6
  have hq' : rho α = 7 * q + r := by rw [hq]; show q * 7 + r = 7 * q + r; lib_int
  have plus : ∀ e, (rho α = 7 * e + 1 ∨ rho α = 7 * e + 2 ∨ rho α = 7 * e + 4) → ∃ u, en u = 1 ∧ Prim7 ((Ring7.ring7 LibInt.intR).mul u α) :=
    fun e he => ⟨(Ring7.ring7 LibInt.intR).one, rfl, by rw [(Ring7.ring7 LibInt.intR).one_mul]; exact ⟨e, he⟩⟩
  have minus : ∀ e, (-rho α = 7 * e + 1 ∨ -rho α = 7 * e + 2 ∨ -rho α = 7 * e + 4) → ∃ u, en u = 1 ∧ Prim7 ((Ring7.ring7 LibInt.intR).mul u α) :=
    fun e he => ⟨(-1, 0), rfl, by rw [neg_mul7]; exact ⟨e, by rw [rho_neg]; exact he⟩⟩
  cases r with
  | ofNat t =>
    match t, hr with
    | 0, _ =>
      exfalso
      obtain ⟨a, b⟩ := α
      have ha : a = 7 * q + -(4 * b) := by
        have : a + 4 * b = 7 * q + Int.ofNat 0 := hq'
        calc a = (a + 4 * b) + -(4 * b) := by lib_int
          _ = _ := by rw [this]; show 7 * q + 0 + -(4 * b) = _; lib_int
      exact h7 (7 * q * q + -(7 * q * b) + 2 * b * b) (by show a * a + a * b + 2 * (b * b) = _; rw [ha]; lib_int)
    | 1, _ => exact plus q (Or.inl hq')
    | 2, _ => exact plus q (Or.inr (Or.inl hq'))
    | 3, _ => exact minus (-q + -1) (Or.inr (Or.inr (by rw [hq']; show -(7 * q + 3) = _; lib_int)))
    | t + 4, hr' =>
      exfalso
      have : 2 * (t + 4) ≤ 7 := hr'
      rw [show 2 * (t + 4) = 2 * t + 1 + 7 by lib_nat] at this
      exact Nat.not_succ_le_self 7 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 8) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))
  | negSucc t =>
    match t, hr with
    | 0, _ => exact minus (-q) (Or.inl (by rw [hq']; show -(7 * q + -1) = _; lib_int))
    | 1, _ => exact minus (-q) (Or.inr (Or.inl (by rw [hq']; show -(7 * q + -2) = _; lib_int)))
    | 2, _ => exact plus (q + -1) (Or.inr (Or.inr (by rw [hq']; show 7 * q + -3 = _; lib_int)))
    | t + 3, hr' =>
      exfalso
      have : 2 * (t + 4) ≤ 7 := hr'
      rw [show 2 * (t + 4) = 2 * t + 1 + 7 by lib_nat] at this
      exact Nat.not_succ_le_self 7 (Nat.le_trans (Nat.add_le_add_right (Nat.zero_le (2 * t)) 8) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) this))

/-- **A unit taking an H7-element to an H7-element is 1.** -/
theorem unit_one7 (u α : Int × Int) (hu : en u = 1) (pα : Prim7 α) (pu : Prim7 ((Ring7.ring7 LibInt.intR).mul u α)) : u = (Ring7.ring7 LibInt.intR).one := by
  rcases unit_pm7 u hu with e0 | e0
  · exact e0
  exfalso
  rw [e0, neg_mul7] at pu
  obtain ⟨e, h1⟩ := pα
  obtain ⟨f, h2⟩ := pu
  rw [rho_neg] at h2
  generalize rho α = x at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 4 1 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 1) + (7 * f + 1) + 5 := by lib_int
        _ = x + -x + 5 := by rw [← h1, ← h2]
        _ = 5 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 3 2 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 1) + (7 * f + 2) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 1 4 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 1) + (7 * f + 4) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 3 2 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 2) + (7 * f + 1) + 4 := by lib_int
        _ = x + -x + 4 := by rw [← h1, ← h2]
        _ = 4 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 2 3 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 2) + (7 * f + 2) + 3 := by lib_int
        _ = x + -x + 3 := by rw [← h1, ← h2]
        _ = 3 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 0 5 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 2) + (7 * f + 4) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 1 4 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 4) + (7 * f + 1) + 2 := by lib_int
        _ = x + -x + 2 := by rw [← h1, ← h2]
        _ = 2 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-1)) 0 5 (by calc (7 : Int) * (e + f + -(-1)) = (7 * e + 4) + (7 * f + 2) + 1 := by lib_int
        _ = x + -x + 1 := by rw [← h1, ← h2]
        _ = 1 := by lib_int) rfl
  · exact Sq2Prim8.noM 6 (e + f + -(-2)) 5 0 (by calc (7 : Int) * (e + f + -(-2)) = (7 * e + 4) + (7 * f + 4) + 6 := by lib_int
        _ = x + -x + 6 := by rw [← h1, ← h2]
        _ = 6 := by lib_int) rfl

end Prim7

#print axioms Prim7.rho_mul
#print axioms Prim7.prim7_mul
#print axioms Prim7.prim7_cj
#print axioms Prim7.unit_pm7
#print axioms Prim7.neg_mul7
#print axioms Prim7.rho_neg
#print axioms Prim7.normalize7
#print axioms Prim7.unit_one7
