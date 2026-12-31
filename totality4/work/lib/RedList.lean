/-
  lib/RedList.lean — T46 shared library (G2333, G2334, for agent1 T48–T51 and agent2): from lib/RepRed to explicit
  lists of reduced forms, and the general splitting theorem.
    rep_abs       Rep a b c n ⇒ Rep a |b| c n           (x ↦ −x)
    sq_inj        x² = y² ⇒ x = y (Nat)
    out_bound     Out D n ⇒ a reduced (a, β, c), β ≥ 0, with 3a² ≤ D + 1, β ≤ a ≤ c ≤ D + 1, 4ac = β² + D + 1, represents n
    out_list      a Boolean table over a ≤ A, β ≤ a, c ≤ D + 1 (decide) turns Out D n into "n is represented by a listed form"
    split_gen     n·c = t² + t + K (n ≥ 1, K ≥ 1)  ⇒  n is represented by a reduced form of discriminant −(4K − 1)
    split23       n·c = t² + t + 6 ⇒ n = x² + xy + 6y² or n = 2x² + xy + 3y²   (lib/Split23's statement, without primality)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RepRed
import lib.Chi11

namespace LibRedList
open LibInt LibMod LibRepRed LibChi11

theorem rep_abs {a : Nat} {b : Int} {c : Nat} {n : Int} (h : Rep a b c n) : Rep a (b.natAbs : Int) c n := by
  obtain ⟨x, y, hxy⟩ := h
  cases b with
  | ofNat m => exact ⟨x, y, hxy⟩
  | negSucc m =>
    refine ⟨-x, y, ?_⟩
    rw [← hxy]; unfold f
    have e : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
    show _ = (a : Int) * x * x + Int.negSucc m * x * y + (c : Int) * y * y
    rw [e]; show _ + ((m + 1 : Nat) : Int) * (-x) * y + _ = _; lib_int

theorem sq_lt {x y : Nat} (h : x + 1 ≤ y) : x * x < y * y :=
  Nat.lt_of_lt_of_le (show x * x < (x + 1) * (x + 1) from Nat.lt_succ_of_le (by lib_nat_le))
    (Nat.mul_self_le_mul_self h)

theorem sq_inj {x y : Nat} (h : x * x = y * y) : x = y := by
  cases Nat.lt_or_ge x y with
  | inl hl => exact absurd (h ▸ sq_lt hl) (Nat.lt_irrefl _)
  | inr hg =>
    cases Nat.lt_or_ge y x with
    | inl hl => exact absurd (h ▸ sq_lt hl) (Nat.lt_irrefl _)
    | inr hg' => exact Nat.le_antisymm hg' hg

theorem le_cancel_r : ∀ (k : Nat) {a b : Nat}, a + k ≤ b + k → a ≤ b
  | 0, _, _, h => h
  | k + 1, _, _, h => le_cancel_r k (Nat.le_of_succ_le_succ h)

/-- **Bounds for a reduced form** with 4ac = β² + D + 1. -/
theorem bounds {a β c D : Nat} (ha : 1 ≤ a) (hβ : β ≤ a) (hac : a ≤ c) (hE : 4 * a * c = β * β + (D + 1)) :
    3 * a * a ≤ D + 1 ∧ c ≤ D + 1 := by
  have hb2 : β * β ≤ a * c := Nat.le_trans (Nat.mul_self_le_mul_self hβ) (Nat.mul_le_mul_left a hac)
  have h1 : 3 * (a * c) + a * c ≤ (D + 1) + a * c := by
    have : 3 * (a * c) + a * c = 4 * a * c := by lib_nat
    rw [this, hE, Nat.add_comm (D + 1)]; exact Nat.add_le_add_right hb2 _
  have h3 : 3 * (a * c) ≤ D + 1 := le_cancel_r (a * c) h1
  refine ⟨Nat.le_trans (show 3 * a * a ≤ 3 * (a * c) from
    Nat.le_trans (Nat.le_of_eq (show 3 * a * a = 3 * (a * a) by lib_nat)) (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left a hac))) h3, ?_⟩
  exact Nat.le_trans (show c ≤ 3 * (a * c) by
    obtain ⟨a', ha'⟩ := Nat.le.dest ha
    rw [← ha']; lib_nat_le) h3

theorem out_bound {D : Nat} {n : Int} (h : Out D n) :
    ∃ a β c : Nat, 1 ≤ a ∧ 3 * a * a ≤ D + 1 ∧ β ≤ a ∧ a ≤ c ∧ c ≤ D + 1 ∧ 4 * a * c = β * β + (D + 1) ∧
      Rep a (β : Int) c n := by
  obtain ⟨a, b, c, ⟨β, hb, hβ, hac⟩, hE, hR⟩ := h
  have hab : b.natAbs = β := by
    have : b * b = ((b.natAbs * b.natAbs : Nat) : Int) := LibNormPiA.sq_natAbs b
    exact sq_inj (Int.ofNat.inj (this.symm.trans hb))
  have hE' : 4 * a * c = β * β + (D + 1) := by
    apply Int.ofNat.inj
    show ((4 * a * c : Nat) : Int) = ((β * β + (D + 1) : Nat) : Int)
    have l : ((4 * a * c : Nat) : Int) = 4 * (a : Int) * (c : Int) := rfl
    rw [l, hE, hb]; rfl
  have ha : 1 ≤ a := by
    cases a with
    | zero =>
      have : (0 : Nat) = β * β + (D + 1) := (show (0 : Nat) = 4 * 0 * c by lib_nat).trans hE'
      exact absurd this (fun h => Nat.noConfusion h)
    | succ a => exact Nat.succ_le_succ (Nat.zero_le a)
  obtain ⟨b1, b2⟩ := bounds ha hβ hac hE'
  exact ⟨a, β, c, ha, b1, hβ, hac, b2, hE', hab ▸ rep_abs hR⟩

/-- the Boolean table: every reduced (a, β, c) with a ≤ A satisfies L. -/
def chk (D A : Nat) (L : Nat → Nat → Nat → Bool) : Bool :=
  allB (A + 1) (fun a => allB (a + 1) (fun β => allB (D + 2) (fun c =>
    !(decide (1 ≤ a) && decide (a ≤ c) && decide (4 * a * c = β * β + (D + 1))) || L a β c)))

theorem out_list {D A : Nat} {L : Nat → Nat → Nat → Bool} (hchk : chk D A L = true)
    (hA : D + 1 < 3 * (A + 1) * (A + 1)) {n : Int} (h : Out D n) : ∃ a β c : Nat, L a β c = true ∧ Rep a (β : Int) c n := by
  obtain ⟨a, β, c, ha, h3, hβ, hac, hc, hE, hR⟩ := out_bound h
  have haA : a < A + 1 := by
    cases Nat.lt_or_ge a (A + 1) with
    | inl hl => exact hl
    | inr hg =>
      have : 3 * (A + 1) * (A + 1) ≤ 3 * a * a :=
        Nat.le_trans (Nat.le_of_eq (show 3 * (A + 1) * (A + 1) = 3 * ((A + 1) * (A + 1)) by lib_nat))
          (Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.mul_self_le_mul_self hg)) (Nat.le_of_eq (show 3 * (a * a) = 3 * a * a by lib_nat)))
      exact absurd (Nat.lt_of_lt_of_le hA (Nat.le_trans this h3)) (Nat.lt_irrefl _)
  have t := allB_spec _ _ (allB_spec _ _ (allB_spec _ _ hchk a haA) β (Nat.lt_succ_of_le hβ)) c (Nat.lt_succ_of_le hc)
  have hcond : (decide (1 ≤ a) && decide (a ≤ c) && decide (4 * a * c = β * β + (D + 1))) = true := by
    rw [decide_eq_true ha, decide_eq_true hac, decide_eq_true hE]; rfl
  rw [hcond] at t
  exact ⟨a, β, c, t, hR⟩

/-- **General splitting**: n·c = t² + t + K ⇒ n is represented by a reduced form of discriminant −(4K − 1). -/
theorem split_gen (a0 c k : Nat) (t : Int) (h : ((a0 + 1 : Nat) : Int) * (c : Int) = t * t + t + ((k + 1 : Nat) : Int)) :
    Out (4 * k + 2) ((a0 + 1 : Nat) : Int) := by
  refine rep_red a0 c (2 * t + 1) (4 * k + 2) _ ?_ ⟨1, 0, by unfold f; lib_int⟩
  have e : ((4 * k + 2 + 1 : Nat) : Int) = 4 * ((k + 1 : Nat) : Int) - 1 := by
    show ((4 * k + 3 : Nat) : Int) = 4 * (((k : Nat) : Int) + 1) - 1
    show (((4 * k + 2 : Nat) : Int) + 1) = _
    show ((4 * k : Nat) : Int) + 2 + 1 = _
    show 4 * ((k : Nat) : Int) + 2 + 1 = _
    lib_int
  rw [e, show 4 * ((a0 + 1 : Nat) : Int) * (c : Int) = 4 * (((a0 + 1 : Nat) : Int) * (c : Int)) by lib_int, h]
  lib_int

def L23 (a β c : Nat) : Bool := (decide (a = 1) && decide (β = 1) && decide (c = 6)) || (decide (a = 2) && decide (β = 1) && decide (c = 3))

theorem chk23 : chk 22 2 L23 = true := by decide

/-- **disc −23**: n·c = t² + t + 6 ⇒ n = x² + xy + 6y² or n = 2x² + xy + 3y². -/
theorem split23 (a0 c : Nat) (t : Int) (h : ((a0 + 1 : Nat) : Int) * (c : Int) = t * t + t + ((5 + 1 : Nat) : Int)) :
    Rep 1 1 6 ((a0 + 1 : Nat) : Int) ∨ Rep 2 1 3 ((a0 + 1 : Nat) : Int) := by
  obtain ⟨a, β, c', hL, hR⟩ := out_list chk23 (by decide) (split_gen a0 c 5 t h)
  unfold L23 at hL
  cases h1 : (decide (a = 1) && decide (β = 1) && decide (c' = 6)) with
  | true =>
    obtain ⟨h12, h3⟩ := LibTwoSqPiQ.and_split h1
    obtain ⟨ha, hb⟩ := LibTwoSqPiQ.and_split h12
    have ea : a = 1 := of_decide_eq_true ha
    have eb : β = 1 := of_decide_eq_true hb
    have ec : c' = 6 := of_decide_eq_true h3
    subst ea eb ec
    exact Or.inl hR
  | false =>
    rw [h1] at hL
    have h2 : (decide (a = 2) && decide (β = 1) && decide (c' = 3)) = true := hL
    obtain ⟨h12, h3⟩ := LibTwoSqPiQ.and_split h2
    obtain ⟨ha, hb⟩ := LibTwoSqPiQ.and_split h12
    have ea : a = 2 := of_decide_eq_true ha
    have eb : β = 1 := of_decide_eq_true hb
    have ec : c' = 3 := of_decide_eq_true h3
    subst ea eb ec
    exact Or.inr hR

end LibRedList

#print axioms LibRedList.rep_abs
#print axioms LibRedList.sq_inj
#print axioms LibRedList.out_bound
#print axioms LibRedList.out_list
#print axioms LibRedList.split_gen
#print axioms LibRedList.split23

#print axioms LibRedList.sq_lt
#print axioms LibRedList.le_cancel_r
#print axioms LibRedList.bounds
#print axioms LibRedList.chk23
