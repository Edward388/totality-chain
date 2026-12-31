/-
  lib/SqrtCount.lean — T46 shared library, cycle 33: number of square roots and point count of y² = f(x).

  p = 2m + 3 prime, 𝔽_p = LibMod.znR (k m), counts are integer sums (toSemi intR) with indicator indK:
    sqrt_count       #{y : y² = c} = 1 + (c/p)
    point_count      #{(x, y) : y² = f x} = p + Σ_x (f x / p)        (basis of the a_p formula)
  Cases: c = 0 (one, y = 0), c a non-square (none, (c/p) = −1), c = b² (two, y = ±b; b ≠ −b since 2 ≠ 0).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum

namespace LibSqrt
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum

variable (m : Nat)

abbrev ZK := toSemi LibInt.intR

/-- Abbreviation for the indicator sum. -/
abbrev cnt (P : ZN (k m) → Prop) [DecidablePred P] : Int :=
  sum ZK (fun y => indK ZK (decide (P y))) (allZN m)

theorem cnt_eq (c : ZN (k m)) : sum ZK (fun y => indK ZK (decide (y = c))) (allZN m) = 1 :=
  onehot_allZN m ZK c

theorem two_ne : (znR (k m)).add (znR (k m)).one (znR (k m)).one ≠ (znR (k m)).zero := by
  intro e
  have hv := congrArg Subtype.val e
  have e2 : md (k m + 1) ((mk (k m) 1).val + (mk (k m) 1).val) = 0 := hv
  rw [val_mk m 1 (one_lt m), md_of_lt (pos (k m)) (two_lt m)] at e2
  exact Nat.noConfusion e2

variable (hp : Prime1 (k m))
include hp

/-- **Number of square roots.** -/
theorem sqrt_count (c : ZN (k m)) :
    sum ZK (fun y => indK ZK (decide ((znR (k m)).mul y y = c))) (allZN m) = 1 + leg m c := by
  let F := znR (k m)
  by_cases hc : c = F.zero
  · -- y² = 0 ↔ y = 0
    have e : ∀ y, indK ZK (decide (F.mul y y = c)) = indK ZK (decide (y = F.zero)) := by
      intro y
      rw [LibGS.decide_congr (p := F.mul y y = c) (q := y = F.zero)
        (fun h => by rw [hc] at h; cases zp_noZD (k m) hp y y h with | inl h => exact h | inr h => exact h)
        (fun h => by rw [h, hc]; exact mul_zero F _)]
    rw [sum_ext ZK _ _ e, cnt_eq, hc, leg_zero]; rfl
  · cases LibEuler.euler_pm (m + 1) hp c hc with
    | inl h1 =>
      -- c = b², roots are ±b
      obtain ⟨b, hb⟩ := (euler_criterion m hp c hc).1 h1
      have hb0 : b ≠ F.zero := by intro e; rw [e] at hb; apply hc; rw [← hb]; exact zero_mul' F _
      have hbn : b ≠ F.neg b := by
        intro e
        have : F.mul (F.add F.one F.one) b = F.zero := by
          have : F.mul (F.add F.one F.one) b = F.add b (F.neg b) := by
            conv => rhs; rw [← e]
            lib_ring
          rw [this, F.add_neg]
        cases zp_noZD (k m) hp _ _ this with
        | inl h => exact two_ne m h
        | inr h => exact hb0 h
      have e : ∀ y, indK ZK (decide (F.mul y y = c))
          = ZK.add (indK ZK (decide (y = b))) (indK ZK (decide (y = F.neg b))) := by
        intro y
        have sq : F.mul y y = c ↔ (y = b ∨ y = F.neg b) := by
          constructor
          · intro h
            have h0 : F.mul (sub F y b) (F.add y b) = F.zero := by
              rw [show F.mul (sub F y b) (F.add y b) = sub F (F.mul y y) (F.mul b b) by lib_ring, h, hb]; lib_ring
            cases zp_noZD (k m) hp _ _ h0 with
            | inl h' => exact Or.inl (LibVieta.sub_zero_eq F _ _ h')
            | inr h' => exact Or.inr (neg_unique F _ _ h')
          · intro h
            cases h with
            | inl h => rw [h, hb]
            | inr h => rw [h, ← hb]; lib_ring
        cases hyb : decide (y = b) with
        | true =>
          have yb := of_decide_eq_true hyb
          have : decide (y = F.neg b) = false := decide_eq_false (fun e => hbn (yb.symm.trans e))
          rw [this, decide_eq_true (sq.2 (Or.inl yb))]; rfl
        | false =>
          have nyb : ¬ y = b := fun h => by rw [decide_eq_true h] at hyb; exact Bool.noConfusion hyb
          cases hyn : decide (y = F.neg b) with
          | true =>
            rw [decide_eq_true (sq.2 (Or.inr (of_decide_eq_true hyn)))]; rfl
          | false =>
            have nyn : ¬ y = F.neg b := fun h => by rw [decide_eq_true h] at hyn; exact Bool.noConfusion hyn
            have : decide (F.mul y y = c) = false := decide_eq_false (fun h => by
              cases sq.1 h with
              | inl h' => exact nyb h'
              | inr h' => exact nyn h')
            rw [this]; rfl
      rw [sum_ext ZK _ _ e, sum_add, cnt_eq, cnt_eq, leg_one m hc h1]; rfl
    | inr h2 =>
      -- non-square: no roots
      have ns : ∀ y, F.mul y y ≠ c := by
        intro y hy
        have := (euler_criterion m hp c hc).2 ⟨y, hy⟩
        rw [h2] at this; exact neg_one_ne m this
      have e : ∀ y, indK ZK (decide (F.mul y y = c)) = ZK.zero := by
        intro y; rw [decide_eq_false (ns y)]; rfl
      rw [sum_ext ZK _ _ e, sum_zero, leg_neg m hc h2]; rfl

/-- **Point count.** #{(x, y) : y² = f x} = p + Σ_x (f x / p). -/
theorem point_count (f : ZN (k m) → ZN (k m)) :
    sum ZK (fun x => sum ZK (fun y => indK ZK (decide ((znR (k m)).mul y y = f x))) (allZN m)) (allZN m)
      = (allZN m).length + sum ZK (fun x => leg m (f x)) (allZN m) := by
  rw [sum_ext ZK _ _ (fun x => sqrt_count m hp (f x))]
  show sum ZK (fun x => ZK.add 1 (leg m (f x))) (allZN m) = _
  rw [sum_add]
  have : sum ZK (fun _ => (1 : Int)) (allZN m) = (allZN m).length := by
    generalize allZN m = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show (1 : Int) + sum ZK (fun _ => (1 : Int)) l = Int.ofNat (l.length + 1)
      rw [ih]; show (1 : Int) + Int.ofNat l.length = Int.ofNat l.length + 1; lib_int
  rw [this]; rfl

end LibSqrt

#print axioms LibSqrt.sqrt_count
#print axioms LibSqrt.point_count

#print axioms LibSqrt.cnt_eq
#print axioms LibSqrt.two_ne
