/-
  lib/acc/AccKou.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 184 (wall W35, attack W35b):
  the weighted (spectral, Koutsoupias-type) Khrapchenko bound. With natural weights w on the points, the weighted edge
  sum EW(A,B) = Σ_{x∈A, y∈B, e x y} w x · w y satisfies EW^2 ≤ L(F)·(Σ_A w^2)·(Σ_B w^2) (kou) under the same
  hypotheses as khrap; constant weights give khrap back. Tools: Cauchy-Schwarz for lists (csL), the one-term bound
  (one_term), and the exchange of double sums (sm_swap).
    sm_zero, sm_mulL, sm_swap, sm_zero_cnt, csL, one_add_le, one_term, EW, SQ, leafW, kou
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKhrapPar

namespace LibAccKou
open LibAccSubbot LibAccSubbotDepth LibAccKhrap LibAccKhrapPar

section
variable {V : Type}

theorem sm_zero : ∀ A : List V, sm (fun _ => 0) A = 0
  | [] => rfl
  | _ :: A => by
    show 0 + sm (fun _ => 0) A = 0
    rw [sm_zero A]

theorem sm_mulL (c : Nat) (g : V → Nat) : ∀ A : List V, sm (fun x => c * g x) A = c * sm g A
  | [] => rfl
  | x :: A => by
    show c * g x + sm (fun x => c * g x) A = c * (g x + sm g A)
    rw [sm_mulL c g A, Nat.left_distrib]

theorem sm_swap (h : V → V → Nat) (B : List V) : ∀ A : List V,
    sm (fun x => sm (fun y => h x y) B) A = sm (fun y => sm (fun x => h x y) A) B
  | [] => by
    show 0 = sm (fun y => sm (fun x => h x y) []) B
    exact (sm_zero B).symm
  | x :: A => by
    show sm (fun y => h x y) B + sm (fun x => sm (fun y => h x y) B) A = sm (fun y => h x y + sm (fun x => h x y) A) B
    rw [sm_swap h B A, sm_add]

theorem sm_zero_cnt (p : V → Bool) (g : V → Nat) : ∀ B : List V, cnt p B = 0 → sm (fun y => b2n (p y) * g y) B = 0
  | [] => fun _ => rfl
  | y :: B => fun h => by
    have h1 : b2n (p y) + cnt p B = 0 := h
    have hy : b2n (p y) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h1))
    have hB : cnt p B = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h1))
    show b2n (p y) * g y + sm (fun y => b2n (p y) * g y) B = 0
    rw [hy, Nat.zero_mul, sm_zero_cnt p g B hB]

/-- Cauchy-Schwarz for lists. -/
theorem csL (a b : V → Nat) : ∀ A : List V,
    sm (fun x => a x * b x) A * sm (fun x => a x * b x) A ≤ sm (fun x => a x * a x) A * sm (fun x => b x * b x) A
  | [] => Nat.le_refl 0
  | x :: A => by
    have ih := csL a b A
    show (a x * b x + sm (fun x => a x * b x) A) * (a x * b x + sm (fun x => a x * b x) A) ≤
      (a x * a x + sm (fun x => a x * a x) A) * (b x * b x + sm (fun x => b x * b x) A)
    generalize sm (fun x => a x * b x) A = S at ih ⊢
    generalize sm (fun x => a x * a x) A = P at ih ⊢
    generalize sm (fun x => b x * b x) A = Q at ih ⊢
    generalize a x = u
    generalize b x = v
    have hm : (S * u * v) * (S * u * v) ≤ (P * (v * v)) * ((u * u) * Q) := by
      have := Nat.mul_le_mul_right (u * u * (v * v)) ih
      refine Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans this (Nat.le_of_eq (by lib_nat)))
    have ha := amgm _ _ _ hm
    have e1 : (u * v + S) * (u * v + S) = u * u * (v * v) + S * S + 2 * (S * u * v) := by lib_nat
    have e2 : (u * u + P) * (v * v + Q) = u * u * (v * v) + P * Q + (P * (v * v) + u * u * Q) := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add (Nat.add_le_add_left ih _) ha

theorem one_add_le : ∀ c : Nat, 1 + c ≤ 1 → c = 0
  | 0, _ => rfl
  | k + 1, h => absurd (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (by lib_nat : k + 2 = 1 + (k + 1))) h))
      (Nat.not_succ_le_zero k)

/-- a sum with at most one live term. -/
theorem one_term (p : V → Bool) (g : V → Nat) : ∀ B : List V, cnt p B ≤ 1 →
    sm (fun y => b2n (p y) * g y) B * sm (fun y => b2n (p y) * g y) B ≤ sm (fun y => b2n (p y) * (g y * g y)) B
  | [] => fun _ => Nat.le_refl 0
  | y :: B => fun h => by
    show (b2n (p y) * g y + sm (fun y => b2n (p y) * g y) B) * (b2n (p y) * g y + sm (fun y => b2n (p y) * g y) B) ≤
      b2n (p y) * (g y * g y) + sm (fun y => b2n (p y) * (g y * g y)) B
    have h1 : b2n (p y) + cnt p B ≤ 1 := h
    match hp : p y with
    | true =>
      have h1' : 1 + cnt p B ≤ 1 := by rw [hp] at h1; exact h1
      have hB : cnt p B = 0 := one_add_le _ h1'
      rw [sm_zero_cnt p g B hB]
      show (1 * g y + 0) * (1 * g y + 0) ≤ 1 * (g y * g y) + _
      rw [Nat.one_mul, Nat.add_zero, Nat.one_mul]
      exact Nat.le_add_right _ _
    | false =>
      have h1' : 0 + cnt p B ≤ 1 := by rw [hp] at h1; exact h1
      rw [Nat.zero_add] at h1'
      show (0 * g y + _) * (0 * g y + _) ≤ 0 * (g y * g y) + _
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
      exact one_term p g B h1'

end

section
variable {V : Type} (val : V → Nat → Bool) (e : V → V → Bool) (w : V → Nat)

def EW (A B : List V) : Nat := sm (fun x => sm (fun y => b2n (e x y) * (w x * w y)) B) A

def SQ (A : List V) : Nat := sm (fun x => w x * w x) A

theorem leafW (j : Nat) (b : Bool) (A B : List V) (hA : allL (fun x => ev (val x) (.lit j b) = true) A)
    (hB : allL (fun y => ev (val y) (.lit j b) = false) B) (ha : HA val e A) (hb : HB val e B) :
    EW e w A B * EW e w A B ≤ 1 * (SQ w A * SQ w B) := by
  rw [Nat.one_mul]
  -- c x = Σ_y e·w y
  have hEW : EW e w A B = sm (fun x => w x * sm (fun y => b2n (e x y) * w y) B) A := by
    show sm (fun x => sm (fun y => b2n (e x y) * (w x * w y)) B) A = _
    refine sm_congr (fun _ => True) _ _ (fun x _ => ?_) A (allT A)
    rw [← sm_mulL]
    refine sm_congr (fun _ => True) _ _ (fun y _ => ?_) B (allT B)
    generalize b2n (e x y) = t
    lib_nat
  have hcs := csL w (fun x => sm (fun y => b2n (e x y) * w y) B) A
  rw [hEW]
  refine Nat.le_trans hcs (Nat.mul_le_mul_left _ ?_)
  -- Σ_x c x^2 ≤ Σ_x Σ_y e·w y^2 = Σ_y w y^2 · cnt ≤ SQ B
  have h1 : sm (fun x => sm (fun y => b2n (e x y) * w y) B * sm (fun y => b2n (e x y) * w y) B) A ≤
      sm (fun x => sm (fun y => b2n (e x y) * (w y * w y)) B) A := by
    refine sm_le _ _ _ (fun x hx => ?_) A hA
    refine one_term (e x) w B ?_
    rw [cnt_congr (fun y => ev (val y) (.lit j b) = false) _ (fun y => e x y && bne (val x j) (val y j)) (fun y hy => by
      rw [lit_diff (val x) (val y) j b hx hy, and_t]) B hB]
    exact hb x j
  refine Nat.le_trans h1 ?_
  rw [sm_swap (fun x y => b2n (e x y) * (w y * w y)) B A]
  refine sm_le _ _ _ (fun y hy => ?_) B hB
  show sm (fun x => b2n (e x y) * (w y * w y)) A ≤ w y * w y
  have hc : sm (fun x => b2n (e x y) * (w y * w y)) A = (w y * w y) * cnt (fun x => e x y) A := by
    rw [cnt_sm, ← sm_mulL]
    refine sm_congr (fun _ => True) _ _ (fun x _ => ?_) A (allT A)
    exact Nat.mul_comm _ _
  rw [hc]
  have hcnt : cnt (fun x => e x y) A ≤ 1 := by
    rw [cnt_congr (fun x => ev (val x) (.lit j b) = true) _ (fun x => e x y && bne (val x j) (val y j)) (fun x hx => by
      rw [lit_diff (val x) (val y) j b hx hy, and_t]) A hA]
    exact ha y j
  exact Nat.le_trans (Nat.mul_le_mul_left _ hcnt) (Nat.le_of_eq (Nat.mul_one _))

/-- **Weighted Khrapchenko (Koutsoupias) bound.** -/
theorem kou : ∀ (F : BF) (A B : List V), allL (fun x => ev (val x) F = true) A → allL (fun y => ev (val y) F = false) B →
    HA val e A → HB val e B → EW e w A B * EW e w A B ≤ lv F * (SQ w A * SQ w B)
  | .lit j b, A, B, hA, hB, ha, hb => leafW val e w j b A B hA hB ha hb
  | .and f g, A, B, hA, hB, ha, hb => by
    let q : V → Bool := fun y => ev (val y) f
    have hAf : allL (fun x => ev (val x) f = true) A :=
      allL_mono _ _ (fun x h => and_l (ev (val x) f) (ev (val x) g) h) A hA
    have hAg : allL (fun x => ev (val x) g = true) A :=
      allL_mono _ _ (fun x h => and_r (ev (val x) f) (ev (val x) g) h) A hA
    have hBf : allL (fun y => ev (val y) f = false) (flF q B) :=
      allL_mono _ _ (fun y h => h.2) _ (allL_flF _ q B hB)
    have hBg : allL (fun y => ev (val y) g = false) (fl q B) :=
      allL_mono _ _ (fun y h => by
        have h1 : (ev (val y) f && ev (val y) g) = false := h.1
        have h2 : ev (val y) f = true := h.2
        rw [h2] at h1
        exact h1) _ (allL_fl _ q B hB)
    have IHf := kou f A (flF q B) hAf hBf ha (hb_flF val e q B hb)
    have IHg := kou g A (fl q B) hAg hBg ha (hb_fl val e q B hb)
    have hE : EW e w A B = EW e w A (flF q B) + EW e w A (fl q B) := by
      show sm (fun x => sm (fun y => b2n (e x y) * (w x * w y)) B) A =
        sm (fun x => sm (fun y => b2n (e x y) * (w x * w y)) (flF q B)) A + sm (fun x => sm (fun y => b2n (e x y) * (w x * w y)) (fl q B)) A
      rw [← sm_add]
      refine sm_congr (fun _ => True) _ _ (fun x _ => ?_) A (allT A)
      show sm _ B = sm _ (flF q B) + sm _ (fl q B)
      rw [sm_split _ q B, Nat.add_comm]
    have hS : SQ w B = SQ w (flF q B) + SQ w (fl q B) := by
      show sm _ B = sm _ (flF q B) + sm _ (fl q B)
      rw [sm_split _ q B, Nat.add_comm]
    show EW e w A B * EW e w A B ≤ (lv f + lv g) * (SQ w A * SQ w B)
    rw [hE, hS]
    exact cs _ _ _ _ _ _ _ IHf IHg
  | .or f g, A, B, hA, hB, ha, hb => by
    let q : V → Bool := fun y => ev (val y) f
    have hBf : allL (fun y => ev (val y) f = false) B :=
      allL_mono _ _ (fun y h => or_l (ev (val y) f) (ev (val y) g) h) B hB
    have hBg : allL (fun y => ev (val y) g = false) B :=
      allL_mono _ _ (fun y h => or_r (ev (val y) f) (ev (val y) g) h) B hB
    have hAf : allL (fun x => ev (val x) f = true) (fl q A) :=
      allL_mono _ _ (fun x h => h.2) _ (allL_fl _ q A hA)
    have hAg : allL (fun x => ev (val x) g = true) (flF q A) :=
      allL_mono _ _ (fun x h => by
        have h1 : (ev (val x) f || ev (val x) g) = true := h.1
        have h2 : ev (val x) f = false := h.2
        rw [h2] at h1
        exact h1) _ (allL_flF _ q A hA)
    have IHf := kou f (fl q A) B hAf hBf (ha_fl val e q A ha) hb
    have IHg := kou g (flF q A) B hAg hBg (ha_flF val e q A ha) hb
    have hE : EW e w A B = EW e w (fl q A) B + EW e w (flF q A) B := sm_split _ q A
    have hS : SQ w A = SQ w (fl q A) + SQ w (flF q A) := sm_split _ q A
    rw [Nat.mul_comm (SQ w (fl q A))] at IHf
    rw [Nat.mul_comm (SQ w (flF q A))] at IHg
    show EW e w A B * EW e w A B ≤ (lv f + lv g) * (SQ w A * SQ w B)
    rw [hE, hS, Nat.mul_comm _ (SQ w B)]
    exact cs _ _ _ _ _ _ _ IHf IHg

end

end LibAccKou

#print axioms LibAccKou.sm_zero
#print axioms LibAccKou.sm_mulL
#print axioms LibAccKou.sm_swap
#print axioms LibAccKou.sm_zero_cnt
#print axioms LibAccKou.csL
#print axioms LibAccKou.one_add_le
#print axioms LibAccKou.one_term
#print axioms LibAccKou.leafW
#print axioms LibAccKou.kou
