/-
  hodge/FamArith.lean — T41 cycle 1151 (goal G749b, step 3a): arithmetic for the balancedness of the family F_p.
    cop_right    gcd t (a·p) = 1  ⇒  gcd t p = 1          cop_left   ⇒  gcd t a = 1
    mul_mod'     (t·x) % n = ((t % n)·(x % n)) % n         (hand, n > 0)
    lin_mod'     (t·x + 6t) % n = ((t % n)·(x % n) + 6·(t % n)) % n
    unit14       gcd t 14 = 1  ⇒  t % 14 ∈ [1, 3, 5, 9, 11, 13]
    gl_tsum      tsum m t (gl g n) = Σ_{k<n} (t·g k) % m
    sumF_replace f = g off the index i₀ < n  ⇒  Σ_{k<n} f + g i₀ = Σ_{k<n} g + f i₀

  Lean 4 core plus hodge/FamMod, hodge/UnitMul (gcd_dvd, one_of_dvd_one), hodge/APPair1 (dvd_gcd), hodge/Indecomp (tsum).
-/
import hodge.FamMod
import hodge.UnitMul
import hodge.Indecomp

namespace FamArith
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod Indecomp

theorem cop_right (t a p : Nat) (h : Nat.gcd t (a * p) = 1) : Nat.gcd t p = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := UnitMul.gcd_dvd t p
  have ⟨c, hc⟩ := APPair1.dvd_gcd (Nat.gcd t p) t (a * p) ⟨i, hi⟩ ⟨a * j, by
    calc a * p = a * (Nat.gcd t p * j) := by rw [← hj]
      _ = Nat.gcd t p * (a * j) := by lib_nat⟩
  rw [h] at hc
  exact UnitMul.one_of_dvd_one _ c hc

theorem cop_left (t a p : Nat) (h : Nat.gcd t (a * p) = 1) : Nat.gcd t a = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := UnitMul.gcd_dvd t a
  have ⟨c, hc⟩ := APPair1.dvd_gcd (Nat.gcd t a) t (a * p) ⟨i, hi⟩ ⟨j * p, by
    calc a * p = (Nat.gcd t a * j) * p := by rw [← hj]
      _ = Nat.gcd t a * (j * p) := by lib_nat⟩
  rw [h] at hc
  exact UnitMul.one_of_dvd_one _ c hc

theorem mul_mod' (n t x : Nat) (hn : 0 < n) : (t * x) % n = ((t % n) * (x % n)) % n := by
  have ⟨a, ha⟩ := div_mod n hn (t + 1) t (Nat.lt_succ_self t)
  have ⟨b, hb⟩ := div_mod n hn (x + 1) x (Nat.lt_succ_self x)
  generalize t % n = r at ha ⊢
  generalize x % n = s at hb ⊢
  subst ha; subst hb
  have e : (r + n * a) * (s + n * b) = r * s + (a * s + r * b + n * a * b) * n := by lib_nat
  rw [e, add_mul_mod' _ _ hn]

theorem lin_mod' (n t x : Nat) (hn : 0 < n) : (t * x + 6 * t) % n = ((t % n) * (x % n) + 6 * (t % n)) % n := by
  have ⟨a, ha⟩ := div_mod n hn (t + 1) t (Nat.lt_succ_self t)
  have ⟨b, hb⟩ := div_mod n hn (x + 1) x (Nat.lt_succ_self x)
  generalize t % n = r at ha ⊢
  generalize x % n = s at hb ⊢
  subst ha; subst hb
  have e : (r + n * a) * (s + n * b) + 6 * (r + n * a) = (r * s + 6 * r) + (a * s + r * b + n * a * b + 6 * a) * n := by lib_nat
  rw [e, add_mul_mod' _ _ hn]

theorem no_common (t d e f : Nat) (h : Nat.gcd t 14 = 1) (ht : t = d * e) (h14 : 14 = d * f) (hd : 2 ≤ d) : False := by
  have ⟨c, hc⟩ := APPair1.dvd_gcd d t 14 ⟨e, ht⟩ ⟨f, h14⟩
  rw [h] at hc
  exact APPair1.one_eq_mul d c hc hd

theorem unit14 (t : Nat) (h : Nat.gcd t 14 = 1) : t % 14 ∈ [1, 3, 5, 9, 11, 13] := by
  have hr : t % 14 < 14 := Nat.mod_lt _ (Nat.succ_pos 13)
  have ⟨q, hq⟩ := div_mod 14 (Nat.succ_pos 13) (t + 1) t (Nat.lt_succ_self t)
  generalize t % 14 = r at hr hq ⊢
  have two : 2 ≤ 2 := Nat.le_refl 2
  have seven : 2 ≤ 7 := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 2)))))
  match r, hr with
  | 0, _ => exact (no_common t 2 (7 * q) 7 h (by rw [hq]; lib_nat) rfl two).elim
  | 1, _ => exact List.Mem.head _
  | 2, _ => exact (no_common t 2 (1 + 7 * q) 7 h (by rw [hq]; lib_nat) rfl two).elim
  | 3, _ => exact List.Mem.tail _ (List.Mem.head _)
  | 4, _ => exact (no_common t 2 (2 + 7 * q) 7 h (by rw [hq]; lib_nat) rfl two).elim
  | 5, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 6, _ => exact (no_common t 2 (3 + 7 * q) 7 h (by rw [hq]; lib_nat) rfl two).elim
  | 7, _ => exact (no_common t 7 (1 + 2 * q) 2 h (by rw [hq]; lib_nat) rfl seven).elim
  | 8, _ => exact (no_common t 2 (4 + 7 * q) 7 h (by rw [hq]; lib_nat) rfl two).elim
  | 9, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | 10, _ => exact (no_common t 2 (5 + 7 * q) 7 h (by rw [hq]; lib_nat) rfl two).elim
  | 11, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | 12, _ => exact (no_common t 2 (6 + 7 * q) 7 h (by rw [hq]; lib_nat) rfl two).elim
  | 13, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | r + 14, hr' => exact absurd hr' (Nat.not_lt.mpr (Nat.le_add_left 14 r))

theorem gl_tsum (m t : Nat) (g : Nat → Nat) : ∀ n, tsum m t (gl g n) = sumF (fun k => (t * g k) % m) n
  | 0 => rfl
  | n + 1 => by
    show (t * g n) % m + tsum m t (gl g n) = sumF (fun k => (t * g k) % m) n + (t * g n) % m
    rw [gl_tsum m t g n]; lib_nat

theorem sumF_congr_lt (f g : Nat → Nat) : ∀ n, (∀ k, k < n → f k = g k) → sumF f n = sumF g n
  | 0, _ => rfl
  | n + 1, h => by
    show sumF f n + f n = sumF g n + g n
    rw [sumF_congr_lt f g n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumF_replace (f g : Nat → Nat) (i0 : Nat) (h : ∀ k, k ≠ i0 → f k = g k) : ∀ n, i0 < n →
    sumF f n + g i0 = sumF g n + f i0
  | 0, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hi => by
    show sumF f n + f n + g i0 = sumF g n + g n + f i0
    cases Nat.lt_or_ge i0 n with
    | inl hlt =>
      have ih := sumF_replace f g i0 h n hlt
      have e := h n (fun e => Nat.lt_irrefl n (e ▸ hlt))
      rw [e]
      calc sumF f n + g n + g i0 = (sumF f n + g i0) + g n := by lib_nat
        _ = (sumF g n + f i0) + g n := by rw [ih]
        _ = _ := by lib_nat
    | inr hge =>
      have e0 : i0 = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      subst e0
      rw [sumF_congr_lt f g i0 (fun k hk => h k (fun e => Nat.lt_irrefl k (e ▸ hk)))]
      lib_nat

end FamArith

#print axioms FamArith.cop_right
#print axioms FamArith.cop_left
#print axioms FamArith.mul_mod'
#print axioms FamArith.lin_mod'
#print axioms FamArith.no_common
#print axioms FamArith.unit14
#print axioms FamArith.gl_tsum
#print axioms FamArith.sumF_congr_lt
#print axioms FamArith.sumF_replace
