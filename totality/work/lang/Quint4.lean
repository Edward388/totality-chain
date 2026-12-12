/-
  lang/Quint4 — T49, cycle 751 (ℓ = 5 symbol project, step 4): the quintic character of 𝔽_p with values in ℤ[ζ₅].

  p = 10n + 11 prime, N = (p − 1)/5 = 2n + 2, w ∈ 𝔽_p with w ≠ 1, w⁵ = 1. For x ≠ 0, x^N is a fifth root of unity, so
  x^N = w^i with i < 5 (Quint1.five_cases), and χ(x) = ζ^i in ℤ[ζ₅] = Cyclo5.cyc5 ℤ (χ(0) = 0).
    w5, wfix, wk_ne_one       w⁵ = 1, w^(5r+1) = w, w^k ≠ 1 for 0 < k < 5
    pwnz, cancel1, wpow_ne    w^i are pairwise distinct for i < 5
    lg_val                    the index of w^i is i
    exists_i, val_of, reduce  x^N = w^i (i < 5) and then χ(x) = ζ^i
    chi5_mul                  χ(xy) = χ(x)χ(y)
    chi5_neg1                 χ(−1) = 1  (N even)
    zeta_fix, iter            ζS = S ⇒ S = 0 in ℤ[ζ₅]
    chi5_sum                  Σ_x χ(x) = 0
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Quint1
import lang.Quint3
import lang.CubicChar

namespace Quint4

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

variable (n : Nat)

def zeta : Int × Int × Int × Int := Quint2.zt LibInt.intR

def lg (w t : Zp (2 * (5 * n + 4) + 1 + 1)) : Nat :=
  if t = pw (ring (2 * (5 * n + 4) + 1 + 1)) w 0 then 0 else if t = pw (ring (2 * (5 * n + 4) + 1 + 1)) w 1 then 1 else if t = pw (ring (2 * (5 * n + 4) + 1 + 1)) w 2 then 2 else if t = pw (ring (2 * (5 * n + 4) + 1 + 1)) w 3 then 3 else 4

def chi5 (w x : Zp (2 * (5 * n + 4) + 1 + 1)) : Int × Int × Int × Int :=
  if x = (ring (2 * (5 * n + 4) + 1 + 1)).zero then (Cyclo5.cyc5 LibInt.intR).zero else pw (Cyclo5.cyc5 LibInt.intR) zeta (lg n w (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2)))

theorem w5 (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 5 = (ring (2 * (5 * n + 4) + 1 + 1)).one := by
  show (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one w) w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one
  rw [(ring (2 * (5 * n + 4) + 1 + 1)).one_mul]; exact hw5

theorem wfix (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (r : Nat) : pw (ring (2 * (5 * n + 4) + 1 + 1)) w (5 * r + 1) = w := by
  rw [HasseCM.pw_add', ← TwoPower.pwpow, w5 n w hw5, CubicChar.pw_one'']
  show (ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one ((ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one w) = w
  rw [(ring (2 * (5 * n + 4) + 1 + 1)).one_mul, (ring (2 * (5 * n + 4) + 1 + 1)).one_mul]

theorem wk_ne_one (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (k m r : Nat) (hkm : k * m = 5 * r + 1) : pw (ring (2 * (5 * n + 4) + 1 + 1)) w k ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one := fun e => hw1 (by
  have h1 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w (k * m) = (ring (2 * (5 * n + 4) + 1 + 1)).one := by rw [← TwoPower.pwpow, e]; exact CubicChar.pw_one'' (ring (2 * (5 * n + 4) + 1 + 1)) m
  rw [hkm, wfix n w hw5] at h1; exact h1)

theorem w_ne_zero (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero := fun e => by
  have h := w5 n w hw5
  rw [e] at h
  have : pw (ring (2 * (5 * n + 4) + 1 + 1)) (ring (2 * (5 * n + 4) + 1 + 1)).zero 5 = (ring (2 * (5 * n + 4) + 1 + 1)).zero := mul_zero (ring (2 * (5 * n + 4) + 1 + 1)) _
  rw [this] at h
  exact PowerSum.one_ne_zero' (2 * (5 * n + 4) + 1) h.symm

theorem pwnz (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (x : Zp (2 * (5 * n + 4) + 1 + 1)) (hx : x ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) : ∀ k, pw (ring (2 * (5 * n + 4) + 1 + 1)) x k ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero
  | 0 => fun e => PowerSum.one_ne_zero' (2 * (5 * n + 4) + 1) e
  | k + 1 => fun e => by
    cases G4Gen.mul_eq_zero (5 * n + 4) hpr (pw (ring (2 * (5 * n + 4) + 1 + 1)) x k) x e with
    | inl h => exact pwnz hpr x hx k h
    | inr h => exact hx h

theorem cancel1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (a b : Zp (2 * (5 * n + 4) + 1 + 1)) (ha : a ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) (h : (ring (2 * (5 * n + 4) + 1 + 1)).mul a b = a) : b = (ring (2 * (5 * n + 4) + 1 + 1)).one := by
  have e : (ring (2 * (5 * n + 4) + 1 + 1)).mul a ((ring (2 * (5 * n + 4) + 1 + 1)).add b ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (ring (2 * (5 * n + 4) + 1 + 1)).zero := by
    rw [show (ring (2 * (5 * n + 4) + 1 + 1)).mul a ((ring (2 * (5 * n + 4) + 1 + 1)).add b ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) = (ring (2 * (5 * n + 4) + 1 + 1)).add ((ring (2 * (5 * n + 4) + 1 + 1)).mul a b) ((ring (2 * (5 * n + 4) + 1 + 1)).neg a) by lib_ring, h]; lib_ring
  cases G4Gen.mul_eq_zero (5 * n + 4) hpr _ _ e with
  | inl h' => exact absurd h' ha
  | inr h' =>
    calc b = (ring (2 * (5 * n + 4) + 1 + 1)).add ((ring (2 * (5 * n + 4) + 1 + 1)).add b ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one)) (ring (2 * (5 * n + 4) + 1 + 1)).one := by lib_ring
      _ = (ring (2 * (5 * n + 4) + 1 + 1)).one := by rw [h']; lib_ring

theorem wpow_ne (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (i d : Nat) (hd : pw (ring (2 * (5 * n + 4) + 1 + 1)) w (d + 1) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) : pw (ring (2 * (5 * n + 4) + 1 + 1)) w (i + (d + 1)) ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w i := fun e =>
  hd (cancel1 n hpr (pw (ring (2 * (5 * n + 4) + 1 + 1)) w i) (pw (ring (2 * (5 * n + 4) + 1 + 1)) w (d + 1)) (pwnz n hpr w (w_ne_zero n w hw5) i) (by rw [← HasseCM.pw_add' (ring (2 * (5 * n + 4) + 1 + 1)) w i (d + 1)]; exact e))

theorem lg_val (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : ∀ i, i < 5 → lg n w (pw (ring (2 * (5 * n + 4) + 1 + 1)) w i) = i
  | 0, _ => by unfold lg; rw [ite_pos' _ _ rfl]
  | 1, _ => by
    have n1 := wk_ne_one n w hw1 hw5 1 1 0 rfl
    unfold lg
    rw [ite_neg' _ _ (wpow_ne n hpr w hw5 0 0 n1 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 1 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 0), ite_pos' _ _ rfl]
  | 2, _ => by
    have n1 := wk_ne_one n w hw1 hw5 1 1 0 rfl
    have n2 := wk_ne_one n w hw1 hw5 2 3 1 rfl
    unfold lg
    rw [ite_neg' _ _ (wpow_ne n hpr w hw5 0 1 n2 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 2 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 0), ite_neg' _ _ (wpow_ne n hpr w hw5 1 0 n1 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 2 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 1),
      ite_pos' _ _ rfl]
  | 3, _ => by
    have n1 := wk_ne_one n w hw1 hw5 1 1 0 rfl
    have n2 := wk_ne_one n w hw1 hw5 2 3 1 rfl
    have n3 := wk_ne_one n w hw1 hw5 3 2 1 rfl
    unfold lg
    rw [ite_neg' _ _ (wpow_ne n hpr w hw5 0 2 n3 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 3 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 0), ite_neg' _ _ (wpow_ne n hpr w hw5 1 1 n2 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 3 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 1),
      ite_neg' _ _ (wpow_ne n hpr w hw5 2 0 n1 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 3 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 2), ite_pos' _ _ rfl]
  | 4, _ => by
    have n1 := wk_ne_one n w hw1 hw5 1 1 0 rfl
    have n2 := wk_ne_one n w hw1 hw5 2 3 1 rfl
    have n3 := wk_ne_one n w hw1 hw5 3 2 1 rfl
    have n4 := wk_ne_one n w hw1 hw5 4 4 3 rfl
    unfold lg
    rw [ite_neg' _ _ (wpow_ne n hpr w hw5 0 3 n4 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 4 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 0), ite_neg' _ _ (wpow_ne n hpr w hw5 1 2 n3 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 4 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 1),
      ite_neg' _ _ (wpow_ne n hpr w hw5 2 1 n2 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 4 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 2), ite_neg' _ _ (wpow_ne n hpr w hw5 3 0 n1 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 4 ≠ pw (ring (2 * (5 * n + 4) + 1 + 1)) w 3)]
  | k + 5, hk => absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

theorem xN5 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (x : Zp (2 * (5 * n + 4) + 1 + 1)) (hx : x ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) :
    (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2)) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2))) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2))) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2))) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2)) = (ring (2 * (5 * n + 4) + 1 + 1)).one := by
  have e : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2)) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2))) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2))) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2))) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2)) = pw (ring (2 * (5 * n + 4) + 1 + 1)) (pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2)) 5 := by
    show _ = (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one _) _) _) _) _; rw [(ring (2 * (5 * n + 4) + 1 + 1)).one_mul]
  rw [e, TwoPower.pwpow, show (2 * n + 2) * 5 = 2 * (5 * n + 4) + 1 + 1 by lib_nat]
  exact unit_pow (2 * (5 * n + 4) + 1) hpr x hx

theorem exists_i (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) (hx : x ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) : ∃ i, i < 5 ∧ pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2) = pw (ring (2 * (5 * n + 4) + 1 + 1)) w i := by
  have p1 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 1 = w := (ring (2 * (5 * n + 4) + 1 + 1)).one_mul w
  have p2 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 2 = (ring (2 * (5 * n + 4) + 1 + 1)).mul w w := by show (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one w) w = _; rw [(ring (2 * (5 * n + 4) + 1 + 1)).one_mul]
  have p3 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 3 = (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w := by show (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one w) w) w = _; rw [(ring (2 * (5 * n + 4) + 1 + 1)).one_mul]
  have p4 : pw (ring (2 * (5 * n + 4) + 1 + 1)) w 4 = (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w := by show (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one w) w) w) w = _; rw [(ring (2 * (5 * n + 4) + 1 + 1)).one_mul]
  cases Quint1.five_cases n hpr w hw1 hw5 _ (xN5 n hpr x hx) with
  | inl h => exact ⟨0, Nat.zero_lt_succ 4, h⟩
  | inr h =>
    cases h with
    | inl h => exact ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3), by rw [h, p1]⟩
    | inr h =>
      cases h with
      | inl h => exact ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)), by rw [h, p2]⟩
      | inr h =>
        cases h with
        | inl h => exact ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))), by rw [h, p3]⟩
        | inr h => exact ⟨4, Nat.lt_succ_self 4, by rw [h, p4]⟩

theorem val_of (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) (hx : x ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) (i : Nat) (hi : i < 5) (h : pw (ring (2 * (5 * n + 4) + 1 + 1)) x (2 * n + 2) = pw (ring (2 * (5 * n + 4) + 1 + 1)) w i) :
    chi5 n w x = pw (Cyclo5.cyc5 LibInt.intR) zeta i := by
  unfold chi5
  rw [ite_neg' _ _ hx, h, lg_val n hpr w hw1 hw5 i hi]

theorem reduce (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : ∀ k, ∃ k', k' < 5 ∧ pw (ring (2 * (5 * n + 4) + 1 + 1)) w k = pw (ring (2 * (5 * n + 4) + 1 + 1)) w k' ∧ pw (Cyclo5.cyc5 LibInt.intR) zeta k = pw (Cyclo5.cyc5 LibInt.intR) zeta k'
  | 0 => ⟨0, Nat.zero_lt_succ 4, rfl, rfl⟩
  | k + 1 => by
    match reduce w hw5 k with
    | ⟨k', hk', e1, e2⟩ =>
      match k', hk' with
      | 0, _ => exact ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3), by show (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w = (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w; rw [e1], by show (Cyclo5.cyc5 LibInt.intR).mul _ zeta = (Cyclo5.cyc5 LibInt.intR).mul _ zeta; rw [e2]⟩
      | 1, _ => exact ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)), by show (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w = (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w; rw [e1], by show (Cyclo5.cyc5 LibInt.intR).mul _ zeta = (Cyclo5.cyc5 LibInt.intR).mul _ zeta; rw [e2]⟩
      | 2, _ => exact ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))), by show (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w = (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w; rw [e1], by show (Cyclo5.cyc5 LibInt.intR).mul _ zeta = (Cyclo5.cyc5 LibInt.intR).mul _ zeta; rw [e2]⟩
      | 3, _ => exact ⟨4, Nat.lt_succ_self 4, by show (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w = (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w; rw [e1], by show (Cyclo5.cyc5 LibInt.intR).mul _ zeta = (Cyclo5.cyc5 LibInt.intR).mul _ zeta; rw [e2]⟩
      | 4, _ => exact ⟨0, Nat.zero_lt_succ 4, by show (ring (2 * (5 * n + 4) + 1 + 1)).mul _ w = _; rw [e1]; exact w5 n w hw5, by show (Cyclo5.cyc5 LibInt.intR).mul _ zeta = _; rw [e2]; exact Quint3.z5 LibInt.intR⟩
      | j + 5, hj => exact absurd hj (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 j) h))

theorem chi5_zero (w : Zp (2 * (5 * n + 4) + 1 + 1)) : chi5 n w (ring (2 * (5 * n + 4) + 1 + 1)).zero = (Cyclo5.cyc5 LibInt.intR).zero := by unfold chi5; rw [ite_pos' _ _ rfl]

/-- **χ(xy) = χ(x)χ(y).** -/
theorem chi5_mul (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x y : Zp (2 * (5 * n + 4) + 1 + 1)) : chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (chi5 n w x) (chi5 n w y) := by
  by_cases hx : x = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [hx, zero_mul', chi5_zero]; exact (zero_mul' (Cyclo5.cyc5 LibInt.intR) _).symm
  by_cases hy : y = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [hy, mul_zero, chi5_zero]; exact (mul_zero (Cyclo5.cyc5 LibInt.intR) _).symm
  have hxy : (ring (2 * (5 * n + 4) + 1 + 1)).mul x y ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero := fun e => by
    cases G4Gen.mul_eq_zero (5 * n + 4) hpr _ _ e with
    | inl h => exact hx h
    | inr h => exact hy h
  match exists_i n hpr w hw1 hw5 x hx, exists_i n hpr w hw1 hw5 y hy with
  | ⟨i, hi, ei⟩, ⟨j, hj, ej⟩ =>
    match reduce n w hw5 (i + j) with
    | ⟨k, hk, e1, e2⟩ =>
      have hxyN : pw (ring (2 * (5 * n + 4) + 1 + 1)) ((ring (2 * (5 * n + 4) + 1 + 1)).mul x y) (2 * n + 2) = pw (ring (2 * (5 * n + 4) + 1 + 1)) w k := by
        rw [pw_mul, ei, ej, ← HasseCM.pw_add', e1]
      rw [val_of n hpr w hw1 hw5 _ hxy k hk hxyN, val_of n hpr w hw1 hw5 x hx i hi ei, val_of n hpr w hw1 hw5 y hy j hj ej, ← e2, HasseCM.pw_add']

/-- **χ(−1) = 1.** -/
theorem chi5_neg1 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) = (Cyclo5.cyc5 LibInt.intR).one := by
  have hne : (ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * (5 * n + 4) + 1) (by
    calc (ring (2 * (5 * n + 4) + 1 + 1)).one = (ring (2 * (5 * n + 4) + 1 + 1)).neg ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) := (neg_neg' (ring (2 * (5 * n + 4) + 1 + 1)) _).symm
      _ = (ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).zero := by rw [e]
      _ = (ring (2 * (5 * n + 4) + 1 + 1)).zero := by lib_ring)
  have h : pw (ring (2 * (5 * n + 4) + 1 + 1)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * n + 2) = pw (ring (2 * (5 * n + 4) + 1 + 1)) w 0 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by lib_nat, ← TwoPower.pwpow]
    rw [show pw (ring (2 * (5 * n + 4) + 1 + 1)) ((ring (2 * (5 * n + 4) + 1 + 1)).neg (ring (2 * (5 * n + 4) + 1 + 1)).one) 2 = (ring (2 * (5 * n + 4) + 1 + 1)).one by show (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul (ring (2 * (5 * n + 4) + 1 + 1)).one _) _ = _; lib_ring]
    exact CubicChar.pw_one'' (ring (2 * (5 * n + 4) + 1 + 1)) (n + 1)
  exact val_of n hpr w hw1 hw5 _ hne 0 (Nat.zero_lt_succ 4) h

theorem int5 (d : Int) (h : 5 * d = 0) : d = 0 := by
  cases LibInt.int_noZD _ _ h with
  | inl h5 => exact absurd (Int.ofNat.inj (h5 : Int.ofNat 5 = Int.ofNat 0)) (fun e => Nat.noConfusion e)
  | inr h' => exact h'

/-- **ζS = S ⇒ S = 0** in ℤ[ζ₅]. -/
theorem zeta_fix : ∀ S : Int × Int × Int × Int, (Cyclo5.cyc5 LibInt.intR).mul zeta S = S → S = (Cyclo5.cyc5 LibInt.intR).zero
  | (a, b, c, d), h => by
    have h0 : ((Cyclo5.cyc5 LibInt.intR).mul zeta (a, b, c, d)).1 = a := congrArg (fun s => s.1) h
    have h1 : ((Cyclo5.cyc5 LibInt.intR).mul zeta (a, b, c, d)).2.1 = b := congrArg (fun s => s.2.1) h
    have h2 : ((Cyclo5.cyc5 LibInt.intR).mul zeta (a, b, c, d)).2.2.1 = c := congrArg (fun s => s.2.2.1) h
    have h3 : ((Cyclo5.cyc5 LibInt.intR).mul zeta (a, b, c, d)).2.2.2 = d := congrArg (fun s => s.2.2.2) h
    change (((0 * a) + (-(((1 * d) + (0 * c)) + (0 * b)))) + ((0 * d) + (0 * c))) = a at h0
    change ((((0 * b) + (1 * a)) + (-(((1 * d) + (0 * c)) + (0 * b)))) + (0 * d)) = b at h1
    change ((((0 * c) + (1 * b)) + (0 * a)) + (-(((1 * d) + (0 * c)) + (0 * b)))) = c at h2
    change (((((0 * d) + (1 * c)) + (0 * b)) + (0 * a)) + (-(((1 * d) + (0 * c)) + (0 * b)))) = d at h3
    have f0 : a + d = 0 := by rw [← h0]; lib_int
    have f1 : a + -d = b := by rw [← h1]; lib_int
    have f2 : b + -d = c := by rw [← h2]; lib_int
    have f3 : c + -d = d := (show c + -d = (((((0 * d) + (1 * c)) + (0 * b)) + (0 * a)) + (-(((1 * d) + (0 * c)) + (0 * b)))) by lib_int).trans h3
    have h5 : 5 * d = 0 := by
      rw [show (5 : Int) * d = (d + -(c + -d)) + (c + -(b + -d)) + (b + -(a + -d)) + (a + d) by lib_int, f3, f2, f1, f0]; lib_int
    have hd : d = 0 := int5 d h5
    have ha : a = 0 := by
      calc a = (a + d) + -d := by lib_int
        _ = 0 := by rw [f0, hd]; lib_int
    have hb : b = 0 := by
      calc b = a + -d := f1.symm
        _ = 0 := by rw [ha, hd]; lib_int
    have hc : c = 0 := by
      calc c = b + -d := f2.symm
        _ = 0 := by rw [hb, hd]; lib_int
    rw [ha, hb, hc, hd]; rfl

theorem iter (u S : Int × Int × Int × Int) (h : (Cyclo5.cyc5 LibInt.intR).mul u S = S) : ∀ k, (Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) u k) S = S
  | 0 => (Cyclo5.cyc5 LibInt.intR).one_mul S
  | k + 1 => by
    show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) u k) u) S = S
    rw [(Cyclo5.cyc5 LibInt.intR).mul_assoc, h, iter u S h k]

/-- **Σ_x χ(x) = 0.** -/
theorem chi5_sum (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sumK (Cyclo5.cyc5 LibInt.intR) (chi5 n w) (CMInert.allZ (2 * (5 * n + 4) + 1 + 1) ((2 * (5 * n + 4) + 1 + 1) + 1)) = (Cyclo5.cyc5 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (2 * (5 * n + 4) + 1) hpr (2 * n + 1) (by rw [show 2 * (5 * n + 4) + 1 = (2 * n + 1 + 1) + (8 * n + 7) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := reindex (Cyclo5.cyc5 LibInt.intR) _ (CMInert.complete_allZ (2 * (5 * n + 4) + 1 + 1) (Cyclo5.cyc5 LibInt.intR)) ((ring (2 * (5 * n + 4) + 1 + 1)).mul x0) ((ring (2 * (5 * n + 4) + 1 + 1)).mul (pw (ring (2 * (5 * n + 4) + 1 + 1)) x0 (2 * (5 * n + 4) + 1)))
      (fun x => by rw [← (ring (2 * (5 * n + 4) + 1 + 1)).mul_assoc, inv_exists (2 * (5 * n + 4) + 1) hpr x0 hx0, (ring (2 * (5 * n + 4) + 1 + 1)).one_mul])
      (fun y => by rw [← (ring (2 * (5 * n + 4) + 1 + 1)).mul_assoc, (ring (2 * (5 * n + 4) + 1 + 1)).mul_comm x0, inv_exists (2 * (5 * n + 4) + 1) hpr x0 hx0, (ring (2 * (5 * n + 4) + 1 + 1)).one_mul]) (chi5 n w)
    have e : sumK (Cyclo5.cyc5 LibInt.intR) (fun x => chi5 n w ((ring (2 * (5 * n + 4) + 1 + 1)).mul x0 x)) (CMInert.allZ (2 * (5 * n + 4) + 1 + 1) ((2 * (5 * n + 4) + 1 + 1) + 1))
        = (Cyclo5.cyc5 LibInt.intR).mul (chi5 n w x0) (sumK (Cyclo5.cyc5 LibInt.intR) (chi5 n w) (CMInert.allZ (2 * (5 * n + 4) + 1 + 1) ((2 * (5 * n + 4) + 1 + 1) + 1))) := by
      rw [mul_sumK]
      exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun x => chi5_mul n hpr w hw1 hw5 x0 x) _
    rw [e] at hre
    generalize sumK (Cyclo5.cyc5 LibInt.intR) (chi5 n w) (CMInert.allZ (2 * (5 * n + 4) + 1 + 1) ((2 * (5 * n + 4) + 1 + 1) + 1)) = S at hre ⊢
    match exists_i n hpr w hw1 hw5 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      rw [val_of n hpr w hw1 hw5 x0 hx0 i hi ei] at hre
      match i, hi with
      | 0, _ => exact absurd ei hn
      | 1, _ =>
        have h := iter _ S hre 1
        rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) zeta (1 * 1) = zeta from (Cyclo5.cyc5 LibInt.intR).one_mul zeta] at h
        exact zeta_fix S h
      | 2, _ =>
        have h := iter _ S hre 3
        rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) zeta (2 * 3) = zeta from (Quint3.zt_mod LibInt.intR 1 1).trans ((Cyclo5.cyc5 LibInt.intR).one_mul zeta)] at h
        exact zeta_fix S h
      | 3, _ =>
        have h := iter _ S hre 2
        rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) zeta (3 * 2) = zeta from (Quint3.zt_mod LibInt.intR 1 1).trans ((Cyclo5.cyc5 LibInt.intR).one_mul zeta)] at h
        exact zeta_fix S h
      | 4, _ =>
        have h := iter _ S hre 4
        rw [TwoPower.pwpow, show pw (Cyclo5.cyc5 LibInt.intR) zeta (4 * 4) = zeta from (Quint3.zt_mod LibInt.intR 3 1).trans ((Cyclo5.cyc5 LibInt.intR).one_mul zeta)] at h
        exact zeta_fix S h
      | k + 5, hk => exact absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

end Quint4

#print axioms Quint4.w5
#print axioms Quint4.wfix
#print axioms Quint4.wk_ne_one
#print axioms Quint4.w_ne_zero
#print axioms Quint4.pwnz
#print axioms Quint4.cancel1
#print axioms Quint4.wpow_ne
#print axioms Quint4.lg_val
#print axioms Quint4.xN5
#print axioms Quint4.exists_i
#print axioms Quint4.val_of
#print axioms Quint4.reduce
#print axioms Quint4.chi5_zero
#print axioms Quint4.chi5_mul
#print axioms Quint4.chi5_neg1
#print axioms Quint4.int5
#print axioms Quint4.zeta_fix
#print axioms Quint4.iter
#print axioms Quint4.chi5_sum
