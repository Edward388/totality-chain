/-
  lib/TowMonE.lean — T46 shared library: the coefficient of a monomial at the exponents of another monomial is 1 when
  the exponents agree and 0 otherwise (fifth part of path (a) of the open step L-WITTPOLY; lib/TowMonK, lib/PolWTrim).
    subL_lo, subL_hi              subL lowers e (k + i) by s_i and keeps the indices below k
    geqL_le, geqL_of              geqL e s k ↔ s_i ≤ e (k + i) for all i
    zb_zero, zb_of                zb m f ↔ f j = 0 for all j < m
    coefT_mon_same                coefT (X^s) (expo t) = 1 when s, t have the same exponents
    coefT_mon_diff                coefT (X^s) (expo t) = 0 when some exponent differs  (|s|, |t| ≤ m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TowMonK
import lib.PolWTrim

namespace LibTowMonE
open DetChain LibRing LibZp LibFrobTower LibTowCoef LibTowMon LibTowMonK LibPolWEval LibPolWTrim

theorem subL_lo : ∀ (s : List Nat) (k : Nat) (e : Nat → Nat) (j : Nat), j < k → subL e s k j = e j
  | [], _, _, _, _ => rfl
  | a :: s, k, e, j, h => by
    show subL (setE e k (e k - a)) s (k + 1) j = e j
    rw [subL_lo s (k + 1) _ j (Nat.lt_succ_of_lt h)]
    exact setE_ne e k _ j (beq_lt' j k h)

theorem subL_hi : ∀ (s : List Nat) (k : Nat) (e : Nat → Nat) (i : Nat), subL e s k (k + i) = e (k + i) - expo s i
  | [], _, _, _ => (Nat.sub_zero _).symm
  | a :: s, k, e, 0 => by
    show subL (setE e k (e k - a)) s (k + 1) k = e k - a
    rw [subL_lo s (k + 1) _ k (Nat.lt_succ_self k), setE_self]
  | a :: s, k, e, i + 1 => by
    show subL (setE e k (e k - a)) s (k + 1) (k + (i + 1)) = e (k + (i + 1)) - expo s i
    rw [show k + (i + 1) = (k + 1) + i by lib_nat, subL_hi s (k + 1) _ i]
    rw [setE_ne e k _ _ (beq_lt k (k + 1 + i) (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _)))]

theorem geqL_le : ∀ (s : List Nat) (k : Nat) (e : Nat → Nat), geqL e s k = true → ∀ i, expo s i ≤ e (k + i)
  | [], _, _, _, _ => Nat.zero_le _
  | a :: s, k, e, h, i => by
    cases ha : Nat.ble a (e k) with
    | false =>
      have : geqL e (a :: s) k = false := by show (Nat.ble a (e k) && _) = false; rw [ha]; rfl
      rw [this] at h; exact Bool.noConfusion h
    | true =>
      have h2 : geqL e s (k + 1) = true := by
        have : geqL e (a :: s) k = geqL e s (k + 1) := by show (Nat.ble a (e k) && _) = _; rw [ha]; rfl
        rw [← this]; exact h
      cases i with
      | zero => exact Nat.le_of_ble_eq_true ha
      | succ i =>
        have := geqL_le s (k + 1) e h2 i
        rw [show k + 1 + i = k + (i + 1) by lib_nat] at this
        exact this

theorem geqL_of : ∀ (s : List Nat) (k : Nat) (e : Nat → Nat), (∀ i, expo s i ≤ e (k + i)) → geqL e s k = true
  | [], _, _, _ => rfl
  | a :: s, k, e, h => by
    show (Nat.ble a (e k) && geqL e s (k + 1)) = true
    have h0 : Nat.ble a (e k) = true := Nat.ble_eq_true_of_le (h 0)
    rw [h0, geqL_of s (k + 1) e (fun i => by
      have := h (i + 1)
      rw [show k + (i + 1) = k + 1 + i by lib_nat] at this
      exact this)]
    rfl

theorem zb_zero : ∀ (m : Nat) (f : Nat → Nat), zb m f = true → ∀ j, j < m → f j = 0
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, f, h, j, hj => by
    cases hb : Nat.beq (f m) 0 with
    | false =>
      have : zb (m + 1) f = false := by show (Nat.beq (f m) 0 && _) = false; rw [hb]; rfl
      rw [this] at h; exact Bool.noConfusion h
    | true =>
      have h2 : zb m f = true := by
        have : zb (m + 1) f = zb m f := by show (Nat.beq (f m) 0 && _) = _; rw [hb]; rfl
        rw [← this]; exact h
      cases Nat.lt_or_ge j m with
      | inl hl => exact zb_zero m f h2 j hl
      | inr hg =>
        rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hg]
        exact Nat.eq_of_beq_eq_true hb

theorem zb_of : ∀ (m : Nat) (f : Nat → Nat), (∀ j, j < m → f j = 0) → zb m f = true
  | 0, _, _ => rfl
  | m + 1, f, h => by
    show (Nat.beq (f m) 0 && zb m f) = true
    rw [h m (Nat.lt_succ_self m), zb_of m f (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    rfl

theorem expo_ge : ∀ (s : List Nat) (j : Nat), s.length ≤ j → expo s j = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: s, j + 1, h => expo_ge s j (Nat.le_of_succ_le_succ h)

theorem add_sub_l : ∀ (s d : Nat), (s + d) - s = d
  | 0, d => by rw [Nat.zero_add, Nat.sub_zero]
  | s + 1, d => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub_l s d

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **Same exponents: coefficient 1.** -/
theorem coefT_mon_same (m : Nat) (s t : List Nat) (hs : s.length ≤ m) (h : ∀ j, expo s j = expo t j) :
    coefT hp m (monK (tw hp m).K (fun j => vr hp m j) s 0) (expo t) = 1 := by
  rw [coefT_monK1 hp m s hs]
  rw [geqL_of s 0 (expo t) (fun i => by rw [Nat.zero_add, h i]; exact Nat.le_refl _)]
  rw [zb_of m _ (fun j _ => by
    have := subL_hi s 0 (expo t) j
    rw [Nat.zero_add] at this
    rw [this, h j]; exact Nat.sub_self _)]
  rfl

/-- **Different exponents: coefficient 0.** -/
theorem coefT_mon_diff (m : Nat) (s t : List Nat) (hs : s.length ≤ m) (ht : t.length ≤ m)
    (j0 : Nat) (h : expo s j0 ≠ expo t j0) :
    coefT hp m (monK (tw hp m).K (fun j => vr hp m j) s 0) (expo t) = 0 := by
  rw [coefT_monK1 hp m s hs]
  cases hg : geqL (expo t) s 0 with
  | false => rfl
  | true =>
    have hle := geqL_le s 0 (expo t) hg j0
    rw [Nat.zero_add] at hle
    have hj0 : j0 < m := by
      cases Nat.lt_or_ge j0 m with
      | inl hl => exact hl
      | inr hge => exact absurd ((expo_ge s j0 (Nat.le_trans hs hge)).trans (expo_ge t j0 (Nat.le_trans ht hge)).symm) h
    cases hz : zb m (subL (expo t) s 0) with
    | false => rfl
    | true =>
      have h0 := zb_zero m _ hz j0 hj0
      have := subL_hi s 0 (expo t) j0
      rw [Nat.zero_add] at this
      rw [this] at h0
      match Nat.le.dest hle with
      | ⟨d, hd⟩ =>
        rw [← hd, add_sub_l] at h0
        rw [h0, Nat.add_zero] at hd
        exact absurd hd h

end LibTowMonE

#print axioms LibTowMonE.subL_lo
#print axioms LibTowMonE.subL_hi
#print axioms LibTowMonE.geqL_le
#print axioms LibTowMonE.geqL_of
#print axioms LibTowMonE.zb_zero
#print axioms LibTowMonE.zb_of
#print axioms LibTowMonE.expo_ge
#print axioms LibTowMonE.add_sub_l
#print axioms LibTowMonE.coefT_mon_same
#print axioms LibTowMonE.coefT_mon_diff
