/-
  lib/acc/AccW60d3or.lean — T46 shared library, P vs NP cell 5' (round 1042, wall W60d3or closed in tower form).
  Chattopadhyay–Goyal–Pudlak–Therien (FOCS 2006, Thm 3 with d = 2; Lemma 16 read in the original, cgpt.txt 696-800)
  for OR_n, in this library's form: hash families instead of random sets, the linear Davenport bound instead of
  exponential sums. Degree bands (D (k+1), D k] of a non-increasing sequence share the bottom wires (band_one,
  band_ind, bands_sum), so one of M >= 2 L bands has at most W_b / M wires (pick, all_big, band_pick: decidable search).
  At that band AccDep3Band.dep3_band with J = 80 L (1 + D (k+1)) + 2 contradicts W_b, W_m <= L n under the tower
  condition 80 L 2^J <= D k + 1, 160 2^J <= n (w60d3or). With D a tower of height 2 L this is W_b + W_m >= n log* n / c.
    band_one, band_ind, bands_sum, pick, all_big, band_pick, w60d3or
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep3Band
namespace LibAccW60d3or
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le gsum_mul)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccDep2Wire (Ns)
open LibAccDep3Fail (dg Big Sm Band)

/-- at most one band of a decreasing sequence contains d. -/
theorem band_one (D : Nat → Nat) (hD : ∀ k, D (k + 1) ≤ D k) (d : Nat) :
    ∀ m, gsum (fun k => ind (Nat.blt (D (k + 1)) d && Nat.ble d (D k))) m ≤ ind (Nat.blt (D m) d)
  | 0 => Nat.zero_le _
  | m + 1 => by
    have ih := band_one D hD d m
    show gsum (fun k => ind (Nat.blt (D (k + 1)) d && Nat.ble d (D k))) m + ind (Nat.blt (D (m + 1)) d && Nat.ble d (D m))
      ≤ ind (Nat.blt (D (m + 1)) d)
    cases e : Nat.blt (D m) d with
    | true =>
      have l : D m < d := Nat.le_of_ble_eq_true e
      have e1 : Nat.ble d (D m) = false := by
        cases e2 : Nat.ble d (D m) with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true e2) (Nat.not_le_of_gt l)
      have e3 : Nat.blt (D (m + 1)) d = true := Nat.ble_eq_true_of_le (Nat.lt_of_le_of_lt (hD m) l)
      rw [e1, e3]
      rw [e] at ih
      exact ih
    | false =>
      rw [e] at ih
      have z : gsum (fun k => ind (Nat.blt (D (k + 1)) d && Nat.ble d (D k))) m = 0 := Nat.le_zero.mp ih
      rw [z, Nat.zero_add]
      cases Nat.blt (D (m + 1)) d <;> cases Nat.ble d (D m) <;> decide

theorem band_ind (n Dlo Dhi : Nat) (ab : Nat → Nat → Nat) (t : Nat) :
    cond (Band n Dlo Dhi ab t) (dg n ab t) 0 = dg n ab t * ind (Nat.blt Dlo (dg n ab t) && Nat.ble (dg n ab t) Dhi) := by
  show cond (!(Nat.blt Dhi (dg n ab t)) && !(Nat.ble (dg n ab t) Dlo)) (dg n ab t) 0 = _
  generalize dg n ab t = d
  cases e1 : Nat.blt Dhi d <;> cases e2 : Nat.ble d Dlo
  · have a : Nat.blt Dlo d = true := by
      cases e3 : Nat.blt Dlo d with
      | true => rfl
      | false =>
        exfalso
        match Nat.lt_or_ge Dlo d with
        | .inl l =>
          have q : Nat.blt Dlo d = true := Nat.ble_eq_true_of_le l
          rw [q] at e3; exact Bool.noConfusion e3
        | .inr g => rw [Nat.ble_eq_true_of_le g] at e2; exact Bool.noConfusion e2
    have b : Nat.ble d Dhi = true := by
      match Nat.lt_or_ge Dhi d with
      | .inl l =>
        have q : Nat.blt Dhi d = true := Nat.ble_eq_true_of_le l
        rw [q] at e1; exact Bool.noConfusion e1
      | .inr g => exact Nat.ble_eq_true_of_le g
    rw [a, b]; show d = d * 1; rw [Nat.mul_one]
  · have a : Nat.blt Dlo d = false := by
      cases e3 : Nat.blt Dlo d with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e2) (Nat.not_le_of_gt (Nat.le_of_ble_eq_true e3))
    rw [a]; show 0 = d * 0; rw [Nat.mul_zero]
  · have b : Nat.ble d Dhi = false := by
      cases e3 : Nat.ble d Dhi with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e3) (Nat.not_le_of_gt (Nat.le_of_ble_eq_true e1))
    rw [b]; cases Nat.blt Dlo d <;> (show 0 = d * 0; rw [Nat.mul_zero])
  · have a : Nat.blt Dlo d = false := by
      cases e3 : Nat.blt Dlo d with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e2) (Nat.not_le_of_gt (Nat.le_of_ble_eq_true e3))
    rw [a]; show 0 = d * 0; rw [Nat.mul_zero]

/-- **Bands share the bottom wires:** the band wires over m bands of a decreasing sequence sum to at most W_b. -/
theorem bands_sum (n R : Nat) (ab : Nat → Nat → Nat) (D : Nat → Nat) (hD : ∀ k, D (k + 1) ≤ D k) (m : Nat) :
    gsum (fun k => gsum (fun t => cond (Band n (D (k + 1)) (D k) ab t) (dg n ab t) 0) R) m ≤ gsum (fun t => dg n ab t) R := by
  rw [gsum_swap]
  refine gsum_le _ _ R (fun t _ => ?_)
  rw [gsum_congr _ (fun k => dg n ab t * ind (Nat.blt (D (k + 1)) (dg n ab t) && Nat.ble (dg n ab t) (D k))) m
    (fun k _ => band_ind n (D (k + 1)) (D k) ab t), gsum_mul]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (band_one D hD (dg n ab t) m)) ?_
  generalize dg n ab t = d
  cases Nat.blt (D m) d
  · exact Nat.zero_le _
  · show d * 1 ≤ d; rw [Nat.mul_one]; exact Nat.le_refl d

/-- a band with few wires (decidable search, no choice). -/
theorem pick (E : Nat → Nat) (M W : Nat) : ∀ m, (∃ k, k < m ∧ M * E k ≤ W) ∨ (∀ k, k < m → W < M * E k)
  | 0 => .inr (fun k h => absurd h (Nat.not_lt_zero k))
  | m + 1 =>
    match pick E M W m with
    | .inl ⟨k, hk, h⟩ => .inl ⟨k, Nat.lt_succ_of_lt hk, h⟩
    | .inr h =>
      match Nat.lt_or_ge W (M * E m) with
      | .inl l => .inr (fun k hk => match Nat.lt_or_ge k m with
        | .inl l2 => h k l2
        | .inr g => by rw [Nat.le_antisymm (Nat.le_of_lt_succ hk) g]; exact l)
      | .inr g => .inl ⟨m, Nat.lt_succ_self m, g⟩

theorem all_big (E : Nat → Nat) (M W : Nat) : ∀ m, (∀ k, k < m → W < M * E k) → m * W + m ≤ M * gsum E m
  | 0, _ => by show 0 * W + 0 ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
  | m + 1, h => by
    have ih := all_big E M W m (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hm := h m (Nat.lt_succ_self m)
    show (m + 1) * W + (m + 1) ≤ M * (gsum E m + E m)
    rw [Nat.left_distrib]
    have e : (m + 1) * W + (m + 1) = (m * W + m) + (W + 1) := by lib_nat
    rw [e]
    exact Nat.add_le_add ih hm

theorem band_pick (E : Nat → Nat) (W m : Nat) (hm : 0 < m) (hs : gsum E m ≤ W) : ∃ k, k < m ∧ m * E k ≤ W := by
  match pick E m W m with
  | .inl h => exact h
  | .inr h =>
    have a := all_big E m W m h
    have b := Nat.le_trans a (Nat.mul_le_mul_left m hs)
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hm) b) (Nat.lt_irrefl _)

/-- **W60d3or: superlinear wires for OR_n at depth 3 (CGPT Thm 3, d = 2, for OR, in this library's form).**
    Let D be a non-increasing sequence of degree thresholds with the tower condition
    80 L 2^(80 L (1 + D (k+1)) + 2) <= D k + 1 and 160 2^(80 L (1 + D (k+1)) + 2) <= n for the first M >= 2 L bands.
    Then no depth-3 MOD_6 circuit (any output map) computing OR_n on n = m + 1 inputs has at most L n bottom wires and
    at most L n middle wires. -/
theorem w60d3or (m R r L M : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool) (D : Nat → Nat)
    (hL : 0 < L) (hM : 2 * L ≤ M) (hD : ∀ k, D (k + 1) ≤ D k)
    (hD2 : ∀ k, k < M → 80 * L * 2 ^ (80 * L * (1 + D (k + 1)) + 2) ≤ D k + 1)
    (hn : ∀ k, k < M → 160 * 2 ^ (80 * L * (1 + D (k + 1)) + 2) ≤ m + 1)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv (m + 1) ab hb t x) = LibAccDavCover.anyT x (m + 1))
    (hWb : gsum (fun t => dg (m + 1) ab t) R ≤ L * (m + 1))
    (hWm : gsum (fun i => cX (Ns w i) R) r ≤ L * (m + 1)) : False := by
  have Mpos : 0 < M := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hL) hM
  obtain ⟨k, hk, hE⟩ := band_pick (fun k => gsum (fun t => cond (Band (m + 1) (D (k + 1)) (D k) ab t) (dg (m + 1) ab t) 0) R)
    _ M Mpos (bands_sum (m + 1) R ab D hD M)
  generalize hEk : gsum (fun t => cond (Band (m + 1) (D (k + 1)) (D k) ab t) (dg (m + 1) ab t) 0) R = E at hE
  generalize hWbv : gsum (fun t => dg (m + 1) ab t) R = Wb at hE hWb
  have bc := LibAccDep3Scale.big_cnt (m + 1) R (D k) ab
  rw [hWbv] at bc
  generalize hB : cntS (Big (m + 1) (D k) ab) R = B at bc
  have hJ1 : 80 * B * 2 ^ (80 * L * (1 + D (k + 1)) + 2) ≤ m + 1 := by
    have q : (80 * B * 2 ^ (80 * L * (1 + D (k + 1)) + 2)) * (D k + 1) ≤ (m + 1) * (D k + 1) := by
      have s1 : (80 * B * 2 ^ (80 * L * (1 + D (k + 1)) + 2)) * (D k + 1) =
          80 * 2 ^ (80 * L * (1 + D (k + 1)) + 2) * (B * (D k + 1)) := by
        generalize 2 ^ (80 * L * (1 + D (k + 1)) + 2) = p; lib_nat
      rw [s1]
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans bc hWb)) ?_
      have s2 : 80 * 2 ^ (80 * L * (1 + D (k + 1)) + 2) * (L * (m + 1)) =
          (80 * L * 2 ^ (80 * L * (1 + D (k + 1)) + 2)) * (m + 1) := by
        generalize 2 ^ (80 * L * (1 + D (k + 1)) + 2) = p; lib_nat
      rw [s2, Nat.mul_comm (m + 1) (D k + 1)]
      exact Nat.mul_le_mul_right _ (hD2 k hk)
    exact Nat.le_of_mul_le_mul_right q (Nat.succ_pos _)
  have hJ : 8 * (5 * (B + 2)) * 2 ^ (80 * L * (1 + D (k + 1)) + 2) ≤ m + 1 := by
    have t := Nat.add_le_add hJ1 (hn k hk)
    have e : 80 * B * 2 ^ (80 * L * (1 + D (k + 1)) + 2) + 160 * 2 ^ (80 * L * (1 + D (k + 1)) + 2) =
        2 * (8 * (5 * (B + 2)) * 2 ^ (80 * L * (1 + D (k + 1)) + 2)) := by
      generalize 2 ^ (80 * L * (1 + D (k + 1)) + 2) = p; lib_nat
    rw [e, show m + 1 + (m + 1) = 2 * (m + 1) by lib_nat] at t
    exact Nat.le_of_mul_le_mul_left t (by decide)
  have main := LibAccDep3Band.dep3_band m R r (D (k + 1)) (D k) (80 * L * (1 + D (k + 1)) + 2) ab hb w h T ?_ hc
  · rw [hEk, hWbv] at main
    have h2E : 2 * E ≤ m + 1 := by
      have a : L * (2 * E) ≤ L * (m + 1) := by
        refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_right E hM) (Nat.le_trans hE hWb))
        lib_nat
      exact Nat.le_of_mul_le_mul_left a hL
    have b1 : 80 * (Wb + D (k + 1) * gsum (fun i => cX (Ns w i) R) r) ≤
        80 * (L * (m + 1) + D (k + 1) * (L * (m + 1))) :=
      Nat.mul_le_mul_left 80 (Nat.add_le_add hWb (Nat.mul_le_mul_left _ hWm))
    have b2 : 2 * E * (80 * L * (1 + D (k + 1)) + 2) ≤ (m + 1) * (80 * L * (1 + D (k + 1)) + 2) :=
      Nat.mul_le_mul_right _ h2E
    have tot := Nat.le_trans main (Nat.add_le_add (Nat.add_le_add_right b1 _) b2)
    generalize D (k + 1) = d at tot
    have e1 : 2 * (m + 1) * (80 * L * (1 + d) + 2) = (2 * (m + 1) * (80 * L * (1 + d)) + 3 * (m + 1)) + (m + 1) := by lib_nat
    have e2 : 80 * (L * (m + 1) + d * (L * (m + 1))) + (m + 1) + (m + 1) * (80 * L * (1 + d) + 2) =
        2 * (m + 1) * (80 * L * (1 + d)) + 3 * (m + 1) := by lib_nat
    rw [e1, e2] at tot
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) tot) (Nat.lt_irrefl _)
  · rw [hB]
    exact hJ

end LibAccW60d3or

#print axioms LibAccW60d3or.band_one
#print axioms LibAccW60d3or.band_ind
#print axioms LibAccW60d3or.bands_sum
#print axioms LibAccW60d3or.pick
#print axioms LibAccW60d3or.all_big
#print axioms LibAccW60d3or.band_pick
#print axioms LibAccW60d3or.w60d3or
