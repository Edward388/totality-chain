/-
  ym/WilsonTuran — T45, G51: the truncated Wilson weight has log-concave a_n = c_n/(n+1) (Turán at every truncation).
  Natural-number part: anti-diagonal sums aw (the window form of HeatPair.anti), peeling the vanishing ends of a
  truncated kernel, and the comparison with TuranWin.win.
    aw f a b len = Σ_{i<len} f(a+i, b+len−1−i)
    antiN_aw      antiN f T = aw f 0 0 (T+1)
    aw_ws         on an anti-diagonal j+k = T where f j k = h j:  aw f a b len = ws h a len
    gF / gG       truncated Turán kernels  [j<K ∧ k<K]·C(j+k,j)·C(j+k+2ν+2, ν+1+j)  (resp. ν+j)
    anti_turan    antiN gG T ≤ antiN gF T   for every T
  Lean 4 core only, no axioms.
-/
import ym.TuranWin

namespace WilsonTuran

open LibBinom TuranCoef TuranWin

/-- Nat anti-diagonal sum, same recursion as HeatPair.anti -/
def antiN (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => f 0 0
  | T + 1 => f 0 (T + 1) + antiN (fun j k => f (j + 1) k) T

/-- window anti-diagonal sum Σ_{i<len} f(a+i, b+len−1−i) -/
def aw (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | a, b, len + 1 => f a (b + len) + aw f (a + 1) b len

theorem aw_shift (f : Nat → Nat → Nat) : ∀ len a b, aw f (a + 1) b len = aw (fun j k => f (j + 1) k) a b len
  | 0, _, _ => rfl
  | len + 1, a, b => by
    show f (a + 1) (b + len) + aw f (a + 1 + 1) b len = f (a + 1) (b + len) + aw (fun j k => f (j + 1) k) (a + 1) b len
    rw [aw_shift f len (a + 1) b]

theorem antiN_aw : ∀ T (f : Nat → Nat → Nat), antiN f T = aw f 0 0 (T + 1)
  | 0, f => by show f 0 0 = f 0 (0 + 0) + 0; rfl
  | T + 1, f => by
    show f 0 (T + 1) + antiN (fun j k => f (j + 1) k) T = f 0 (0 + (T + 1)) + aw f (0 + 1) 0 (T + 1)
    rw [antiN_aw T, aw_shift, Nat.zero_add]

theorem aw_ends (f : Nat → Nat → Nat) : ∀ len a b, aw f a b (len + 2) = f a (b + len + 1) + aw f (a + 1) (b + 1) len + f (a + len + 1) b
  | 0, a, b => by
    show f a (b + 1) + (f (a + 1) (b + 0) + 0) = f a (b + 0 + 1) + 0 + f (a + 0 + 1) b
    rfl
  | len + 1, a, b => by
    show f a (b + (len + 2)) + aw f (a + 1) b (len + 2) = f a (b + (len + 1) + 1) + (f (a + 1) (b + 1 + len) + aw f (a + 1 + 1) (b + 1) len) + f (a + (len + 1) + 1) b
    rw [aw_ends f len (a + 1) b, show b + (len + 2) = b + (len + 1) + 1 from rfl, show b + len + 1 = b + 1 + len by lib_nat,
      show a + 1 + len + 1 = a + (len + 1) + 1 by lib_nat]
    lib_nat

/-- on an anti-diagonal where f j k = h j (inside the window j ≥ a, k ≥ b), the window sum is TuranWin.ws -/
theorem aw_ws (f : Nat → Nat → Nat) (h : Nat → Nat) (T : Nat) :
    ∀ len a b, (∀ j k, j + k = T → a ≤ j → b ≤ k → f j k = h j) → a + b + len = T + 1 → aw f a b len = ws h a len
  | 0, _, _, _, _ => rfl
  | len + 1, a, b, hf, hab => by
    show f a (b + len) + aw f (a + 1) b len = h a + ws h (a + 1) len
    rw [hf a (b + len) (by apply Nat.succ.inj; show a + (b + len) + 1 = T + 1; rw [← hab]; lib_nat) (Nat.le_refl a)
        (LibNatLe.le_of_eq_add rfl),
      aw_ws f h T len (a + 1) b (fun j k hjk hj hk => hf j k hjk (Nat.le_of_succ_le hj) hk) (by rw [← hab]; lib_nat)]

/-- all terms vanish ⇒ the window sum is 0 -/
theorem aw_zero (f : Nat → Nat → Nat) (T : Nat) (hz : ∀ j k, j + k = T → f j k = 0) :
    ∀ len a b, a + b + len = T + 1 → aw f a b len = 0
  | 0, _, _, _ => rfl
  | len + 1, a, b, hab => by
    show f a (b + len) + aw f (a + 1) b len = 0
    rw [hz a (b + len) (by apply Nat.succ.inj; show a + (b + len) + 1 = T + 1; rw [← hab]; lib_nat),
      aw_zero f T hz len (a + 1) b (by rw [← hab]; lib_nat)]

/-- peeling vanishing ends -/
theorem peel (f : Nat → Nat → Nat) (K : Nat) (hz1 : ∀ j k, K ≤ j → f j k = 0) (hz2 : ∀ j k, K ≤ k → f j k = 0) (len : Nat) :
    ∀ r a, K ≤ a + r + len → aw f a a (len + 2 * r) = aw f (a + r) (a + r) len
  | 0, a, _ => rfl
  | r + 1, a, hK => by
    have hK' : K ≤ a + len + 2 * r + 1 := Nat.le_trans hK (LibNatLe.le_of_eq_add (show a + len + 2 * r + 1 = a + (r + 1) + len + r by lib_nat))
    rw [show len + 2 * (r + 1) = (len + 2 * r) + 2 by lib_nat, aw_ends,
      hz2 a (a + (len + 2 * r) + 1) (by rw [show a + (len + 2 * r) + 1 = a + len + 2 * r + 1 by lib_nat]; exact hK'),
      hz1 (a + (len + 2 * r) + 1) a (by rw [show a + (len + 2 * r) + 1 = a + len + 2 * r + 1 by lib_nat]; exact hK'),
      peel f K hz1 hz2 len r (a + 1) (by rw [show a + 1 + r + len = a + (r + 1) + len by lib_nat]; exact hK),
      show a + 1 + r = a + (r + 1) by lib_nat]
    lib_nat

/-- truncated Turán kernels -/
def gF (K ν j k : Nat) : Nat := if j < K then (if k < K then C (j + k) j * C (j + k + 2 * ν + 2) (ν + 1 + j) else 0) else 0
def gG (K ν j k : Nat) : Nat := if j < K then (if k < K then C (j + k) j * C (j + k + 2 * ν + 2) (ν + j) else 0) else 0

theorem gF_in (K ν j k : Nat) (hj : j < K) (hk : k < K) : gF K ν j k = C (j + k) j * C (j + k + 2 * ν + 2) (ν + 1 + j) := by
  unfold gF; rw [ite_eq_left hj, ite_eq_left hk]
theorem gG_in (K ν j k : Nat) (hj : j < K) (hk : k < K) : gG K ν j k = C (j + k) j * C (j + k + 2 * ν + 2) (ν + j) := by
  unfold gG; rw [ite_eq_left hj, ite_eq_left hk]
theorem gF_out1 (K ν j k : Nat) (hj : K ≤ j) : gF K ν j k = 0 := by
  unfold gF; rw [ite_eq_right (Nat.not_lt_of_le hj)]
theorem gF_out2 (K ν j k : Nat) (hk : K ≤ k) : gF K ν j k = 0 := by
  unfold gF; cases Nat.lt_or_ge j K with
  | inl hj => rw [ite_eq_left hj, ite_eq_right (Nat.not_lt_of_le hk)]
  | inr hj => rw [ite_eq_right (Nat.not_lt_of_le hj)]
theorem gG_out1 (K ν j k : Nat) (hj : K ≤ j) : gG K ν j k = 0 := by
  unfold gG; rw [ite_eq_right (Nat.not_lt_of_le hj)]
theorem gG_out2 (K ν j k : Nat) (hk : K ≤ k) : gG K ν j k = 0 := by
  unfold gG; cases Nat.lt_or_ge j K with
  | inl hj => rw [ite_eq_left hj, ite_eq_right (Nat.not_lt_of_le hk)]
  | inr hj => rw [ite_eq_right (Nat.not_lt_of_le hj)]

/-- from k ≥ s+1 and j + k = K + s: j < K -/
theorem lt_of_win (j k K s : Nat) (hk : s + 1 ≤ k) (h : j + k = K + s) : j < K := by
  have ⟨k', hk'⟩ := Nat.le.dest hk
  have e : j + 1 + k' = K := add_cancel _ _ s (by rw [← h, ← hk']; lib_nat)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (LibNatLe.le_of_eq_add e.symm)

/-- **Turán for truncated kernels, every anti-diagonal** -/
theorem anti_turan (K ν T : Nat) : antiN (gG K ν) T ≤ antiN (gF K ν) T := by
  rw [antiN_aw, antiN_aw]
  cases Nat.lt_or_ge T K with
  | inl hT =>
    have hjk_lt : ∀ j k, j + k = T → j < K ∧ k < K := fun j k hjk =>
      ⟨Nat.lt_of_le_of_lt (LibNatLe.le_of_eq_add hjk.symm) hT,
       Nat.lt_of_le_of_lt (LibNatLe.le_of_eq_add (show T = k + j by rw [← hjk]; lib_nat)) hT⟩
    rw [aw_ws (gF K ν) (Fw T ν) T (T + 1) 0 0 (fun j k hjk _ _ => by
          rw [gF_in K ν j k (hjk_lt j k hjk).1 (hjk_lt j k hjk).2, hjk]; rfl) (by lib_nat),
        aw_ws (gG K ν) (Gw T ν) T (T + 1) 0 0 (fun j k hjk _ _ => by
          rw [gG_in K ν j k (hjk_lt j k hjk).1 (hjk_lt j k hjk).2, hjk]; rfl) (by lib_nat)]
    exact win T ν 0 T (by lib_nat)
  | inr hT =>
    have ⟨s, hs⟩ := Nat.le.dest hT
    cases Nat.lt_or_ge (s + 1) K with
    | inl hw =>
      have ⟨p, hp0⟩ := Nat.le.dest hw
      have hp : s + 1 + 1 + p = K := hp0
      have hlt : ∀ j k, j + k = T → s + 1 ≤ j → s + 1 ≤ k → j < K ∧ k < K := fun j k hjk hj hk =>
        ⟨lt_of_win j k K s hk (by rw [hjk, hs]), lt_of_win k j K s hj (by rw [hs, ← hjk]; lib_nat)⟩
      rw [show T + 1 = (p + 1) + 2 * (s + 1) by rw [← hs, ← hp]; lib_nat,
        peel (gF K ν) K (gF_out1 K ν) (gF_out2 K ν) (p + 1) (s + 1) 0 (LibNatLe.le_of_eq_add (show 0 + (s + 1) + (p + 1) = K + 0 by rw [← hp]; lib_nat)),
        peel (gG K ν) K (gG_out1 K ν) (gG_out2 K ν) (p + 1) (s + 1) 0 (LibNatLe.le_of_eq_add (show 0 + (s + 1) + (p + 1) = K + 0 by rw [← hp]; lib_nat)), Nat.zero_add,
        aw_ws (gF K ν) (Fw T ν) T (p + 1) (s + 1) (s + 1) (fun j k hjk hj hk => by
          rw [gF_in K ν j k (hlt j k hjk hj hk).1 (hlt j k hjk hj hk).2, hjk]; rfl) (by rw [← hs, ← hp]; lib_nat),
        aw_ws (gG K ν) (Gw T ν) T (p + 1) (s + 1) (s + 1) (fun j k hjk hj hk => by
          rw [gG_in K ν j k (hlt j k hjk hj hk).1 (hlt j k hjk hj hk).2, hjk]; rfl) (by rw [← hs, ← hp]; lib_nat)]
      exact win T ν (s + 1) p (by rw [← hs, ← hp]; lib_nat)
    | inr hw =>
      have hz : ∀ (g : Nat → Nat → Nat), (∀ j k, K ≤ j → g j k = 0) → (∀ j k, K ≤ k → g j k = 0) →
          ∀ j k, j + k = T → g j k = 0 := fun g h1 h2 j k hjk => by
        cases Nat.lt_or_ge j K with
        | inr hj => exact h1 j k hj
        | inl hj =>
          cases Nat.lt_or_ge k K with
          | inr hk => exact h2 j k hk
          | inl hk =>
            have a1 : j + 1 + (k + 1) ≤ K + K := add_le_add' hj hk
            have a2 : K + K ≤ K + (s + 1) := add_le_add' (Nat.le_refl K) hw
            have a3 : j + k + 1 + 1 ≤ j + k + 1 := by
              have := Nat.le_trans a1 a2
              rw [show j + 1 + (k + 1) = j + k + 1 + 1 by lib_nat, show K + (s + 1) = j + k + 1 by rw [hjk, ← hs]; lib_nat] at this
              exact this
            exact absurd a3 (Nat.not_succ_le_self _)
      rw [aw_zero (gF K ν) T (hz _ (gF_out1 K ν) (gF_out2 K ν)) (T + 1) 0 0 (by lib_nat),
        aw_zero (gG K ν) T (hz _ (gG_out1 K ν) (gG_out2 K ν)) (T + 1) 0 0 (by lib_nat)]
      exact Nat.le_refl 0

end WilsonTuran

#print axioms WilsonTuran.aw_ws
#print axioms WilsonTuran.peel
#print axioms WilsonTuran.gF_out2
#print axioms WilsonTuran.antiN_aw
#print axioms WilsonTuran.anti_turan
#print axioms WilsonTuran.aw_shift
#print axioms WilsonTuran.aw_ends
#print axioms WilsonTuran.aw_zero
#print axioms WilsonTuran.gF_in
#print axioms WilsonTuran.gG_in
#print axioms WilsonTuran.gF_out1
#print axioms WilsonTuran.gG_out1
#print axioms WilsonTuran.gG_out2
#print axioms WilsonTuran.lt_of_win
