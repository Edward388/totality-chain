/-
  lib/acc/AccZ6Jzs.lean — T46 shared library, P vs NP cell 5' (round 1285, linear jzs ladder L5c).
  jzs4: if 2 * 6^k * 15^N < 16^N, any N vectors in Z^k have disjoint 0/1 sets P, M with
  sum_P v - sum_M v = 0 mod 6 in each of the first k digits and |P| - |M| = 2 mod 4. Linear in k (N about 28k + 11),
  against the quadratic (k+2)(2k+3) of AccJointZS.jzs; the size condition is mod 4 only (the weaker circuit condition, round 1275).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Wit
namespace LibAccZ6Jzs
open LibMod (md md_lt md_add md_add_l md_add_r md_add_mul md_of_lt md_mul_r)
open LibAccCoverB (sumN sum_add)
open LibAccTernPar (sum_congr)
open LibAccZ6Find (Bd6 good bad_point and_l and_r)
open LibAccZ6Wit (gt wit Wit six four)
open LibAccZ6Low (Q)

theorem sum_cmul (c : Nat) (f : Nat → Nat) : ∀ n, sumN (fun i => c * f i) n = c * sumN f n
  | 0 => by show 0 = c * 0; lib_nat
  | n + 1 => by
    show sumN (fun i => c * f i) n + c * f n = c * (sumN f n + f n)
    rw [sum_cmul c f n]; lib_nat

theorem b01 : ∀ b : Nat, b ≤ 1 → b = 0 ∨ b = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | b + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero b)

def pf (x y : Nat → Nat) (i : Nat) : Nat := x i * (1 - y i)
def qf (x y : Nat → Nat) (i : Nat) : Nat := y i * (1 - x i)

theorem s10 : (1 : Nat) - 0 = 1 := rfl
theorem s11 : (1 : Nat) - 1 = 0 := rfl

theorem pt (x y : Nat → Nat) (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1) (i : Nat) (c a : Nat) :
    (pf x y i + c * qf x y i) * a + y i * a = x i * a + (c + 1) * (qf x y i * a) ∧ pf x y i + qf x y i ≤ 1 := by
  unfold pf qf
  cases b01 (x i) (hx i) with
  | inl h1 =>
    cases b01 (y i) (hy i) with
    | inl h2 => rw [h1, h2, s10]; exact ⟨by lib_nat, Nat.zero_le 1⟩
    | inr h2 => rw [h1, h2, s10, s11]; exact ⟨by lib_nat, Nat.le_refl 1⟩
  | inr h1 =>
    cases b01 (y i) (hy i) with
    | inl h2 => rw [h1, h2, s10, s11]; exact ⟨by lib_nat, Nat.le_refl 1⟩
    | inr h2 => rw [h1, h2, s11]; exact ⟨by lib_nat, Nat.zero_le 1⟩

theorem sum_id (x y : Nat → Nat) (hx : ∀ i, x i ≤ 1) (hy : ∀ i, y i ≤ 1) (c : Nat) (a : Nat → Nat) (N : Nat) :
    sumN (fun i => (pf x y i + c * qf x y i) * a i) N + sumN (fun i => y i * a i) N =
      sumN (fun i => x i * a i) N + (c + 1) * sumN (fun i => qf x y i * a i) N := by
  rw [← sum_add, ← sum_cmul, ← sum_add]
  exact sum_congr _ _ N (fun i _ => (pt x y hx hy i c (a i)).1)

/-- **diff_zs.** Two 0/1 witnesses with equal sums mod 6 and sizes rho, rho + 2 mod 4 give a signed zero-sum of signed size 2 mod 4. -/
theorem diff_zs (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (u : Nat → Nat) (ρ : Nat) (x y : Nat → Nat)
    (hx : Wit k v N u ρ x) (hy : Wit k v N u (ρ + 2) y) (hρ : ρ < 2) :
    (∀ i, pf x y i + qf x y i ≤ 1) ∧
    (∀ t, t < k → md 6 (sumN (fun i => (pf x y i + 5 * qf x y i) * v i t) N) = 0) ∧
    md 4 (sumN (fun i => pf x y i + 3 * qf x y i) N) = 2 := by
  obtain ⟨hx1, hxs, hxc⟩ := hx
  obtain ⟨hy1, hys, hyc⟩ := hy
  refine ⟨fun i => (pt x y hx1 hy1 i 0 0).2, fun t ht => ?_, ?_⟩
  · have e := sum_id x y hx1 hy1 5 (fun i => v i t) N
    have hux := hxs t ht
    have huy := hys t ht
    generalize sumN (fun i => (pf x y i + 5 * qf x y i) * v i t) N = S1 at e ⊢
    generalize sumN (fun i => y i * v i t) N = Sy at e huy
    generalize sumN (fun i => x i * v i t) N = Sx at e hux
    generalize sumN (fun i => qf x y i * v i t) N = Sq at e
    have e2 : S1 + 6 * Sy = (Sx + 5 * Sy) + 6 * Sq := by
      rw [show S1 + 6 * Sy = (S1 + Sy) + 5 * Sy by lib_nat, e]; lib_nat
    rw [md_eq_loc S1 (Sx + 5 * Sy) Sy Sq e2, ← md_add_r six, ← md_mul_r six, huy, md_add_r six, ← md_add_l six, hux,
      show u t + 5 * u t = 0 + 6 * u t by lib_nat, md_add_mul six]
    exact md_of_lt six six
  · have e := sum_id x y hx1 hy1 3 (fun _ => 1) N
    rw [sum_congr (fun i => (pf x y i + 3 * qf x y i) * 1) (fun i => pf x y i + 3 * qf x y i) N (fun i _ => Nat.mul_one _),
      sum_congr (fun i => y i * 1) y N (fun i _ => Nat.mul_one _),
      sum_congr (fun i => x i * 1) x N (fun i _ => Nat.mul_one _)] at e
    generalize sumN (fun i => pf x y i + 3 * qf x y i) N = T1 at e ⊢
    generalize sumN y N = Ty at e hyc
    generalize sumN x N = Tx at e hxc
    generalize sumN (fun i => qf x y i * 1) N = Tq at e
    have e2 : T1 + 4 * Ty = (Tx + 3 * Ty) + 4 * Tq := by
      rw [show T1 + 4 * Ty = (T1 + Ty) + 3 * Ty by lib_nat, e]; lib_nat
    rw [md_eq4 T1 (Tx + 3 * Ty) Ty Tq e2, ← md_add_r four, ← md_mul_r four, hyc, md_add_r four, ← md_add_l four, hxc]
    match ρ, hρ with
    | 0, _ => show md 4 (2 + 4 * 1) = 2; rw [md_add_mul four]; exact md_of_lt four (by decide)
    | 1, _ => show md 4 (2 + 4 * 2) = 2; rw [md_add_mul four]; exact md_of_lt four (by decide)
    | n + 2, h => exact absurd (Nat.lt_of_add_lt_add_right (show n + 2 < 0 + 2 from h)) (Nat.not_lt_zero n)
where
  md_eq_loc (a b X Y : Nat) (h : a + 6 * X = b + 6 * Y) : md 6 a = md 6 b := by
    rw [← md_add_mul six a X, h, md_add_mul six]
  md_eq4 (a b X Y : Nat) (h : a + 4 * X = b + 4 * Y) : md 4 a = md 4 b := by
    rw [← md_add_mul four a X, h, md_add_mul four]

theorem ne_l {a b : Int} (h : a * b ≠ 0) : a ≠ 0 := fun e => h (by rw [e]; lib_int)
theorem ne_r {a b : Int} (h : a * b ≠ 0) : b ≠ 0 := fun e => h (by rw [e]; lib_int)

/-- **jzs4.** Linear signed zero-sum over Z_6^k: if 2 * 6^k * 15^N < 16^N, any N vectors v_0, ..., v_{N-1} in Z^k carry
  disjoint 0/1 sets P, M with sum_P v - sum_M v = 0 mod 6 in every digit t < k and |P| - |M| = 2 mod 4
  (written as sum (P + 5M) v = 0 mod 6 and sum (P + 3M) = 2 mod 4). -/
theorem jzs4 (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (hN : 2 * 6 ^ k * 15 ^ N < 4 ^ N * (2 ^ N * 2 ^ N)) :
    ∃ P M : Nat → Nat, (∀ i, P i + M i ≤ 1) ∧
      (∀ t, t < k → md 6 (sumN (fun i => (P i + 5 * M i) * v i t) N) = 0) ∧
      md 4 (sumN (fun i => P i + 3 * M i) N) = 2 := by
  obtain ⟨u, hu, hg⟩ := bad_point k v N hN
  have hu6 : ∀ t, t < k → u t < 6 := fun t _ => hu t
  cases e1 : decide ((Q k v N u).1 * (Q k v N u).2.2.1 = 0)
  · have h : (Q k v N u).1 * (Q k v N u).2.2.1 ≠ 0 := fun h => by rw [h] at e1; exact absurd e1 (by decide)
    obtain ⟨x, hx⟩ := wit k v N u 0 (by decide) hu6 (ne_l h)
    obtain ⟨y, hy⟩ := wit k v N u 2 (by decide) hu6 (ne_r h)
    exact ⟨_, _, diff_zs k v N u 0 x y hx hy (by decide)⟩
  · have e2 : decide ((Q k v N u).2.1 * (Q k v N u).2.2.2 = 0) = false := by
      unfold good at hg; rw [e1] at hg; exact hg
    have h : (Q k v N u).2.1 * (Q k v N u).2.2.2 ≠ 0 := fun h => by rw [h] at e2; exact absurd e2 (by decide)
    obtain ⟨x, hx⟩ := wit k v N u 1 (by decide) hu6 (ne_l h)
    obtain ⟨y, hy⟩ := wit k v N u 3 (by decide) hu6 (ne_r h)
    exact ⟨_, _, diff_zs k v N u 1 x y hx hy (by decide)⟩

end LibAccZ6Jzs

#print axioms LibAccZ6Jzs.sum_cmul
#print axioms LibAccZ6Jzs.b01
#print axioms LibAccZ6Jzs.s10
#print axioms LibAccZ6Jzs.s11
#print axioms LibAccZ6Jzs.pt
#print axioms LibAccZ6Jzs.sum_id
#print axioms LibAccZ6Jzs.diff_zs
#print axioms LibAccZ6Jzs.ne_l
#print axioms LibAccZ6Jzs.ne_r
#print axioms LibAccZ6Jzs.jzs4
