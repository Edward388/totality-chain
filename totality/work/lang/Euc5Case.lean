/-
  lang/Euc5Case — T49 (general α at ℓ = 5, step 8): **the two cases of the cut**. Five points v_0..v_3, 0 in [0, n),
  each in a fifth [jn/5, (j+1)n/5). Goal `Good`: shifting each point by 0 or n gives Σ_{i<j} (r_i − r_j)² < 4n².
    InF, step, fifth   every v < n lies in one of the five fifths
    below, above       a point in fifth a lies left of fifth b > a, right of fifth b < a
    cancel             (c+1)Y = (c+1)X + 1 + k (k natural) ⇒ X < Y, without the core order lemmas
    combine, bound1    an empty fifth j ≥ 1: all representatives in an interval of length < 4n/5 (Euc5Rep, Euc5Arc)
    case1              Good from an empty fifth j ≥ 1
    sqd, ps_d, off, gap, pair0, pairh, sorted   one point in each fifth (Euc5Perm)
    case2              Good from the unshifted points
    split5             five-way case split
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Euc5Link
import lang.Euc5Arc
import lang.Euc5Rep
import lang.Euc5Perm

namespace Euc5Case

open Euc5Link

def InF (n j v : Nat) : Prop := j * n ≤ 5 * v ∧ 5 * v < (j + 1) * n

def Good (n v0 v1 v2 v3 : Nat) : Prop :=
  ∃ k0 k1 k2 k3 k4 : Nat, k0 ≤ 1 ∧ k1 ≤ 1 ∧ k2 ≤ 1 ∧ k3 ≤ 1 ∧ k4 ≤ 1 ∧
    PS (Int.ofNat (v0 + k0 * n)) (Int.ofNat (v1 + k1 * n)) (Int.ofNat (v2 + k2 * n)) (Int.ofNat (v3 + k3 * n))
      (Int.ofNat (0 + k4 * n)) < 4 * (Int.ofNat n * Int.ofNat n)

theorem step (n j v : Nat) (h : j * n ≤ 5 * v) : InF n j v ∨ (j + 1) * n ≤ 5 * v :=
  match Nat.lt_or_ge (5 * v) ((j + 1) * n) with
  | .inl h' => .inl ⟨h, h'⟩
  | .inr h' => .inr h'

theorem fifth (n v : Nat) (hv : v < n) : InF n 0 v ∨ InF n 1 v ∨ InF n 2 v ∨ InF n 3 v ∨ InF n 4 v :=
  match step n 0 v (by rw [Nat.zero_mul]; exact Nat.zero_le _) with
  | .inl h => .inl h
  | .inr h1 => match step n 1 v h1 with
    | .inl h => .inr (.inl h)
    | .inr h2 => match step n 2 v h2 with
      | .inl h => .inr (.inr (.inl h))
      | .inr h3 => match step n 3 v h3 with
        | .inl h => .inr (.inr (.inr (.inl h)))
        | .inr h4 => .inr (.inr (.inr (.inr ⟨h4, by
            have h5 : 5 * v + 5 ≤ 5 * n := Nat.mul_le_mul_left 5 hv
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 4)) h5⟩)))

theorem below (n a b v : Nat) (h : InF n a v) (hab : a + 1 ≤ b) : 5 * v < b * n :=
  Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_right n hab)

theorem above (n a b v : Nat) (h : InF n a v) (hba : b + 1 ≤ a) : (b + 1) * n ≤ 5 * v :=
  Nat.le_trans (Nat.mul_le_mul_right n hba) h.1

theorem cancel (c : Nat) (X Y : Int) (k : Nat)
    (h : (Int.ofNat c + 1) * Y = (Int.ofNat c + 1) * X + 1 + Int.ofNat k) : X < Y := by
  show Int.NonNeg (Y - (X + 1))
  have e : Int.ofNat k = (Int.ofNat c + 1) * (Y - (X + 1)) + Int.ofNat c := by
    rw [show (Int.ofNat c + 1) * (Y - (X + 1)) + Int.ofNat c = (Int.ofNat c + 1) * Y - ((Int.ofNat c + 1) * X + 1) by lib_int, h]
    lib_int
  generalize Y - (X + 1) = D at e ⊢
  cases D with
  | ofNat d => exact Int.NonNeg.mk d
  | negSucc d =>
    have e2 : (Int.ofNat c + 1) * Int.negSucc d + Int.ofNat c = -(Int.ofNat c * Int.ofNat d + Int.ofNat d + 1) := by
      rw [show Int.negSucc d = -(Int.ofNat d + 1) from rfl]
      lib_int
    rw [e2] at e
    exact Int.noConfusion (e.trans (show -(Int.ofNat c * Int.ofNat d + Int.ofNat d + 1) = Int.negSucc (c * d + d) from rfl))

theorem combine (PSr PSU S2 SS L2 N2 W1 W2 : Int) (e1 : 20 * S2 + W1 = 25 * L2 + 4 * SS)
    (e2 : 25 * L2 + 1 + W2 = 400 * N2) (e3 : 25 * PSr = PSU) (e4 : PSU = 5 * S2 - SS) :
    100 * (4 * N2) = 100 * PSr + 1 + (W1 + W2) := by
  have h25 : 25 * L2 = 20 * S2 + W1 - 4 * SS := by rw [e1]; lib_int
  have h100 : 100 * PSr = 4 * (5 * S2 - SS) := by rw [← e4, ← e3]; lib_int
  rw [h100, show (100 : Int) * (4 * N2) = 400 * N2 by lib_int, ← e2, h25]
  lib_int

/-- **Five points in an interval of length < 4n/5** (after scaling by 5): Σ (r_i − r_j)² < 4n². -/
theorem bound1 (n B r0 r1 r2 r3 r4 U0 U1 U2 U3 U4 : Nat) (e0 : 5 * r0 = B + U0) (e1 : 5 * r1 = B + U1)
    (e2 : 5 * r2 = B + U2) (e3 : 5 * r3 = B + U3) (e4 : 5 * r4 = B + U4) (l0 : U0 < 4 * n) (l1 : U1 < 4 * n)
    (l2 : U2 < 4 * n) (l3 : U3 < 4 * n) (l4 : U4 < 4 * n) :
    PS (Int.ofNat r0) (Int.ofNat r1) (Int.ofNat r2) (Int.ofNat r3) (Int.ofNat r4) < 4 * (Int.ofNat n * Int.ofNat n) :=
  match Nat.le.dest l0, Nat.le.dest l1, Nat.le.dest l2, Nat.le.dest l3, Nat.le.dest l4 with
  | ⟨t0, ht0⟩, ⟨t1, ht1⟩, ⟨t2, ht2⟩, ⟨t3, ht3⟩, ⟨t4, ht4⟩ => by
    have hL : U0 + t0 + 1 = 4 * n := (show U0 + t0 + 1 = U0 + 1 + t0 by lib_nat).trans ht0
    have hd : ∀ U t, U + 1 + t = 4 * n → U + t = U0 + t0 := fun U t h =>
      Nat.succ.inj ((show U + t + 1 = U + 1 + t by lib_nat).trans (h.trans hL.symm))
    match Nat.le.dest (Euc5Arc.arc_bound (U0 + t0) U0 U1 U2 U3 U4 t0 t1 t2 t3 t4 rfl (hd U1 t1 ht1) (hd U2 t2 ht2)
        (hd U3 t3 ht3) (hd U4 t4 ht4)) with
    | ⟨w, hw⟩ =>
      have hw2 : 25 * ((U0 + t0) * (U0 + t0)) + 1 + (50 * (U0 + t0) + 24) = 400 * (n * n) := by
        rw [show 400 * (n * n) = 25 * ((4 * n) * (4 * n)) by lib_nat, ← hL]
        lib_nat
      apply cancel 99 _ _ (w + (50 * (U0 + t0) + 24))
      exact combine (PS (Int.ofNat r0) (Int.ofNat r1) (Int.ofNat r2) (Int.ofNat r3) (Int.ofNat r4))
        (PS (Int.ofNat U0) (Int.ofNat U1) (Int.ofNat U2) (Int.ofNat U3) (Int.ofNat U4))
        (Int.ofNat U0 * Int.ofNat U0 + Int.ofNat U1 * Int.ofNat U1 + Int.ofNat U2 * Int.ofNat U2
          + Int.ofNat U3 * Int.ofNat U3 + Int.ofNat U4 * Int.ofNat U4)
        ((Int.ofNat U0 + Int.ofNat U1 + Int.ofNat U2 + Int.ofNat U3 + Int.ofNat U4)
          * (Int.ofNat U0 + Int.ofNat U1 + Int.ofNat U2 + Int.ofNat U3 + Int.ofNat U4))
        (Int.ofNat (U0 + t0) * Int.ofNat (U0 + t0)) (Int.ofNat n * Int.ofNat n) (Int.ofNat w)
        (Int.ofNat (50 * (U0 + t0) + 24)) (congrArg Int.ofNat hw) (congrArg Int.ofNat hw2)
        (ps_scale (Int.ofNat B) (Int.ofNat r0) (Int.ofNat r1) (Int.ofNat r2) (Int.ofNat r3) (Int.ofNat r4)
          (Int.ofNat U0) (Int.ofNat U1) (Int.ofNat U2) (Int.ofNat U3) (Int.ofNat U4) (congrArg Int.ofNat e0)
          (congrArg Int.ofNat e1) (congrArg Int.ofNat e2) (congrArg Int.ofNat e3) (congrArg Int.ofNat e4))
        (ps_form (Int.ofNat U0) (Int.ofNat U1) (Int.ofNat U2) (Int.ofNat U3) (Int.ofNat U4))

theorem rep (n j v : Nat) (hv : v < n) (hj : j + 1 ≤ 5) (h : 5 * v < j * n ∨ (j + 1) * n ≤ 5 * v) :
    ∃ k U, k ≤ 1 ∧ 5 * (v + k * n) = (j + 1) * n + U ∧ U < 4 * n :=
  match h with
  | .inl h => match Euc5Rep.rep_left n j v hj h with
    | ⟨U, hU, hU4⟩ => ⟨1, U, Nat.le_refl 1, by rw [Nat.one_mul]; exact hU, hU4⟩
  | .inr h => match Euc5Rep.rep_right n j v hv h with
    | ⟨U, hU, hU4⟩ => ⟨0, U, Nat.zero_le 1, by rw [Nat.zero_mul]; exact hU, hU4⟩

/-- **Case 1: the fifth j ≥ 1 is empty.** -/
theorem case1 (n j v0 v1 v2 v3 : Nat) (hj1 : 1 ≤ j) (hj : j + 1 ≤ 5) (h0 : v0 < n) (h1 : v1 < n) (h2 : v2 < n)
    (h3 : v3 < n) (a0 : 5 * v0 < j * n ∨ (j + 1) * n ≤ 5 * v0) (a1 : 5 * v1 < j * n ∨ (j + 1) * n ≤ 5 * v1)
    (a2 : 5 * v2 < j * n ∨ (j + 1) * n ≤ 5 * v2) (a3 : 5 * v3 < j * n ∨ (j + 1) * n ≤ 5 * v3) :
    Good n v0 v1 v2 v3 :=
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v0) h0
  match rep n j v0 h0 hj a0, rep n j v1 h1 hj a1, rep n j v2 h2 hj a2, rep n j v3 h3 hj a3,
      rep n j 0 hn hj (Or.inl (Nat.mul_pos hj1 hn)) with
  | ⟨k0, U0, hk0, e0, l0⟩, ⟨k1, U1, hk1, e1, l1⟩, ⟨k2, U2, hk2, e2, l2⟩, ⟨k3, U3, hk3, e3, l3⟩,
    ⟨k4, U4, hk4, e4, l4⟩ =>
    ⟨k0, k1, k2, k3, k4, hk0, hk1, hk2, hk3, hk4,
      bound1 n ((j + 1) * n) _ _ _ _ _ U0 U1 U2 U3 U4 e0 e1 e2 e3 e4 l0 l1 l2 l3 l4⟩

theorem sqd (a b d : Int) (h : a + d = b) : (a - b) * (a - b) = d * d := by
  rw [← h]
  lib_int

theorem ps_d (W0 W1 W2 W3 W4 d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 : Int) (h01 : W0 + d01 = W1)
    (h02 : W0 + d02 = W2) (h03 : W0 + d03 = W3) (h04 : W0 + d04 = W4) (h12 : W1 + d12 = W2) (h13 : W1 + d13 = W3)
    (h14 : W1 + d14 = W4) (h23 : W2 + d23 = W3) (h24 : W2 + d24 = W4) (h34 : W3 + d34 = W4) :
    PS W0 W1 W2 W3 W4 = d01 * d01 + d02 * d02 + d03 * d03 + d04 * d04 + d12 * d12 + d13 * d13 + d14 * d14
      + d23 * d23 + d24 * d24 + d34 * d34 := by
  unfold PS
  rw [sqd W0 W1 d01 h01, sqd W0 W2 d02 h02, sqd W0 W3 d03 h03, sqd W0 W4 d04 h04, sqd W1 W2 d12 h12,
    sqd W1 W3 d13 h13, sqd W1 W4 d14 h14, sqd W2 W3 d23 h23, sqd W2 W4 d24 h24, sqd W3 W4 d34 h34]

theorem off (n a w : Nat) (h : InF n a w) : ∃ e, a * n + e = 5 * w ∧ e < n :=
  match Nat.le.dest h.1 with
  | ⟨e, he⟩ => ⟨e, he, Nat.lt_of_add_lt_add_left (show a * n + e < a * n + n by
      rw [he, show a * n + n = (a + 1) * n by lib_nat]
      exact h.2)⟩

theorem gap (n a b wa wb : Nat) (ha : InF n a wa) (hb : InF n b wb) (hab : a + 1 ≤ b) : ∃ d, 5 * wa + d = 5 * wb :=
  Nat.le.dest (Nat.le_of_lt (Nat.lt_of_lt_of_le ha.2 (Nat.le_trans (Nat.mul_le_mul_right n hab) hb.1)))

theorem pair0 (n b eb wb : Nat) (heb : (0 + b) * n + eb = 5 * wb) : 0 * n + 0 + 5 * wb = (0 + b) * n + eb := by
  rw [heb]
  lib_nat

theorem pairh (n a g ea eb wa wb d : Nat) (hea : a * n + ea = 5 * wa) (heb : (a + g) * n + eb = 5 * wb)
    (hd : 5 * wa + d = 5 * wb) : a * n + ea + d = (a + g) * n + eb := by
  rw [hea, heb]
  exact hd

/-- **Case 2, sorted: one point in each fifth.** -/
theorem sorted (n w1 w2 w3 w4 : Nat) (h1 : InF n 1 w1) (h2 : InF n 2 w2) (h3 : InF n 3 w3) (h4 : InF n 4 w4) :
    PS (Int.ofNat 0) (Int.ofNat w1) (Int.ofNat w2) (Int.ofNat w3) (Int.ofNat w4) < 4 * (Int.ofNat n * Int.ofNat n) :=
  match off n 1 w1 h1, off n 2 w2 h2, off n 3 w3 h3, off n 4 w4 h4 with
  | ⟨e1, he1, l1⟩, ⟨e2, he2, l2⟩, ⟨e3, he3, l3⟩, ⟨e4, he4, l4⟩ =>
    match gap n 1 2 w1 w2 h1 h2 (Nat.le_refl 2), gap n 1 3 w1 w3 h1 h3 (Nat.le_add_left 2 1),
      gap n 1 4 w1 w4 h1 h4 (Nat.le_add_left 2 2), gap n 2 3 w2 w3 h2 h3 (Nat.le_refl 3),
      gap n 2 4 w2 w4 h2 h4 (Nat.le_add_left 3 1), gap n 3 4 w3 w4 h3 h4 (Nat.le_refl 4) with
    | ⟨d12, hd12⟩, ⟨d13, hd13⟩, ⟨d14, hd14⟩, ⟨d23, hd23⟩, ⟨d24, hd24⟩, ⟨d34, hd34⟩ =>
      match Nat.le.dest (Euc5Perm.perm_sum n 0 e1 e2 e3 e4 (5 * w1) (5 * w2) (5 * w3) (5 * w4) d12 d13 d14 d23 d24 d34
          l1 l2 l3 l4 (pair0 n 1 e1 w1 he1) (pair0 n 2 e2 w2 he2) (pair0 n 3 e3 w3 he3) (pair0 n 4 e4 w4 he4)
          (pairh n 1 1 e1 e2 w1 w2 d12 he1 he2 hd12) (pairh n 1 2 e1 e3 w1 w3 d13 he1 he3 hd13)
          (pairh n 1 3 e1 e4 w1 w4 d14 he1 he4 hd14) (pairh n 2 1 e2 e3 w2 w3 d23 he2 he3 hd23)
          (pairh n 2 2 e2 e4 w2 w4 d24 he2 he4 hd24) (pairh n 3 1 e3 e4 w3 w4 d34 he3 he4 hd34)) with
      | ⟨k, hk⟩ => by
        have hs := ps_scale 0 (Int.ofNat 0) (Int.ofNat w1) (Int.ofNat w2) (Int.ofNat w3) (Int.ofNat w4)
          (5 * Int.ofNat 0) (5 * Int.ofNat w1) (5 * Int.ofNat w2) (5 * Int.ofNat w3) (5 * Int.ofNat w4)
          (by lib_int) (by lib_int) (by lib_int) (by lib_int) (by lib_int)
        have hp := ps_d (5 * Int.ofNat 0) (5 * Int.ofNat w1) (5 * Int.ofNat w2) (5 * Int.ofNat w3) (5 * Int.ofNat w4)
          (Int.ofNat (5 * w1)) (Int.ofNat (5 * w2)) (Int.ofNat (5 * w3)) (Int.ofNat (5 * w4))
          (Int.ofNat d12) (Int.ofNat d13) (Int.ofNat d14) (Int.ofNat d23) (Int.ofNat d24) (Int.ofNat d34)
          (congrArg Int.ofNat (show 5 * 0 + 5 * w1 = 5 * w1 by lib_nat))
          (congrArg Int.ofNat (show 5 * 0 + 5 * w2 = 5 * w2 by lib_nat))
          (congrArg Int.ofNat (show 5 * 0 + 5 * w3 = 5 * w3 by lib_nat))
          (congrArg Int.ofNat (show 5 * 0 + 5 * w4 = 5 * w4 by lib_nat))
          (congrArg Int.ofNat hd12) (congrArg Int.ofNat hd13) (congrArg Int.ofNat hd14)
          (congrArg Int.ofNat hd23) (congrArg Int.ofNat hd24) (congrArg Int.ofNat hd34)
        have hk' : Int.ofNat (5 * w1) * Int.ofNat (5 * w1) + Int.ofNat (5 * w2) * Int.ofNat (5 * w2)
            + Int.ofNat (5 * w3) * Int.ofNat (5 * w3) + Int.ofNat (5 * w4) * Int.ofNat (5 * w4)
            + Int.ofNat d12 * Int.ofNat d12 + Int.ofNat d13 * Int.ofNat d13 + Int.ofNat d14 * Int.ofNat d14
            + Int.ofNat d23 * Int.ofNat d23 + Int.ofNat d24 * Int.ofNat d24 + Int.ofNat d34 * Int.ofNat d34
            + 1 + Int.ofNat k = 100 * (Int.ofNat n * Int.ofNat n) := congrArg Int.ofNat hk
        apply cancel 24 _ _ k
        show 25 * (4 * (Int.ofNat n * Int.ofNat n))
          = 25 * PS (Int.ofNat 0) (Int.ofNat w1) (Int.ofNat w2) (Int.ofNat w3) (Int.ofNat w4) + 1 + Int.ofNat k
        rw [hs, hp, show (25 : Int) * (4 * (Int.ofNat n * Int.ofNat n)) = 100 * (Int.ofNat n * Int.ofNat n) by lib_int,
          ← hk']

/-- **Case 2: Good from the unshifted points.** -/
theorem case2 (n v0 v1 v2 v3 : Nat)
    (P : PS (Int.ofNat v0) (Int.ofNat v1) (Int.ofNat v2) (Int.ofNat v3) (Int.ofNat 0) < 4 * (Int.ofNat n * Int.ofNat n)) :
    Good n v0 v1 v2 v3 :=
  ⟨0, 0, 0, 0, 0, Nat.zero_le 1, Nat.zero_le 1, Nat.zero_le 1, Nat.zero_le 1, Nat.zero_le 1, by
    rw [Nat.zero_mul]
    exact P⟩

theorem split5 {A0 A1 A2 A3 A4 P : Prop} (h : A0 ∨ A1 ∨ A2 ∨ A3 ∨ A4) (c0 : A0 → P) (c1 : A1 → P) (c2 : A2 → P)
    (c3 : A3 → P) (c4 : A4 → P) : P :=
  match h with
  | .inl a => c0 a
  | .inr (.inl a) => c1 a
  | .inr (.inr (.inl a)) => c2 a
  | .inr (.inr (.inr (.inl a))) => c3 a
  | .inr (.inr (.inr (.inr a))) => c4 a

end Euc5Case

#print axioms Euc5Case.step
#print axioms Euc5Case.fifth
#print axioms Euc5Case.below
#print axioms Euc5Case.above
#print axioms Euc5Case.cancel
#print axioms Euc5Case.combine
#print axioms Euc5Case.bound1
#print axioms Euc5Case.rep
#print axioms Euc5Case.case1
#print axioms Euc5Case.sqd
#print axioms Euc5Case.ps_d
#print axioms Euc5Case.off
#print axioms Euc5Case.gap
#print axioms Euc5Case.pair0
#print axioms Euc5Case.pairh
#print axioms Euc5Case.sorted
#print axioms Euc5Case.case2
#print axioms Euc5Case.split5
