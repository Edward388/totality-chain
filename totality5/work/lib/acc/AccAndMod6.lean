/-
  lib/acc/AccAndMod6.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 150: AND of MOD_6 gates.
  If the AND of k MOD_6 acceptance gates over literal sets computes AND_n, then n < (2k+1)(k+1) (and_mod6) —
  quadratic in k, against the exponential 6^k of AccDavBound. Construction: cut the variables into k+1 windows of
  length L = 2k+1; inside each window AccZeroSum.zs3 gives a nonempty chosen set whose counts in every gate are
  divisible by 3 (fam collects one per window without choice); the window counts as weights, AccZeroSum.zs2 picks a
  nonempty set of windows whose summed counts are even; the union (Xf) is a nonempty false set accepted by every
  MOD_6 gate (six: 2 | c and 3 | c give 6 | c), contradicting AND_n.
    wb, Xf, fam, xf_in, xf_out, cnt_out, win, blocks, md3_sum, six, and_mod6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZeroSum

namespace LibAccAndMod6
open LibMod LibAccModOr LibAccDavBound LibAccZeroSum

/-- weight of variable L*b + i in gate j (1 if the gate reads it). -/
def wb (S : Nat → Nat → Bool) (L b j i : Nat) : Nat := match S j (L * b + i) with | true => 1 | false => 0

/-- the union of the chosen sets f b of the chosen windows b (y b = false), among the first K windows. -/
def Xf (L K : Nat) (f : Nat → Nat → Bool) (y : Nat → Bool) : Nat → Bool := fun i =>
  match Nat.blt i (L * K) with
  | true => (match y (dv L i) with | false => f (dv L i) (md L i) | true => true)
  | false => true

theorem fam (P : Nat → (Nat → Bool) → Prop) (h : ∀ b, ∃ x, P b x) :
    ∀ B, ∃ f : Nat → Nat → Bool, ∀ b, b < B → P b (f b)
  | 0 => ⟨fun _ _ => true, fun b hb => absurd hb (Nat.not_lt_zero b)⟩
  | B + 1 => match fam P h B, h B with
    | ⟨f, hf⟩, ⟨x, hx⟩ => ⟨fun b => match Nat.beq b B with | true => x | false => f b, fun b hb => by
        match Nat.lt_or_ge b B with
        | Or.inl hl =>
          show P b (match Nat.beq b B with | true => x | false => f b)
          rw [LibAccModFlip.beq_lt b B hl]
          exact hf b hl
        | Or.inr hg =>
          have e : b = B := Nat.le_antisymm (Nat.le_of_lt_succ hb) hg
          rw [e]
          show P B (match Nat.beq B B with | true => x | false => f B)
          rw [LibAccModFlip.beq_self B]
          exact hx⟩

theorem xf_in (L K : Nat) (f : Nat → Nat → Bool) (y : Nat → Bool) (B r : Nat) (hB : B < K) (hr : r < L) :
    Xf L K f y (L * B + r) = (match y B with | false => f B r | true => true) := by
  have h1 : L * B + r + 1 ≤ L * K := Nat.le_trans (Nat.add_le_add_left hr (L * B))
    (Nat.mul_le_mul_left L hB)
  have hb : Nat.blt (L * B + r) (L * K) = true := LibAccModLit.ble_true (L * B + r + 1) (L * K) h1
  have mu := md_unique hr (rfl : L * B + r = L * B + r)
  show (match Nat.blt (L * B + r) (L * K) with
    | true => (match y (dv L (L * B + r)) with | false => f (dv L (L * B + r)) (md L (L * B + r)) | true => true)
    | false => true) = _
  rw [hb, mu.1, mu.2]

theorem xf_out (L K : Nat) (f : Nat → Nat → Bool) (y : Nat → Bool) (i : Nat) (h : L * K ≤ i) :
    Xf L K f y i = true := by
  have hb : Nat.blt i (L * K) = false := LibAccModLit.ble_false (i + 1) (L * K) (Nat.lt_succ_of_le h)
  show (match Nat.blt i (L * K) with
    | true => (match y (dv L i) with | false => f (dv L i) (md L i) | true => true)
    | false => true) = true
  rw [hb]

theorem cnt_out (T : Nat → Bool) (x : Nat → Bool) (M : Nat) (h : ∀ i, M ≤ i → x i = true) :
    ∀ r, cntN T x (M + r) = cntN T x M
  | 0 => rfl
  | r + 1 => by
    show cntN T x (M + r) + (match T (M + r) && !x (M + r) with | true => 1 | false => 0) = cntN T x M
    rw [h (M + r) (Nat.le_add_right M r), cnt_out T x M h r]
    cases T (M + r) <;> rfl

theorem win (S : Nat → Nat → Bool) (L K : Nat) (f : Nat → Nat → Bool) (y : Nat → Bool) (j B : Nat) (hB : B < K) :
    ∀ r, r ≤ L → cntN (S j) (Xf L K f y) (L * B + r) =
      cntN (S j) (Xf L K f y) (L * B) + (match y B with | false => cntW (wb S L B j) (f B) r | true => 0)
  | 0, _ => by
    show cntN (S j) (Xf L K f y) (L * B) = cntN (S j) (Xf L K f y) (L * B) +
      (match y B with | false => 0 | true => 0)
    cases y B <;> rfl
  | r + 1, hr => by
    have ih := win S L K f y j B hB r (Nat.le_of_succ_le hr)
    show cntN (S j) (Xf L K f y) (L * B + r) +
        (match S j (L * B + r) && !Xf L K f y (L * B + r) with | true => 1 | false => 0) =
      cntN (S j) (Xf L K f y) (L * B) + (match y B with
        | false => cntW (wb S L B j) (f B) r + (match f B r with
          | true => 0 | false => (match S j (L * B + r) with | true => 1 | false => 0))
        | true => 0)
    rw [ih, xf_in L K f y B r hB hr]
    generalize cntN (S j) (Xf L K f y) (L * B) = a
    generalize cntW (wb S L B j) (f B) r = c
    cases y B <;> cases f B r <;> cases S j (L * B + r) <;> rfl

theorem blocks (S : Nat → Nat → Bool) (L K : Nat) (f : Nat → Nat → Bool) (y : Nat → Bool) (j : Nat) :
    ∀ B, B ≤ K → cntN (S j) (Xf L K f y) (L * B) = cntW (fun b => cntW (wb S L b j) (f b) L) y B
  | 0, _ => rfl
  | B + 1, hB => by
    show cntN (S j) (Xf L K f y) (L * B + L) =
      cntW (fun b => cntW (wb S L b j) (f b) L) y B + (match y B with | true => 0 | false => cntW (wb S L B j) (f B) L)
    rw [win S L K f y j B hB L (Nat.le_refl L), blocks S L K f y j B (Nat.le_of_succ_le hB)]
    cases y B <;> rfl

theorem md3_sum (W : Nat → Nat) (y : Nat → Bool) (K : Nat) (h : ∀ b, b < K → md 3 (W b) = 0) :
    ∀ B, B ≤ K → md 3 (cntW W y B) = 0
  | 0, _ => rfl
  | B + 1, hB => by
    show md 3 (cntW W y B + (match y B with | true => 0 | false => W B)) = 0
    have ih := md3_sum W y K h B (Nat.le_of_succ_le hB)
    match y B with
    | true => exact ih
    | false =>
      show md 3 (cntW W y B + W B) = 0
      rw [md_add (by decide : 0 < 3), ih, h B hB]
      rfl

theorem six (c : Nat) (h2 : md 2 c = 0) (h3 : md 3 c = 0) : 6 ∣ c := by
  match dvd_of_md_zero h3 with
  | ⟨a, ha⟩ =>
    match duoN a with
    | ⟨t, Or.inl e⟩ => exact ⟨t, by rw [ha, e]; generalize t = u; lib_nat⟩
    | ⟨t, Or.inr e⟩ =>
      have hc : c = 2 * (3 * t + 1) + 1 := by rw [ha, e]; generalize t = u; lib_nat
      have mu := md_unique (by decide : 1 < 2) hc
      rw [h2] at mu
      exact Nat.noConfusion mu.1

/-- **AND of k MOD_6 gates computing AND_n needs n < (2k+1)(k+1).** -/
theorem and_mod6 (k n : Nat) (S : Nat → Nat → Bool)
    (H : ∀ x, (∀ j, j < k → 6 ∣ cntN (S j) x n) ↔ andN x n = true) : n < (2 * k + 1) * (k + 1) := by
  match Nat.lt_or_ge n ((2 * k + 1) * (k + 1)) with
  | Or.inl h => exact h
  | Or.inr hge =>
    exfalso
    have hP : ∀ b, ∃ x : Nat → Bool, (∃ i, i < 2 * k + 1 ∧ x i = false) ∧
        ∀ j, j < k → md 3 (cntW (wb S (2 * k + 1) b j) x (2 * k + 1)) = 0 := fun b =>
      zs3 (2 * k + 1) (fun j => wb S (2 * k + 1) b j) k (Nat.lt_succ_self _)
    obtain ⟨f, hf⟩ := fam _ hP (k + 1)
    have hk : 1 * k < k + 1 := Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul k)) (Nat.lt_succ_self k)
    obtain ⟨y, ⟨b0, hb0, hy0⟩, hy⟩ := zs2 (k + 1) (fun j b => cntW (wb S (2 * k + 1) b j) (f b) (2 * k + 1)) k hk
    obtain ⟨r, hr⟩ := Nat.le.dest hge
    have hall : ∀ j, j < k → 6 ∣ cntN (S j) (Xf (2 * k + 1) (k + 1) f y) n := fun j hj => by
      rw [← hr, cnt_out (S j) _ _ (fun i hi => xf_out (2 * k + 1) (k + 1) f y i hi) r,
        blocks S (2 * k + 1) (k + 1) f y j (k + 1) (Nat.le_refl _)]
      exact six _ (hy j hj) (md3_sum _ y (k + 1) (fun b hb => (hf b hb).2 j hj) (k + 1) (Nat.le_refl _))
    have hand := (H _).mp hall
    obtain ⟨i0, hi0, hf0⟩ := (hf b0 hb0).1
    have hlt : (2 * k + 1) * b0 + i0 < n := Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi0 _) (Nat.mul_le_mul_left (2 * k + 1) hb0)) hge
    have hx := andN_at _ n hand _ hlt
    rw [xf_in (2 * k + 1) (k + 1) f y b0 i0 hb0 hi0, hy0, hf0] at hx
    exact Bool.noConfusion hx

end LibAccAndMod6

#print axioms LibAccAndMod6.fam
#print axioms LibAccAndMod6.xf_in
#print axioms LibAccAndMod6.xf_out
#print axioms LibAccAndMod6.cnt_out
#print axioms LibAccAndMod6.win
#print axioms LibAccAndMod6.blocks
#print axioms LibAccAndMod6.md3_sum
#print axioms LibAccAndMod6.six
#print axioms LibAccAndMod6.and_mod6
