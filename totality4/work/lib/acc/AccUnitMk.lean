/-
  lib/acc/AccUnitMk.lean — T46 shared library, P vs NP cell 5' (round 1294, unit route for W66, building units).
  From 0/1 functions pf, qf on indices i < N (disjoint) and an injective placement idx of the indices on inputs:
  selL N lists the inputs idx i with pf i + qf i = 1, and look idx f p M reads f at the index placed on p.
  The unit (selL N, look qf, look pf) has distinct positions (nodup_sel), the weight sums of its two states are the
  sums of qf and pf weighted by wAt ws (idx i) (wsum_sel), and the same for the number of ones (csum_sel).
  orient: odd total size gives csum b + 3 csum a = 1 mod 4 for one of the two orders of the states.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitCirc
namespace LibAccUnitMk
open LibMod (md)
open LibAccSqAdd (wAt)
open LibAccUnitW (wsum csum NotInL Nodup LtL)

def look (idx f : Nat → Nat) (p : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => look idx f p i || (Nat.beq (idx i) p && Nat.beq (f i) 1)

def selL (idx pf qf : Nat → Nat) : Nat → List Nat
  | 0 => []
  | N + 1 => cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N)

def Inj (idx : Nat → Nat) (M : Nat) : Prop := ∀ i j, i < M → j < M → idx i = idx j → i = j

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem beq_true (a : Nat) : Nat.beq a a = true := LibMod.beq_self a

/-- look reads f at the index placed on idx i. -/
theorem look_at (idx f : Nat → Nat) (M : Nat) (hinj : Inj idx M) (i : Nat) (hi : i < M) :
    ∀ m : Nat, m ≤ M → look idx f (idx i) m = (decide (i < m) && Nat.beq (f i) 1)
  | 0, _ => by show false = (decide (i < 0) && _); rw [show decide (i < 0) = false from decide_eq_false (Nat.not_lt_zero i)]; rfl
  | m + 1, hm => by
    show (look idx f (idx i) m || (Nat.beq (idx m) (idx i) && Nat.beq (f m) 1)) = (decide (i < m + 1) && Nat.beq (f i) 1)
    rw [look_at idx f M hinj i hi m (Nat.le_of_succ_le hm)]
    cases Nat.lt_or_ge i m with
    | inl h =>
      have hne : idx m ≠ idx i := fun e => by
        have q := hinj m i (Nat.lt_of_succ_le hm) hi e
        subst q
        exact Nat.lt_irrefl _ h
      rw [beq_false hne, decide_eq_true h, decide_eq_true (Nat.lt_succ_of_lt h)]
      cases Nat.beq (f i) 1 <;> rfl
    | inr h =>
      cases Nat.lt_or_ge i (m + 1) with
      | inl h' =>
        have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ h') h
        subst e
        rw [decide_eq_false (Nat.lt_irrefl i), decide_eq_true h', beq_true]
        cases Nat.beq (f i) 1 <;> rfl
      | inr h' =>
        have hne : idx m ≠ idx i := fun e => by
          have q := hinj m i (Nat.lt_of_succ_le hm) hi e
          rw [q] at h'
          exact Nat.not_succ_le_self i h'
        rw [beq_false hne, decide_eq_false (fun q => Nat.not_succ_le_self m (Nat.le_trans h' (Nat.le_of_lt q) |> fun r => Nat.le_trans (Nat.le_refl _) r)),
          decide_eq_false (fun q => Nat.lt_irrefl i (Nat.lt_of_lt_of_le q h'))]
        rfl

theorem notin_sel (idx pf qf : Nat → Nat) (M : Nat) (hinj : Inj idx M) (j : Nat) (hj : j < M) :
    ∀ N : Nat, N ≤ j → NotInL (idx j) (selL idx pf qf N)
  | 0, _ => trivial
  | N + 1, h => by
    show NotInL (idx j) (cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N))
    have ih := notin_sel idx pf qf M hinj j hj N (Nat.le_of_succ_le h)
    cases Nat.beq (pf N + qf N) 0
    · exact ⟨fun e => by
        have q := hinj j N hj (Nat.lt_trans (Nat.lt_of_succ_le h) hj) e
        rw [q] at h
        exact Nat.not_succ_le_self N h, ih⟩
    · exact ih

theorem nodup_sel (idx pf qf : Nat → Nat) (M : Nat) (hinj : Inj idx M) : ∀ N : Nat, N ≤ M → Nodup (selL idx pf qf N)
  | 0, _ => trivial
  | N + 1, h => by
    show Nodup (cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N))
    have ih := nodup_sel idx pf qf M hinj N (Nat.le_of_succ_le h)
    cases Nat.beq (pf N + qf N) 0
    · exact ⟨notin_sel idx pf qf M hinj N (Nat.lt_of_succ_le h) N (Nat.le_refl N), ih⟩
    · exact ih

theorem lt_sel (idx pf qf : Nat → Nat) (n : Nat) (hn : ∀ i, idx i < n) : ∀ N : Nat, LtL n (selL idx pf qf N)
  | 0 => trivial
  | N + 1 => by
    show LtL n (cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N))
    cases Nat.beq (pf N + qf N) 0
    · exact ⟨hn N, lt_sel idx pf qf n hn N⟩
    · exact lt_sel idx pf qf n hn N

def sN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sN f n + f n

def Wsum (W : Nat → Nat) : List Nat → (Nat → Bool) → Nat
  | [], _ => 0
  | p :: ps, a => cond (a p) (W p) 0 + Wsum W ps a

theorem wsum_W (ws : List Nat) : ∀ (ps : List Nat) (a : Nat → Bool), wsum ws ps a = Wsum (wAt ws) ps a
  | [], _ => rfl
  | p :: ps, a => by show cond (a p) (wAt ws p) 0 + wsum ws ps a = _; rw [wsum_W ws ps a]; rfl

theorem csum_W : ∀ (ps : List Nat) (a : Nat → Bool), csum ps a = Wsum (fun _ => 1) ps a
  | [], _ => rfl
  | p :: ps, a => by show cond (a p) 1 0 + csum ps a = _; rw [csum_W ps a]; rfl

theorem rz (a b : Nat) (h : a + b = 0) : b = 0 := by
  cases b
  · rfl
  · exact Nat.noConfusion h

theorem cond_mul (f : Nat) (hf : f ≤ 1) (w : Nat) : cond (Nat.beq f 1) w 0 = f * w := by
  cases f with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k =>
    cases k with
    | zero => rw [Nat.one_mul]; rfl
    | succ k => exact absurd hf (Nat.not_succ_le_zero _ ∘ Nat.le_of_succ_le_succ)

/-- **sel_W.** The weighted size of state f of the unit is the f-weighted sum over the indices. -/
theorem sel_W (idx pf qf f W : Nat → Nat) (M : Nat) (hinj : Inj idx M) (hf : ∀ i, f i ≤ 1)
    (hz : ∀ i, pf i + qf i = 0 → f i = 0) :
    ∀ N : Nat, N ≤ M → Wsum W (selL idx pf qf N) (fun p => look idx f p M) = sN (fun i => f i * W (idx i)) N
  | 0, _ => rfl
  | N + 1, h => by
    have ih := sel_W idx pf qf f W M hinj hf hz N (Nat.le_of_succ_le h)
    show Wsum W (cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N)) (fun p => look idx f p M) =
      sN (fun i => f i * W (idx i)) N + f N * W (idx N)
    cases e : Nat.beq (pf N + qf N) 0
    · show cond (look idx f (idx N) M) (W (idx N)) 0 + Wsum W (selL idx pf qf N) (fun p => look idx f p M) = _
      rw [ih, look_at idx f M hinj N (Nat.lt_of_succ_le h) M (Nat.le_refl M), decide_eq_true (Nat.lt_of_succ_le h)]
      show cond (Nat.beq (f N) 1) (W (idx N)) 0 + _ = _
      rw [cond_mul (f N) (hf N), Nat.add_comm]
    · show Wsum W (selL idx pf qf N) (fun p => look idx f p M) = _
      rw [ih, hz N (Nat.eq_of_beq_eq_true e), Nat.zero_mul, Nat.add_zero]

theorem md2_red (x : Nat) : md 2 x = md 2 (md 4 x) := by
  have e := LibMod.spec 4 x
  generalize md 4 x = r at e
  generalize LibMod.dv 4 x = q at e
  rw [e, show 4 * q + r = r + 2 * (2 * q) by lib_nat, LibMod.md_add_mul (Nat.succ_pos 1)]

theorem small4 (p m : Nat) (hp : p < 4) (hm : m < 4) (h : md 2 (p + m) = 1) :
    md 4 (p + 3 * m) = 1 ∨ md 4 (m + 3 * p) = 1 := by
  match p, hp with
  | 0, _ => match m, hm with
    | 0, _ => exact absurd h (by decide)
    | 1, _ => exact Or.inr rfl
    | 2, _ => exact absurd h (by decide)
    | 3, _ => exact Or.inl rfl
    | k + 4, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 4 k))
  | 1, _ => match m, hm with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact absurd h (by decide)
    | 2, _ => exact Or.inr rfl
    | 3, _ => exact absurd h (by decide)
    | k + 4, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 4 k))
  | 2, _ => match m, hm with
    | 0, _ => exact absurd h (by decide)
    | 1, _ => exact Or.inl rfl
    | 2, _ => exact absurd h (by decide)
    | 3, _ => exact Or.inr rfl
    | k + 4, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 4 k))
  | 3, _ => match m, hm with
    | 0, _ => exact Or.inr rfl
    | 1, _ => exact absurd h (by decide)
    | 2, _ => exact Or.inl rfl
    | 3, _ => exact absurd h (by decide)
    | k + 4, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 4 k))
  | k + 4, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 4 k))

/-- **orient.** Odd total size: one order of the two states has count step 1 mod 4. -/
theorem orient (P M : Nat) (h : md 2 (P + M) = 1) : md 4 (P + 3 * M) = 1 ∨ md 4 (M + 3 * P) = 1 := by
  have four : 0 < 4 := Nat.succ_pos 3
  have h' : md 2 (md 4 P + md 4 M) = 1 := by rw [md2_red, ← LibMod.md_add four, ← md2_red]; exact h
  have k := small4 (md 4 P) (md 4 M) (LibMod.md_lt four P) (LibMod.md_lt four M) h'
  have e1 : md 4 (P + 3 * M) = md 4 (md 4 P + 3 * md 4 M) := by
    rw [LibMod.md_add four P (3 * M), ← LibMod.md_mul_r four 3 M, LibMod.md_add_r four]
  have e2 : md 4 (M + 3 * P) = md 4 (md 4 M + 3 * md 4 P) := by
    rw [LibMod.md_add four M (3 * P), ← LibMod.md_mul_r four 3 P, LibMod.md_add_r four]
  rw [e1, e2]; exact k

/-- **neutral_md.** -/
theorem neutral_md (X Y : Nat) (h : md 6 (X + 5 * Y) = 0) : md 6 X = md 6 Y := by
  have six : 0 < 6 := Nat.succ_pos 5
  rw [← LibMod.md_add_mul six X Y, show X + 6 * Y = (X + 5 * Y) + Y by lib_nat, ← LibMod.md_add_l six, h, Nat.zero_add]

end LibAccUnitMk

#print axioms LibAccUnitMk.beq_false
#print axioms LibAccUnitMk.beq_true
#print axioms LibAccUnitMk.look_at
#print axioms LibAccUnitMk.notin_sel
#print axioms LibAccUnitMk.nodup_sel
#print axioms LibAccUnitMk.lt_sel
#print axioms LibAccUnitMk.wsum_W
#print axioms LibAccUnitMk.csum_W
#print axioms LibAccUnitMk.rz
#print axioms LibAccUnitMk.cond_mul
#print axioms LibAccUnitMk.sel_W
#print axioms LibAccUnitMk.md2_red
#print axioms LibAccUnitMk.small4
#print axioms LibAccUnitMk.orient
#print axioms LibAccUnitMk.neutral_md
