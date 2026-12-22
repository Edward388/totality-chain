import lib.acc.AccDep2Sep
/-
  lib/acc/AccDep2Sub.lean — T46 shared library, P vs NP cell 5' (round 369, wall W60: depth-2 separation on a subcube).
  AccDep2Sep.dep2_sep on an arbitrary input set X = {j < n : P j}: the n-input depth-2 circuit (MOD_6 layer, top MOD_6)
  is restricted to inputs supported on X (others 0) through emb; sw over the embedded input is the form over X
  (sw_emb, sel_mem). If every gate outside S has at most one X-input of nonzero weight mod 6, the circuit does not
  compute MOD_5 once 4 L ≤ |X| and 6^L 6^(|S|+1) < 7^L (dep2_sub). The choice of the read input is a search (lnz).
    sw_wcongr, sel_mem, sw_emb, lnz_lt, lnz_spec, dep2_sub
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep2Sub
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccDep2Sep (gsum cntS selF cnt_lt sel_spec gval Sep dep2_sep)

theorem sw_wcongr (a b : Nat → Nat) (x : Nat → Bool) : ∀ L, (∀ t, t < L → a t = b t) → sw a x L = sw b x L
  | 0, _ => rfl
  | L + 1, h => by
    show sw a x L + cond (x L) (a L) 0 = sw b x L + cond (x L) (b L) 0
    rw [sw_wcongr a b x L (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self L))), h L (Nat.lt_succ_self L)]

/-- the t-th element of X. -/
theorem sel_mem (P : Nat → Bool) : ∀ n t, t < cntS P n →
    selF P n t < n ∧ P (selF P n t) = true ∧ cntS P (selF P n t) = t
  | 0, t, h => absurd h (Nat.not_lt_zero t)
  | n + 1, t, h => by
    cases hP : P n
    · have h' : t < cntS P n := by
        have e : cntS P (n + 1) = cntS P n + cond (P n) 1 0 := rfl
        rw [e, hP] at h; exact h
      have e2 : selF P (n + 1) t = selF P n t := by
        show cond (P n && Nat.beq (cntS P n) t) n (selF P n t) = selF P n t
        rw [hP]; rfl
      rw [e2]
      match sel_mem P n t h' with
      | ⟨a1, a2, a3⟩ => exact ⟨Nat.lt_trans a1 (Nat.lt_succ_self n), a2, a3⟩
    · have e : cntS P (n + 1) = cntS P n + 1 := by
        show cntS P n + cond (P n) 1 0 = cntS P n + 1
        rw [hP]; rfl
      rw [e] at h
      match Nat.lt_or_ge t (cntS P n) with
      | .inl l =>
        have e2 : selF P (n + 1) t = selF P n t := by
          show cond (P n && Nat.beq (cntS P n) t) n (selF P n t) = selF P n t
          rw [hP, beq_ne (Nat.ne_of_gt l)]; rfl
        rw [e2]
        match sel_mem P n t l with
        | ⟨a1, a2, a3⟩ => exact ⟨Nat.lt_trans a1 (Nat.lt_succ_self n), a2, a3⟩
      | .inr g =>
        have et : t = cntS P n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
        subst et
        have e2 : selF P (n + 1) (cntS P n) = n := by
          show cond (P n && Nat.beq (cntS P n) (cntS P n)) n (selF P n (cntS P n)) = n
          rw [hP, beq_self]; rfl
        rw [e2]
        exact ⟨Nat.lt_succ_self n, hP, rfl⟩

/-- inputs supported on X. -/
def emb (P : Nat → Bool) (y : Nat → Bool) : Nat → Bool := fun j => P j && y (cntS P j)

theorem sw_emb (P : Nat → Bool) (a : Nat → Nat) (y : Nat → Bool) :
    ∀ n, sw a (emb P y) n = sw (fun t => a (selF P n t)) y (cntS P n)
  | 0 => rfl
  | n + 1 => by
    show sw a (emb P y) n + cond (P n && y (cntS P n)) (a n) 0 = _
    rw [sw_emb P a y n]
    cases hP : P n
    · show sw (fun t => a (selF P n t)) y (cntS P n) + 0 = sw (fun t => a (selF P (n + 1) t)) y (cntS P n + cond (P n) 1 0)
      rw [hP, Nat.add_zero]
      apply sw_wcongr
      intro t _
      show a (selF P n t) = a (cond (P n && Nat.beq (cntS P n) t) n (selF P n t))
      rw [hP]; rfl
    · show sw (fun t => a (selF P n t)) y (cntS P n) + cond (y (cntS P n)) (a n) 0
        = sw (fun t => a (selF P (n + 1) t)) y (cntS P n + cond (P n) 1 0)
      rw [hP]
      show _ = sw (fun t => a (selF P (n + 1) t)) y (cntS P n)
        + cond (y (cntS P n)) (a (cond (P n && Nat.beq (cntS P n) (cntS P n)) n (selF P n (cntS P n)))) 0
      rw [hP, beq_self]
      show _ = _ + cond (y (cntS P n)) (a n) 0
      rw [sw_wcongr (fun t => a (selF P (n + 1) t)) (fun t => a (selF P n t)) y (cntS P n) (fun t ht => by
        show a (cond (P n && Nat.beq (cntS P n) t) n (selF P n t)) = a (selF P n t)
        rw [hP, beq_ne (Nat.ne_of_gt ht)]; rfl)]

/-- the last X-input of nonzero weight mod 6. -/
def lnz (P : Nat → Bool) (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (P n && !(Nat.beq (md 6 (a n)) 0)) n (lnz P a n)

theorem cond_lt (N : Nat) : ∀ (b : Bool) (u v : Nat), u < N → v < N → cond b u v < N
  | true, _, _, hu, _ => hu
  | false, _, _, _, hv => hv

theorem lnz_lt (P : Nat → Bool) (a : Nat → Nat) : ∀ n, 0 < n → lnz P a n < n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ =>
    cond_lt (n + 1) (P n && !(Nat.beq (md 6 (a n)) 0)) n (lnz P a n) (Nat.lt_succ_self n)
      (match n with
       | 0 => Nat.succ_pos 0
       | m + 1 => Nat.lt_trans (lnz_lt P a (m + 1) (Nat.succ_pos m)) (Nat.lt_succ_self _))

theorem nz_or (v : Nat) : md 6 v = 0 ∨ Nat.beq (md 6 v) 0 = false := by
  cases h : Nat.beq (md 6 v) 0
  · exact .inr rfl
  · exact .inl (beq_true h)

theorem lnz_spec (P : Nat → Bool) (a : Nat → Nat) : ∀ n,
    (∀ j j', j < n → j' < n → P j = true → P j' = true → Nat.beq (md 6 (a j)) 0 = false →
      Nat.beq (md 6 (a j')) 0 = false → j = j') →
    ∀ j, j < n → P j = true → j ≠ lnz P a n → md 6 (a j) = 0
  | 0, _, j, h, _, _ => absurd h (Nat.not_lt_zero j)
  | n + 1, hu, j, hj, hp, hne => by
    match nz_or (a j) with
    | .inl z => exact z
    | .inr nzj =>
      have hne' : j ≠ cond (P n && !(Nat.beq (md 6 (a n)) 0)) n (lnz P a n) := hne
      cases hc : (P n && !(Nat.beq (md 6 (a n)) 0))
      · rw [hc] at hne'
        match Nat.lt_or_ge j n with
        | .inl l =>
          exact lnz_spec P a n (fun u v hu1 hv1 => hu u v (Nat.lt_trans hu1 (Nat.lt_succ_self n))
            (Nat.lt_trans hv1 (Nat.lt_succ_self n))) j l hp hne'
        | .inr g =>
          have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) g
          subst e
          rw [hp, nzj] at hc
          exact absurd hc (fun q => Bool.noConfusion q)
      · rw [hc] at hne'
        have hPn : P n = true := by
          cases q : P n
          · rw [q] at hc; exact absurd hc (fun q => Bool.noConfusion q)
          · rfl
        have hnz : Nat.beq (md 6 (a n)) 0 = false := by
          cases q : Nat.beq (md 6 (a n)) 0
          · rfl
          · rw [q, hPn] at hc; exact absurd hc (fun q => Bool.noConfusion q)
        exact absurd (hu j n hj (Nat.lt_succ_self n) hp hPn nzj hnz) hne'

theorem pos6 : ∀ m, 0 < 6 ^ m
  | 0 => Nat.succ_pos 0
  | m + 1 => Nat.mul_pos (pos6 m) (by decide)

/-- **Depth-2 separation on a subcube.** -/
theorem dep2_sub (P : Nat → Bool) (S : Nat → Bool) (n : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (L : Nat)
    (hsep : ∀ i, i < r → S i = false → ∀ j j', j < n → j' < n → P j = true → P j' = true →
      Nat.beq (md 6 (a i j)) 0 = false → Nat.beq (md 6 (a i j')) 0 = false → j = j')
    (hL : 6 ^ L * 6 ^ (cntS S r + 1) < 7 ^ L) (hn : L * 4 ≤ cntS P n)
    (hc : ∀ x, T (md 6 (gsum (gval n a h x) r)) = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0) : False := by
  have kpos : 0 < cntS P n := by
    cases L with
    | zero =>
      have t : 6 ^ 0 * 6 ^ (cntS S r + 1) < 7 ^ 0 := hL
      rw [Nat.pow_zero, Nat.one_mul] at t
      exact absurd (Nat.lt_of_lt_of_le (pos6 (cntS S r + 1)) (Nat.le_of_lt_succ t)) (Nat.lt_irrefl 0)
    | succ m => exact Nat.lt_of_lt_of_le (Nat.succ_pos (m * 4 + 3)) (Nat.le_trans (by
        show m * 4 + 3 + 1 ≤ (m + 1) * 4
        rw [Nat.succ_mul]; exact Nat.le_refl _) hn)
  have npos : 0 < n := by
    cases n with
    | zero => exact absurd kpos (Nat.lt_irrefl 0)
    | succ m => exact Nat.succ_pos m
  let a' : Nat → Nat → Nat := fun i t => a i (selF P n t)
  let J' : Nat → Nat := fun i => cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
  apply dep2_sep S (cntS P n) a' h J' r T L _ hL hn
  · intro y
    have e := hc (emb P y)
    rw [sw_emb P (fun _ => 1) y n] at e
    have g : gsum (gval n a h (emb P y)) r = gsum (gval (cntS P n) a' h y) r := by
      apply LibAccDep2Sep.gsum_congr
      intro i _
      show h i (md 6 (sw (a i) (emb P y) n)) = h i (md 6 (sw (a' i) y (cntS P n)))
      rw [sw_emb P (a i) y n]
    rw [g] at e
    exact e
  · intro i hi hS
    have spec := lnz_spec P (a i) n (hsep i hi hS)
    cases hq : P (lnz P (a i) n)
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) _ 0 < _
        rw [hq]; exact kpos
      · intro t ht _
        match sel_mem P n t ht with
        | ⟨m1, m2, _⟩ =>
          exact spec _ m1 m2 (fun e => by rw [← e, m2] at hq; exact absurd hq (by decide))
    · refine ⟨?_, ?_⟩
      · show cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0 < _
        rw [hq]; exact cnt_lt P _ n hq (lnz_lt P (a i) n npos)
      · intro t ht hne
        match sel_mem P n t ht with
        | ⟨m1, m2, m3⟩ =>
          exact spec _ m1 m2 (fun e => hne (by
            show t = cond (P (lnz P (a i) n)) (cntS P (lnz P (a i) n)) 0
            rw [hq, ← e, m3]; rfl))

end LibAccDep2Sub

#print axioms LibAccDep2Sub.sw_wcongr
#print axioms LibAccDep2Sub.sel_mem
#print axioms LibAccDep2Sub.sw_emb
#print axioms LibAccDep2Sub.cond_lt
#print axioms LibAccDep2Sub.lnz_lt
#print axioms LibAccDep2Sub.nz_or
#print axioms LibAccDep2Sub.lnz_spec
#print axioms LibAccDep2Sub.pos6
#print axioms LibAccDep2Sub.dep2_sub
