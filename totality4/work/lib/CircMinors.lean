/-
  lib/CircMinors.lean — T46 shared library, cycle 725 (G613): proper-subset principal minors of the cyclic permutation = 0.

    boundary      f s₀ true, f r false (both < n) ⇒ ∃ s < n, f s true, f (nxt s) false
    sel_index     f s true, s < n ⇒ s is some position of selL n f
    sel_true      every element of selL n f satisfies f = true
    PM_circ_zero  for f taking both true and false, PM n f C_n = 0
  Lean 4 core only, no axioms.
-/
import lib.CircPerm

namespace LibCircMinors
open DetChain LibRing LibDet LibPrincMinor LibCircPerm LibRowSubsets

theorem searchB (b : Nat → Bool) : ∀ m, (∃ s, s < m ∧ b s = true) ∨ (∀ s, s < m → b s = false)
  | 0 => Or.inr (fun _ h => absurd h (Nat.not_lt_zero _))
  | m + 1 => by
    rcases searchB b m with ⟨s, h1, h2⟩ | hall
    · exact Or.inl ⟨s, Nat.lt_succ_of_lt h1, h2⟩
    · cases hb : b m with
      | true => exact Or.inl ⟨m, Nat.lt_succ_self m, hb⟩
      | false =>
        refine Or.inr (fun s hs => ?_)
        cases Nat.lt_or_ge s m with
        | inl h => exact hall s h
        | inr h => rw [Nat.le_antisymm (Nat.le_of_lt_succ hs) h]; exact hb

/-- Step: if everything is closed, true going forward from a. -/
theorem walk (n' : Nat) (f : Nat → Bool) (hcl : ∀ s, s < n' + 1 → f s = true → f (nxt (n' + 1) s) = true) (a : Nat) (ha : f a = true) :
    ∀ d, a + d < n' + 1 → f (a + d) = true
  | 0, _ => ha
  | d + 1, h => by
    have h' : a + d < n' + 1 := Nat.lt_trans (Nat.lt_succ_self _) h
    have e := hcl (a + d) h' (walk n' f hcl a ha d h')
    have : nxt (n' + 1) (a + d) = a + d + 1 := by
      unfold nxt; rw [LibUnitRow.beq_ne (fun e' => Nat.lt_irrefl _ (e' ▸ h))]; rfl
    rw [this] at e; exact e

theorem boundary (n' : Nat) (f : Nat → Bool) (s0 r : Nat) (hs0 : s0 < n' + 1) (hr : r < n' + 1) (h1 : f s0 = true) (h2 : f r = false) :
    ∃ s, s < n' + 1 ∧ f s = true ∧ f (nxt (n' + 1) s) = false := by
  rcases searchB (fun s => f s && !f (nxt (n' + 1) s)) (n' + 1) with ⟨s, hs, hb⟩ | hall
  · refine ⟨s, hs, ?_, ?_⟩
    · cases h : f s with
      | true => rfl
      | false => rw [h] at hb; exact Bool.noConfusion hb
    · cases h : f (nxt (n' + 1) s) with
      | false => rfl
      | true =>
        cases hfs : f s with
        | true => rw [hfs, h] at hb; exact Bool.noConfusion hb
        | false => rw [hfs] at hb; exact Bool.noConfusion hb
  · exfalso
    have hcl : ∀ s, s < n' + 1 → f s = true → f (nxt (n' + 1) s) = true := by
      intro s hs hfs
      have := hall s hs
      rw [hfs] at this
      cases h : f (nxt (n' + 1) s) with
      | true => rfl
      | false => rw [h] at this; exact Bool.noConfusion this
    cases Nat.lt_or_ge r s0 with
    | inr hge =>
      obtain ⟨d, rfl⟩ := LibNatSub.le_ex hge
      rw [walk n' f hcl s0 h1 d hr] at h2; exact Bool.noConfusion h2
    | inl hlt =>
      -- from s0 up to n', then 0, then from 0 up to r
      obtain ⟨d, hd⟩ := LibNatSub.le_ex (Nat.le_of_lt_succ hs0)
      have hn : f n' = true := by rw [hd]; exact walk n' f hcl s0 h1 d (by rw [← hd]; exact Nat.lt_succ_self n')
      have h0 : f 0 = true := by
        have := hcl n' (Nat.lt_succ_self n') hn
        have e : nxt (n' + 1) n' = 0 := by unfold nxt; rw [beq_self]; rfl
        rw [e] at this; exact this
      have := walk n' f hcl 0 h0 r (by rw [Nat.zero_add]; exact hr)
      rw [Nat.zero_add] at this; rw [this] at h2; exact Bool.noConfusion h2

theorem sel_true : ∀ (n : Nat) (f : Nat → Bool), AllL (fun x => f x = true) (selL n f)
  | 0, _ => trivial
  | n + 1, f => by
    show AllL _ (cond (f n) _ _)
    cases h : f n with
    | true => exact LibPrincMinor.all_app _ _ _ (sel_true n f) ⟨h, trivial⟩
    | false => exact sel_true n f

theorem sel_index : ∀ (n : Nat) (f : Nat → Bool) (s : Nat), s < n → f s = true → ∃ i, i < lenL (selL n f) ∧ nthD (selL n f) i = s
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, f, s, hs, hf => by
    show ∃ i, i < lenL (cond (f n) _ _) ∧ nthD (cond (f n) _ _) i = s
    cases Nat.lt_or_ge s n with
    | inl h =>
      obtain ⟨i, hi, e⟩ := sel_index n f s h hf
      cases f n with
      | true => exact ⟨i, by show i < lenL (appL _ [n]); rw [len_app1]; exact Nat.lt_succ_of_lt hi, by show nthD (appL _ [n]) i = s; rw [nth_app_lt _ _ _ hi, e]⟩
      | false => exact ⟨i, hi, e⟩
    | inr h =>
      have e : s = n := Nat.le_antisymm (Nat.le_of_lt_succ hs) h
      subst e
      rw [hf]
      exact ⟨lenL (selL s f), by show _ < lenL (appL _ [s]); rw [len_app1]; exact Nat.lt_succ_self _, nth_app_eq _ _⟩

variable {R : Type} (K : CRing R)

/-- **Proper-subset principal minor = 0.** -/
theorem PM_circ_zero (n' : Nat) (f : Nat → Bool) (s0 r : Nat) (hs0 : s0 < n' + 1) (hr : r < n' + 1) (h1 : f s0 = true) (h2 : f r = false) :
    PM K (n' + 1) f (Cn K (n' + 1)) = K.zero := by
  obtain ⟨s, hs, hfs, hfn⟩ := boundary n' f s0 r hs0 hr h1 h2
  obtain ⟨i, hi, hni⟩ := sel_index (n' + 1) f s hs hfs
  unfold PM
  rw [det_ext K _ _ (fun a b => cond (Nat.beq a i) K.zero (Cn K (n' + 1) (nthD (selL (n' + 1) f) a) (nthD (selL (n' + 1) f) b)))
    (fun a b ha hb => by
      cases Nat.decEq a i with
      | isTrue e =>
        subst e
        rw [beq_self, hni]
        show LibLegSum.indK (LibSum.toSemi K) (decide (nthD (selL (n' + 1) f) b = nxt (n' + 1) s)) = K.zero
        have hfb := LibTriCoefAll.nth_all _ _ b (sel_true (n' + 1) f) hb
        rw [decide_eq_false (fun e => by rw [e, hfn] at hfb; exact Bool.noConfusion hfb)]; rfl
      | isFalse e => rw [LibUnitRow.beq_ne e]; rfl)]
  exact LibDetRow.det_row_zero K _ _ i hi (fun j => by show cond (Nat.beq i i) _ _ = _; rw [beq_self]; rfl)

end LibCircMinors

#print axioms LibCircMinors.boundary
#print axioms LibCircMinors.sel_index
#print axioms LibCircMinors.PM_circ_zero

#print axioms LibCircMinors.searchB
#print axioms LibCircMinors.walk
#print axioms LibCircMinors.sel_true
