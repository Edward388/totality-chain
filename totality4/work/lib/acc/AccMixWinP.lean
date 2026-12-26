/-
  lib/acc/AccMixWinP.lean — T46 shared library, P vs NP cell 5' (round 779). **The window table as a statement.**
  win_prop: for a mask h in Wtab, an offset o < 6 and counts a_k < 4 that are large (big), if some (dn, do) < 6 in the
  subgroup mask Gm (supp a) has bit (Dk h dn) ((o + do) mod 6), then there are d_k <= a_k with d_0+d_1+d_2+d_3 <= 3 and
  bit (Dk h ((12 - Nof d) mod 6)) ((o + 6 - Oof d) mod 6). It unpacks AccMixWin.win_all through anyB_get / anyB_intro.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixBridge
namespace LibAccMixWinP
set_option autoImplicit false
open LibAccMixWin (anyB allB allL bit Dk Gm Nof Oof supp big hyp dOK caseOK winW winAll win_all Wtab memL)
open LibAccMixBridge (allB_get)

theorem anyB_get (p : Nat → Bool) : ∀ n, anyB n p = true → ∃ i, i < n ∧ p i = true
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    have h' : (anyB n p || p n) = true := h
    cases a : anyB n p
    · rw [a] at h'
      exact ⟨n, Nat.lt_succ_self n, h'⟩
    · obtain ⟨i, hi, hp⟩ := anyB_get p n a
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩

theorem anyB_intro (p : Nat → Bool) : ∀ n i, i < n → p i = true → anyB n p = true
  | 0, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, hi, hp => by
    show (anyB n p || p n) = true
    cases Nat.lt_or_ge i n with
    | inl l => rw [anyB_intro p n i l hp]; rfl
    | inr g =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
      rw [← e, hp, Bool.or_true]

theorem allL_get (p : Nat → Bool) : ∀ (L : List Nat) (x : Nat), allL L p = true → memL L x = true → p x = true
  | [], _, _, hm => Bool.noConfusion hm
  | y :: ys, x, h, hm => by
    have h' : (p y && allL ys p) = true := h
    have hm' : (Nat.beq y x || memL ys x) = true := hm
    cases a : p y
    · rw [a] at h'; exact Bool.noConfusion h'
    · rw [a] at h'
      cases b : Nat.beq y x
      · rw [b] at hm'; exact allL_get p ys x h' hm'
      · rw [← LibMod.beq_true b]; exact a

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

/-- **The window table as a statement.** -/
theorem win_prop (h : Nat) (hm : memL Wtab h = true) (o a0 a1 a2 a3 : Nat) (ho : o < 6)
    (h0 : a0 < 4) (h1 : a1 < 4) (h2 : a2 < 4) (h3 : a3 < 4) (hb : big a0 a1 a2 a3 = true)
    (dn dO : Nat) (hdn : dn < 6) (hdO : dO < 6) (hg : bit (Gm (supp a0 a1 a2 a3)) (dn * 6 + dO) = true)
    (hv : bit (Dk h dn) ((o + dO) % 6) = true) :
    ∃ d0 d1 d2 d3, d0 ≤ a0 ∧ d1 ≤ a1 ∧ d2 ≤ a2 ∧ d3 ≤ a3 ∧ d0 + d1 + d2 + d3 ≤ 3 ∧
      bit (Dk h ((12 - Nof d0 d1 d2 d3) % 6)) ((o + 6 - Oof d2 d3) % 6) = true := by
  have w : winW h = true := allL_get winW Wtab h win_all hm
  have c : caseOK h o a0 a1 a2 a3 = true :=
    allB_get _ 4 (allB_get _ 4 (allB_get _ 4 (allB_get _ 4 (allB_get _ 6 w o ho) a0 h0) a1 h1) a2 h2) a3 h3
  have hy : hyp h o (supp a0 a1 a2 a3) = true :=
    anyB_intro _ 6 dn hdn (anyB_intro _ 6 dO hdO (by
      show (bit (Gm (supp a0 a1 a2 a3)) (dn * 6 + dO) && bit (Dk h dn) ((o + dO) % 6)) = true
      rw [hg, hv]; rfl))
  have c' : (!big a0 a1 a2 a3 || !hyp h o (supp a0 a1 a2 a3) || dOK h o a0 a1 a2 a3) = true := c
  rw [hb, hy] at c'
  have dk : dOK h o a0 a1 a2 a3 = true := c'
  obtain ⟨d0, e0, k0⟩ := anyB_get _ _ dk
  obtain ⟨d1, e1, k1⟩ := anyB_get _ _ k0
  obtain ⟨d2, e2, k2⟩ := anyB_get _ _ k1
  obtain ⟨d3, e3, k3⟩ := anyB_get _ _ k2
  exact ⟨d0, d1, d2, d3, Nat.le_of_lt_succ e0, Nat.le_of_lt_succ e1, Nat.le_of_lt_succ e2, Nat.le_of_lt_succ e3,
    Nat.le_of_ble_eq_true (and_l _ _ k3), and_r _ _ k3⟩

end LibAccMixWinP

#print axioms LibAccMixWinP.anyB_get
#print axioms LibAccMixWinP.anyB_intro
#print axioms LibAccMixWinP.allL_get
#print axioms LibAccMixWinP.and_l
#print axioms LibAccMixWinP.and_r
#print axioms LibAccMixWinP.win_prop
