/-
  T185 (Fagin: NP = ESO), part 17. found/Fg17 — the layout constraints
  under the natural order: if the encoding fits (offE m ≤ n^d), the layout
  constraints hold exactly when the separator of block i is at position
  offE i and the bit of tuple u in block i is at position offE i + 1 + num u.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg16

namespace Found

namespace Fg

open Gt

namespace TabP

variable (P : TabP) {B : FStr} (hN : ∀ x y, x < B.n → y < B.n → (ltR P.iLT B x y ↔ x < y)) (hn : 1 ≤ B.n)

theorem subOneAdd : (n : Nat) → 1 ≤ n → n - 1 + 1 = n
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => rfl

theorem subOneLe : (n : Nat) → n - 1 ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => Nat.le_succ k

include hn in
/-- a tuple of given value -/
theorem tup_of (len k : Nat) (hk : k < B.n ^ len) : ∃ xs, TabP.Tu B len xs ∧ num B.n xs = k :=
  ⟨iterL B.n len k, ⟨(iter_spec B.n hn len k hk).2.2, (iter_spec B.n hn len k hk).1⟩, (iter_spec B.n hn len k hk).2.1⟩

/-- the numeric layout -/
def SpOK (B : FStr) (i : Nat) : Prop := ∀ s, TabP.Tu B P.d s → (TabP.R1 B (P.iSp i) s ↔ num B.n s = offE B.n P.ar i)
def BpOK (B : FStr) (i : Nat) : Prop := ∀ u, TabP.Tu B (P.ar i) u → ∀ s, TabP.Tu B P.d s →
  (TabP.R2 B (P.iBp i) u s ↔ num B.n s = offE B.n P.ar i + 1 + num B.n u)

include hN hn in
theorem sp0_num (hfit : B.n < B.n ^ P.d) (s : List Nat) (hs : TabP.Tu B P.d s) :
    (∃ r, TabP.Tu B P.d r ∧ P.UnaryLast B r ∧ P.Sc B r s) ↔ num B.n s = offE B.n P.ar 0 :=
  ⟨fun ⟨r, hr, hu, hsc⟩ => by
      have e1 := (P.unaryLast_iff hN hn hr).1 hu
      have e2 := (P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).1 hsc
      rw [e2, e1]; rfl,
    fun h => by
      match tup_of (B := B) hn P.d (B.n - 1) (Nat.lt_of_le_of_lt (subOneLe _) hfit) with
      | ⟨r, hr, hrv⟩ =>
      have e1 : num B.n r + 1 = B.n := by rw [hrv]; exact subOneAdd _ hn
      refine ⟨r, hr, (P.unaryLast_iff hN hn hr).2 e1, (P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).2 ?_⟩
      rw [e1]; exact h⟩

include hN hn in
theorem sp0_ok (hfit : B.n < B.n ^ P.d)
    (hc : ∀ s, TabP.Tu B P.d s → (TabP.R1 B (P.iSp 0) s ↔ ∃ r, TabP.Tu B P.d r ∧ P.UnaryLast B r ∧ P.Sc B r s)) :
    P.SpOK B 0 := fun s hs => (hc s hs).trans (P.sp0_num hN hn hfit s hs)

include hN hn in
theorem bp_ok (i : Nat) (hsp : P.SpOK B i)
    (hc : ∀ u, TabP.Tu B (P.ar i) u → ∀ s, TabP.Tu B P.d s →
      (TabP.R2 B (P.iBp i) u s ↔ ((P.Mn B u ∧ ∃ r, TabP.Tu B P.d r ∧ TabP.R1 B (P.iSp i) r ∧ P.Sc B r s) ∨
        (∃ u', TabP.Tu B (P.ar i) u' ∧ ∃ r, TabP.Tu B P.d r ∧ P.Sc B u' u ∧ TabP.R2 B (P.iBp i) u' r ∧ P.Sc B r s)))) :
    P.BpOK B i := by
  have main : ∀ k u, TabP.Tu B (P.ar i) u → num B.n u = k → ∀ s, TabP.Tu B P.d s →
      (TabP.R2 B (P.iBp i) u s ↔ num B.n s = offE B.n P.ar i + 1 + k) := by
    intro k
    induction k with
    | zero =>
      intro u hu hk s hs
      refine (hc u hu s hs).trans ⟨fun h => ?_, fun h => ?_⟩
      · match h with
        | .inl ⟨_, r, hr, hsr, hsc⟩ =>
          rw [(P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).1 hsc, (hsp r hr).1 hsr]
        | .inr ⟨u', hu', _, _, hsc, _, _⟩ =>
          rw [(P.sc_iff hN hn (hu'.1.trans hu.1.symm) hu'.2 hu.2).1 hsc] at hk
          exact Nat.noConfusion hk
      · have hlt : offE B.n P.ar i < B.n ^ P.d := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_of_lt (h ▸ num_lt B.n s hs.2 |> fun q => by rw [hs.1] at q; exact q))
        match tup_of (B := B) hn P.d _ hlt with
        | ⟨r, hr, hrv⟩ =>
        exact .inl ⟨(P.mn_iff hN hn hu.2).2 hk, r, hr, (hsp r hr).2 hrv,
          (P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).2 (by rw [h, hrv])⟩
    | succ k ih =>
      intro u hu hk s hs
      refine (hc u hu s hs).trans ⟨fun h => ?_, fun h => ?_⟩
      · match h with
        | .inl ⟨hm, _⟩ =>
          rw [(P.mn_iff hN hn hu.2).1 hm] at hk
          exact Nat.noConfusion hk
        | .inr ⟨u', hu', r, hr, hsc1, hb, hsc2⟩ =>
          have e1 := (P.sc_iff hN hn (hu'.1.trans hu.1.symm) hu'.2 hu.2).1 hsc1
          rw [hk] at e1
          have e2 := (ih u' hu' (Nat.succ.inj e1).symm r hr).1 hb
          rw [(P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).1 hsc2, e2]
          rfl
      · have hu' := num_lt B.n u hu.2
        rw [hu.1, hk] at hu'
        have hk' : k < B.n ^ P.ar i := Nat.lt_of_succ_lt hu'
        have hs' := num_lt B.n s hs.2
        rw [hs.1, h] at hs'
        have hr' : offE B.n P.ar i + 1 + k < B.n ^ P.d := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hs')
        match tup_of (B := B) hn (P.ar i) k hk', tup_of (B := B) hn P.d _ hr' with
        | ⟨u', hu', hu'v⟩, ⟨r, hr, hrv⟩ =>
        exact .inr ⟨u', hu', r, hr, (P.sc_iff hN hn (hu'.1.trans hu.1.symm) hu'.2 hu.2).2 (by rw [hk, hu'v]),
          (ih u' hu' hu'v r hr).2 hrv, (P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).2 (by rw [h, hrv]; rfl)⟩
  exact fun u hu s hs => main (num B.n u) u hu rfl s hs

include hN hn in
theorem spS_num (i : Nat) (hbp : P.BpOK B i) (s : List Nat) (hs : TabP.Tu B P.d s) :
    (∃ u, TabP.Tu B (P.ar i) u ∧ ∃ r, TabP.Tu B P.d r ∧ P.Mx B u ∧ TabP.R2 B (P.iBp i) u r ∧ P.Sc B r s) ↔
    num B.n s = offE B.n P.ar (i + 1) :=
  ⟨fun ⟨u, hu, r, hr, hmx, hb, hsc⟩ => by
      have e1 := (P.mx_iff hN hn hu.2).1 hmx
      rw [hu.1] at e1
      have e2 := (hbp u hu r hr).1 hb
      rw [(P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).1 hsc, e2, Nat.add_assoc _ (num B.n u) 1, e1]
      rfl,
    fun h => by
      have hpos := pow_pos1 B.n hn (P.ar i)
      have hs' := num_lt B.n s hs.2
      rw [hs.1, h] at hs'
      have hu'' : B.n ^ P.ar i - 1 < B.n ^ P.ar i := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_of_eq (subOneAdd _ hpos))
      have hr' : offE B.n P.ar i + 1 + (B.n ^ P.ar i - 1) < B.n ^ P.d := by
        refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt hs')
        show offE B.n P.ar i + 1 + (B.n ^ P.ar i - 1) < offE B.n P.ar i + 1 + B.n ^ P.ar i
        exact Nat.add_lt_add_left hu'' _
      match tup_of (B := B) hn (P.ar i) _ hu'', tup_of (B := B) hn P.d _ hr' with
      | ⟨u, hu, huv⟩, ⟨r, hr, hrv⟩ =>
      refine ⟨u, hu, r, hr, (P.mx_iff hN hn hu.2).2 (by rw [huv, hu.1]; exact subOneAdd _ hpos),
        (hbp u hu r hr).2 (by rw [hrv, huv]), (P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).2 ?_⟩
      rw [h, hrv, Nat.add_assoc _ (B.n ^ P.ar i - 1) 1, subOneAdd _ hpos]
      rfl⟩

include hN hn in
theorem sp_succ_ok (i : Nat) (hbp : P.BpOK B i)
    (hc : ∀ s, TabP.Tu B P.d s → (TabP.R1 B (P.iSp (i + 1)) s ↔
      ∃ u, TabP.Tu B (P.ar i) u ∧ ∃ r, TabP.Tu B P.d r ∧ P.Mx B u ∧ TabP.R2 B (P.iBp i) u r ∧ P.Sc B r s)) :
    P.SpOK B (i + 1) := fun s hs => (hc s hs).trans (P.spS_num hN hn i hbp s hs)

include hN hn in
theorem lay_ok (hfit : B.n < B.n ^ P.d) (hL : P.CLay B) : ∀ i, i < P.m → P.SpOK B i ∧ P.BpOK B i
  | 0, h0 => have sp := P.sp0_ok hN hn hfit hL.1
      ⟨sp, P.bp_ok hN hn 0 sp (hL.2.1 0 h0)⟩
  | i + 1, h => match lay_ok hfit hL i (Nat.lt_of_succ_lt h) with
    | ⟨_, bpi⟩ => have sp := P.sp_succ_ok hN hn i bpi (hL.2.2 i h)
      ⟨sp, P.bp_ok hN hn (i + 1) sp (hL.2.1 (i + 1) h)⟩

include hN hn in
theorem bp_rhs (i : Nat) (hsp : P.SpOK B i) (hbp : P.BpOK B i) (u : List Nat) (hu : TabP.Tu B (P.ar i) u)
    (s : List Nat) (hs : TabP.Tu B P.d s) :
    ((P.Mn B u ∧ ∃ r, TabP.Tu B P.d r ∧ TabP.R1 B (P.iSp i) r ∧ P.Sc B r s) ∨
      (∃ u', TabP.Tu B (P.ar i) u' ∧ ∃ r, TabP.Tu B P.d r ∧ P.Sc B u' u ∧ TabP.R2 B (P.iBp i) u' r ∧ P.Sc B r s)) ↔
    num B.n s = offE B.n P.ar i + 1 + num B.n u := by
  constructor
  · intro h
    match h with
    | .inl ⟨hm, r, hr, hsr, hsc⟩ =>
      rw [(P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).1 hsc, (hsp r hr).1 hsr, (P.mn_iff hN hn hu.2).1 hm]
    | .inr ⟨u', hu', r, hr, hsc1, hb, hsc2⟩ =>
      rw [(P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).1 hsc2, (hbp u' hu' r hr).1 hb,
        (P.sc_iff hN hn (hu'.1.trans hu.1.symm) hu'.2 hu.2).1 hsc1]
      rfl
  · intro h
    have hs' := num_lt B.n s hs.2
    rw [hs.1, h] at hs'
    have hu' := num_lt B.n u hu.2
    rw [hu.1] at hu'
    match hk : num B.n u with
    | 0 =>
      have hlt : offE B.n P.ar i < B.n ^ P.d := by
        rw [hk] at hs'; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hs')
      match tup_of (B := B) hn P.d _ hlt with
      | ⟨r, hr, hrv⟩ =>
      exact .inl ⟨(P.mn_iff hN hn hu.2).2 hk, r, hr, (hsp r hr).2 hrv,
        (P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).2 (by rw [h, hrv, hk])⟩
    | k + 1 =>
      rw [hk] at hs' hu' h
      have hk' : k < B.n ^ P.ar i := Nat.lt_of_succ_lt hu'
      have hr' : offE B.n P.ar i + 1 + k < B.n ^ P.d := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt hs')
      match tup_of (B := B) hn (P.ar i) k hk', tup_of (B := B) hn P.d _ hr' with
      | ⟨u', hu'', hu'v⟩, ⟨r, hr, hrv⟩ =>
      exact .inr ⟨u', hu'', r, hr, (P.sc_iff hN hn (hu''.1.trans hu.1.symm) hu''.2 hu.2).2 (by rw [hk, hu'v]),
        (hbp u' hu'' r hr).2 (by rw [hrv, hu'v]), (P.sc_iff hN hn (hr.1.trans hs.1.symm) hr.2 hs.2).2 (by rw [h, hrv]; rfl)⟩

include hN hn in
/-- numeric layout relations satisfy the layout constraints -/
theorem num_lay (hfit : B.n < B.n ^ P.d) (hsp : ∀ i, i < P.m → P.SpOK B i) (hbp : ∀ i, i < P.m → P.BpOK B i)
    (h0 : 0 < P.m) : P.CLay B :=
  ⟨fun s hs => (hsp 0 h0 s hs).trans (P.sp0_num hN hn hfit s hs).symm,
   fun i hi u hu s hs => (hbp i hi u hu s hs).trans (P.bp_rhs hN hn i (hsp i hi) (hbp i hi) u hu s hs).symm,
   fun i hi s hs => (hsp (i + 1) hi s hs).trans (P.spS_num hN hn i (hbp i (Nat.lt_of_succ_lt hi)) s hs).symm⟩

end TabP

end Fg

end Found

#print axioms Found.Fg.TabP.sp0_ok
#print axioms Found.Fg.TabP.bp_ok
#print axioms Found.Fg.TabP.sp_succ_ok
#print axioms Found.Fg.TabP.lay_ok
#print axioms Found.Fg.TabP.bp_rhs
#print axioms Found.Fg.TabP.num_lay
#print axioms Found.Fg.TabP.subOneAdd
#print axioms Found.Fg.TabP.subOneLe
#print axioms Found.Fg.TabP.tup_of
#print axioms Found.Fg.TabP.sp0_num
#print axioms Found.Fg.TabP.spS_num
