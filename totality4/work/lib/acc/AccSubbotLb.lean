/-
  lib/acc/AccSubbotLb.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 168 (Shrink, sub-step Sh3):
  Subbotovskaya's lower bound for parity. Every De Morgan formula computing the parity of m variables (with any
  polarity) has L leaves with m^3 ≤ L^2, i.e. L ≥ m^{3/2} (par_lb). Proof: by induction on m and, inside, on the size:
  a leaf on a variable outside the list is removed by fixing it (outVar_some, lvR_rs); a formula that is not normal
  for the busiest variable x_i is shrunk (fix_step); otherwise one value of x_i leaves a formula for parity of m-1
  variables with 2·L' + 3·l_i ≤ 2·L and L ≤ m·l_i (subbot_one, find_max, lv_sum), so 2m·L' ≤ (2m-3)·L, and
  (m-1)^3·4m^2 ≥ m^3·(2m-3)^2 closes the step (step_arith). This is the shrinkage exponent 3/2 for AND/OR formulas
  (Sh3), against exponent 1 once MOD gates are allowed (AccShrinkPar).
    xr_assoc, no_const, out_comp, restr_comp, sq_mono, cancel3, poly_ineq, step_arith, base, par_step, par_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotPar

namespace LibAccSubbotLb
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar

def Comp (F : BF) (p : Bool) (S : List Nat) : Prop := ∀ x, ev x F = xr p (par x S)

def P (m : Nat) : Prop :=
  ∀ (S : List Nat) (F : BF) (p : Bool), nd S → S.length = m + 1 → Comp F p S → (m + 1) * (m + 1) * (m + 1) ≤ lv F * lv F

theorem xr_assoc (p c b : Bool) : xr p (xr c b) = xr (xr p c) b := by
  cases p <;> cases c <;> cases b <;> rfl

theorem no_const (m : Nat) : ∀ (S : List Nat), nd S → S.length = m + 1 → ∀ v p, ¬ (∀ x, v = xr p (par x S))
  | [], _, h => fun _ _ _ => Nat.noConfusion h
  | k :: T, hS, _ => fun v p => par_nc k T hS p v

theorem out_comp (F : BF) (p : Bool) (S : List Nat) (hF : Comp F p S) (j : Nat) (hj : memB j S = false) (c : Bool) :
    ∀ x, evR x (rs j c F) = xr p (par x S) := fun x => by
  rw [ev_rs, hF, par_out x j c S hj]

theorem restr_comp (F : BF) (p : Bool) (S : List Nat) (hS : nd S) (hF : Comp F p S) (i : Nat) (hi : memB i S = true)
    (c : Bool) : ∀ x, evR x (rs i c F) = xr (xr p c) (par x (er i S)) := fun x => by
  rw [ev_rs, hF, par_st x i c S hS hi, xr_assoc]

theorem sq_mono {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := Nat.mul_le_mul h h

/-- from 2M·g + 3L ≤ 2M·L, i.e. (2m+1)L + 3L, get 2M·g ≤ (2m+1)·L. -/
theorem cancel3 (m g L : Nat) (h : 2 * (m + 2) * g + 3 * L ≤ (2 * m + 1) * L + 3 * L) : 2 * (m + 2) * g ≤ (2 * m + 1) * L :=
  match Nat.lt_or_ge ((2 * m + 1) * L) (2 * (m + 2) * g) with
  | Or.inr hge => hge
  | Or.inl hlt => absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt (3 * L)) h) (Nat.lt_irrefl _)

theorem poly_ineq (m : Nat) :
    4 * (m + 2) * (m + 2) * ((m + 1) * (m + 1) * (m + 1)) =
      (2 * m + 1) * (2 * m + 1) * ((m + 2) * (m + 2) * (m + 2)) + (m + 2) * (m + 2) * (3 * m + 2) := by
  lib_nat

theorem step_arith (m g L l : Nat) (h1 : 2 * g + 3 * l ≤ 2 * L) (h2 : L ≤ (m + 2) * l)
    (h3 : (m + 1) * (m + 1) * (m + 1) ≤ g * g) : (m + 2) * (m + 2) * (m + 2) ≤ L * L := by
  have hA : 2 * (m + 2) * g + 3 * L ≤ (2 * m + 1) * L + 3 * L := by
    have e1 : (m + 2) * (2 * g + 3 * l) = 2 * (m + 2) * g + 3 * ((m + 2) * l) := by
      generalize (m + 2) = M
      lib_nat
    have e2 : (m + 2) * (2 * L) = (2 * m + 1) * L + 3 * L := by lib_nat
    have h1' := Nat.mul_le_mul_left (m + 2) h1
    rw [e1, e2] at h1'
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h2) _) h1'
  have hB := sq_mono (cancel3 m g L hA)
  have hC : 4 * (m + 2) * (m + 2) * ((m + 1) * (m + 1) * (m + 1)) ≤ (2 * m + 1) * (2 * m + 1) * (L * L) := by
    have e3 : 2 * (m + 2) * g * (2 * (m + 2) * g) = 4 * (m + 2) * (m + 2) * (g * g) := by
      generalize (m + 2) = M
      lib_nat
    have e4 : (2 * m + 1) * L * ((2 * m + 1) * L) = (2 * m + 1) * (2 * m + 1) * (L * L) := by
      generalize (2 * m + 1) = A
      lib_nat
    rw [e3, e4] at hB
    exact Nat.le_trans (Nat.mul_le_mul_left _ h3) hB
  rw [poly_ineq] at hC
  have hD := Nat.le_trans (Nat.le_add_right _ _) hC
  exact Nat.le_of_mul_le_mul_left hD (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem base : P 0 := fun _ F _ _ _ _ => sq_mono (lv_pos F)

theorem par_step (m : Nat) (IH : P m) : ∀ (n : Nat) (S : List Nat) (F : BF) (p : Bool), nd S → S.length = m + 1 + 1 →
    lv F ≤ n → Comp F p S → (m + 2) * (m + 2) * (m + 2) ≤ lv F * lv F
  | 0, _, F, _, _, _, hn, _ => absurd (Nat.le_trans (lv_pos F) hn) (fun h => Nat.noConfusion (Nat.eq_zero_of_le_zero h))
  | n + 1, S, F, p, hS, hL, hn, hF => by
    match hS2 : S, hL with
    | [], hL => exact Nat.noConfusion hL
    | k :: T, hL =>
      match ho : outVar (k :: T) F with
      | some j =>
        have hj := outVar_some (k :: T) j F ho
        have hc := out_comp F p (k :: T) hF j hj.1 false
        have hr := lvR_rs j false F
        match hrs : rs j false F, hc, hr with
        | .inl v, hc, _ => exact absurd (fun x => (hc x)) (no_const (m + 1) (k :: T) hS hL v p)
        | .inr G, hc, hr =>
          have hG : lv G + 1 ≤ lv F := Nat.le_trans (Nat.add_le_add_left hj.2 _) hr
          exact Nat.le_trans (par_step m IH n (k :: T) G p hS hL (Nat.le_of_succ_le_succ (Nat.le_trans hG hn)) hc)
            (sq_mono (Nat.le_trans (Nat.le_succ _) hG))
      | none =>
        have hsum := lv_sum (k :: T) hS F ho
        match find_max (fun i => li i F) T k with
        | ⟨i, hi, hmax⟩ =>
          have hLl : lv F ≤ (m + 2) * li i F := by
            rw [← hsum]
            have e : T.length + 1 = m + 2 := hL
            rw [e] at hmax
            exact hmax
          match hb : normB i F with
          | false =>
            match fix_step i F hb with
            | ⟨r, hev, hlv⟩ =>
              match r, hev, hlv with
              | .inl v, hev, _ => exact absurd (fun x => (hev x).trans (hF x)) (no_const (m + 1) (k :: T) hS hL v p)
              | .inr G, hev, hlv =>
                exact Nat.le_trans (par_step m IH n (k :: T) G p hS hL (Nat.le_of_succ_le_succ (Nat.le_trans hlv hn))
                  (fun x => (hev x).trans (hF x))) (sq_mono (Nat.le_trans (Nat.le_succ _) hlv))
          | true =>
            have hN := normal_of_normB i F hb
            have hS' := nd_er i (k :: T) hS
            have hL' : (er i (k :: T)).length = m + 1 := Nat.succ.inj ((len_er i (k :: T) hi).trans hL)
            match hlit : isLit i F with
            | true =>
              match lit_cases i F hlit with
              | ⟨b, eF, _⟩ =>
                have hc := restr_comp F p (k :: T) hS hF i hi false
                rw [eF, rs_lit] at hc
                exact absurd (fun x => hc x) (no_const m (er i (k :: T)) hS' hL' _ _)
            | false =>
              match subbot_one i F hN hlit with
              | ⟨c, hc1⟩ =>
                have hc := restr_comp F p (k :: T) hS hF i hi c
                match hrs : rs i c F, hc with
                | .inl v, hc => exact absurd (fun x => hc x) (no_const m (er i (k :: T)) hS' hL' v _)
                | .inr G, hc =>
                  rw [hrs] at hc1
                  exact step_arith m (lv G) (lv F) (li i F) hc1 hLl (IH (er i (k :: T)) G (xr p c) hS' hL' hc)

theorem par_lb : ∀ m, P m
  | 0 => base
  | m + 1 => fun S F p hS hL hF => par_step m (par_lb m) (lv F) S F p hS hL (Nat.le_refl _) hF

end LibAccSubbotLb

#print axioms LibAccSubbotLb.xr_assoc
#print axioms LibAccSubbotLb.no_const
#print axioms LibAccSubbotLb.out_comp
#print axioms LibAccSubbotLb.restr_comp
#print axioms LibAccSubbotLb.sq_mono
#print axioms LibAccSubbotLb.cancel3
#print axioms LibAccSubbotLb.poly_ineq
#print axioms LibAccSubbotLb.step_arith
#print axioms LibAccSubbotLb.base
#print axioms LibAccSubbotLb.par_step
#print axioms LibAccSubbotLb.par_lb
