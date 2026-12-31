/-
  lib/acc/AccDegGe.lean — T46 shared library, P vs NP cell 5' (round 1139). Vertex degree at least support size for
  low-degree XORs of MOD_3 gates: the difference along input j, with the gates missing j given empty support
  (dS, dT, lowD_dS from LibAccLowDeriv.lowD_deriv), has degree below T; a gate containing j of largest differenced
  support (exists_max_q) is non-constant (nc_dl) and its support differs from all others, so the selected-gate
  bound LibAccMaxBoundQ.max_bound_q gives: number of gates containing j >= support size of any gate containing j
  (deg_ge). Removing one position lowers the support size by one (cnt_rmj).
    cnt_congr, cnt_false, rmj, rmj_ne, rmj_eq, cnt_rmj_lo, cnt_rmj, dS, dT, lowD_dS, exB_any, exB_any_t, exB_any_f,
    exists_max_q, deg_ge
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMaxBoundQ
namespace LibAccDegGe
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl nc_dl)
open LibAccSubXor (ev bself bne)
open LibAccSubXorTop (xsF)
open LibAccFacetCount (cntS xsF_congr)
open LibAccFacetList (memB nd Pm subXL subXL_congr cntS_eqOn)
open LibAccFacetLow (LowD)
open LibAccLowDeriv (tz0 ev_tz0 lowD_deriv)
open LibAccMaxBound (cnt)
open LibAccMaxBoundQ (max_bound_q)

theorem cnt_congr (P Q : Nat → Bool) : ∀ n, (∀ i, i < n → P i = Q i) → cnt P n = cnt Q n
  | 0, _ => rfl
  | k + 1, h => by
    show cnt P k + cond (P k) 1 0 = cnt Q k + cond (Q k) 1 0
    rw [cnt_congr P Q k (fun i l => h i (Nat.lt_succ_of_lt l)), h k (Nat.lt_succ_self k)]

theorem cnt_false (P : Nat → Bool) (h : ∀ i, P i = false) : ∀ n, cnt P n = 0
  | 0 => rfl
  | k + 1 => by
    show cnt P k + cond (P k) 1 0 = 0
    rw [cnt_false P h k, h k]; rfl

/-- The support with position j removed. -/
def rmj (P : Nat → Bool) (j : Nat) : Nat → Bool := fun i => P i && !memB [j] i

theorem rmj_ne (P : Nat → Bool) (j i : Nat) (h : i ≠ j) : rmj P j i = P i := by
  show (P i && !(Nat.beq i j || false)) = P i
  rw [bne i j h]; cases P i <;> rfl

theorem rmj_eq (P : Nat → Bool) (j : Nat) : rmj P j j = false := by
  show (P j && !(Nat.beq j j || false)) = false
  rw [bself]; cases P j <;> rfl

theorem cnt_rmj_lo (P : Nat → Bool) (j : Nat) : ∀ n, n ≤ j → cnt (rmj P j) n = cnt P n
  | 0, _ => rfl
  | k + 1, h => by
    show cnt (rmj P j) k + cond (rmj P j k) 1 0 = cnt P k + cond (P k) 1 0
    rw [cnt_rmj_lo P j k (Nat.le_of_succ_le h), rmj_ne P j k (Nat.ne_of_lt h)]

/-- **Removing one support position lowers the size by one.** -/
theorem cnt_rmj (P : Nat → Bool) (j : Nat) (hP : P j = true) : ∀ n, j < n → cnt (rmj P j) n + 1 = cnt P n
  | 0, h => absurd h (Nat.not_lt_zero j)
  | k + 1, h => by
    show cnt (rmj P j) k + cond (rmj P j k) 1 0 + 1 = cnt P k + cond (P k) 1 0
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl e =>
      rw [← e, rmj_eq, hP, cnt_rmj_lo P j j (Nat.le_refl j)]; rfl
    | .inr l =>
      rw [rmj_ne P j k (Nat.ne_of_gt l), ← cnt_rmj P j hP k l]
      cases P k <;> rfl

/-- The differenced family with the gates missing j given empty support. -/
def dS (S : Nat → Nat → Bool) (j : Nat) : Nat → Nat → Bool := fun g i => S g j && rmj (S g) j i
def dT (S : Nat → Nat → Bool) (t : Nat → T3) (j : Nat) : Nat → T3 := fun g => cond (S g j) (dl (t g)) tz0

theorem lowD_dS (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (j : Nat) (hj : j < n)
    (hD : LowD n r (T + 1) S t) : LowD n r T (dS S j) (dT S t j) := by
  intro L x hnd hlt hT
  refine Eq.trans (subXL_congr L _ _ x (fun y _ => xsF_congr _ _ y r (fun g _ => ?_))) (lowD_deriv n r T S t j hj hD L x hnd hlt hT)
  show ev (cond (S g j) (dl (t g)) tz0) (cntS (dS S j g) y n) = ev (cond (S g j) (dl (t g)) tz0) (cntS (Pm [j] (S g)) y n)
  cases a : S g j
  · show ev tz0 _ = ev tz0 _
    rw [ev_tz0, ev_tz0]
  · show ev (dl (t g)) _ = ev (dl (t g)) _
    rw [cntS_eqOn (dS S j g) (Pm [j] (S g)) y n (fun i _ => by show (S g j && rmj (S g) j i) = _; rw [a]; rfl)]

def exB_any (q : Nat → Bool) : Nat → Bool
  | 0 => false
  | r + 1 => exB_any q r || q r

theorem exB_any_t (q : Nat → Bool) : ∀ r, exB_any q r = true → ∃ g, g < r ∧ q g = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    have h' : (exB_any q r || q r) = true := h
    cases c : exB_any q r
    · rw [c, Bool.false_or] at h'; exact ⟨r, Nat.lt_succ_self r, h'⟩
    · obtain ⟨g, l, p⟩ := exB_any_t q r c; exact ⟨g, Nat.lt_succ_of_lt l, p⟩

theorem exB_any_f (q : Nat → Bool) : ∀ r, exB_any q r = false → ∀ g, g < r → q g = false
  | 0, _, g, l => absurd l (Nat.not_lt_zero g)
  | r + 1, h, g, l => by
    have h' : (exB_any q r || q r) = false := h
    cases c : exB_any q r
    · rw [c, Bool.false_or] at h'
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
      | .inl e => rw [e]; exact h'
      | .inr l' => exact exB_any_f q r c g l'
    · rw [c] at h'; exact Bool.noConfusion h'

/-- An index of largest f among the selected indices. -/
theorem exists_max_q (q : Nat → Bool) (f : Nat → Nat) : ∀ r g1, g1 < r → q g1 = true →
    ∃ g0, g0 < r ∧ q g0 = true ∧ ∀ g, g < r → q g = true → f g ≤ f g0
  | 0, g1, h, _ => absurd h (Nat.not_lt_zero g1)
  | r + 1, g1, h, hq => by
    cases a : q r
    · match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | .inl e => rw [e] at hq; rw [hq] at a; exact Bool.noConfusion a
      | .inr l =>
        obtain ⟨g0, l0, q0, m⟩ := exists_max_q q f r g1 l hq
        refine ⟨g0, Nat.lt_succ_of_lt l0, q0, fun g hg qg => ?_⟩
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hg) with
        | .inl e => rw [e] at qg; rw [qg] at a; exact Bool.noConfusion a
        | .inr l' => exact m g l' qg
    · cases b : exB_any q r
      · refine ⟨r, Nat.lt_succ_self r, a, fun g hg qg => ?_⟩
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hg) with
        | .inl e => rw [e]; exact Nat.le_refl _
        | .inr l' => rw [exB_any_f q r b g l'] at qg; exact Bool.noConfusion qg
      · obtain ⟨g2, l2, q2⟩ := exB_any_t q r b
        obtain ⟨g0, l0, q0, m⟩ := exists_max_q q f r g2 l2 q2
        cases Nat.lt_or_ge (f g0) (f r) with
        | inl lt =>
          refine ⟨r, Nat.lt_succ_self r, a, fun g hg qg => ?_⟩
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hg) with
          | .inl e => rw [e]; exact Nat.le_refl _
          | .inr l' => exact Nat.le_trans (m g l' qg) (Nat.le_of_lt lt)
        | inr ge =>
          refine ⟨g0, Nat.lt_succ_of_lt l0, q0, fun g hg qg => ?_⟩
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hg) with
          | .inl e => rw [e]; exact ge
          | .inr l' => exact m g l' qg

/-- **Vertex degree at least support size.** For a degree-below-(T+1) XOR of non-constant MOD_3 gates (T >= 3) on
  pairwise different supports below n, each of size at least T + 2, and an input j < n: every gate containing j has
  support size at most the number of gates containing j. -/
theorem deg_ge (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (j : Nat) (hj : j < n) (hT : 3 ≤ T)
    (hD : LowD n r (T + 1) S t) (hnc : ∀ g, g < r → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan : ∀ g, g < r → T + 2 ≤ cnt (S g) n)
    (g : Nat) (hg : g < r) (hgj : S g j = true) : cnt (S g) n ≤ cnt (fun g => S g j) r := by
  obtain ⟨g0, l0, q0, m⟩ := exists_max_q (fun g => S g j) (fun g => cnt (dS S j g) n) r g hg hgj
  have sz : ∀ h, S h j = true → cnt (dS S j h) n + 1 = cnt (S h) n := fun h hh => by
    rw [cnt_congr (dS S j h) (rmj (S h) j) n (fun i _ => by show (S h j && rmj (S h) j i) = _; rw [hh]; rfl)]
    exact cnt_rmj (S h) j hh n hj
  have hfan0 : T + 1 ≤ cnt (dS S j g0) n :=
    Nat.le_of_succ_le_succ (show T + 1 + 1 ≤ cnt (dS S j g0) n + 1 by rw [sz g0 q0]; exact hfan g0 l0)
  have hdist0 : ∀ h, h < r → h ≠ g0 → (∀ i, i < n → dS S j g0 i = dS S j h i) → False := fun h hh hne e => by
    cases a : S h j
    · have z : cnt (dS S j g0) n = 0 := by
        rw [cnt_congr _ (dS S j h) n e]
        exact cnt_false _ (fun i => by show (S h j && rmj (S h) j i) = false; rw [a]; rfl) n
      rw [z] at hfan0; exact Nat.not_succ_le_zero _ hfan0
    · apply hdist g0 h l0 hh (fun e' => hne e'.symm)
      intro i hi
      cases Nat.decEq i j with
      | isTrue ij => rw [ij, q0, a]
      | isFalse ij =>
        have ei := e i hi
        have u : dS S j g0 i = S g0 i := by
          show (S g0 j && rmj (S g0) j i) = _; rw [q0, rmj_ne _ j i ij]; rfl
        have v : dS S j h i = S h i := by
          show (S h j && rmj (S h) j i) = _; rw [a, rmj_ne _ j i ij]; rfl
        rw [u, v] at ei; exact ei
  have hmax : ∀ h, h < r → cnt (dS S j h) n ≤ cnt (dS S j g0) n := fun h hh => by
    cases a : S h j
    · rw [cnt_false _ (fun i => by show (S h j && rmj (S h) j i) = false; rw [a]; rfl) n]; exact Nat.zero_le _
    · exact m h hh a
  have hnc0 : nc (dT S t j g0) = true := by
    show nc (cond (S g0 j) (dl (t g0)) tz0) = true
    rw [q0]; exact nc_dl _ (hnc g0 l0)
  have hq : ∀ h, h < r → S h j = false → ∀ i, dS S j h i = false := fun h _ a i => by
    show (S h j && rmj (S h) j i) = false; rw [a]; rfl
  have mb := max_bound_q n r T (dS S j) (dT S t j) g0 (lowD_dS n r T S t j hj hD) hT hfan0 hdist0 hmax l0 hnc0
    (fun g => S g j) q0 hq
  rw [← sz g hgj]
  exact Nat.le_trans (Nat.succ_le_succ (m g hg hgj)) mb

end LibAccDegGe

#print axioms LibAccDegGe.cnt_congr
#print axioms LibAccDegGe.cnt_false
#print axioms LibAccDegGe.rmj_ne
#print axioms LibAccDegGe.rmj_eq
#print axioms LibAccDegGe.cnt_rmj_lo
#print axioms LibAccDegGe.cnt_rmj
#print axioms LibAccDegGe.lowD_dS
#print axioms LibAccDegGe.exB_any_t
#print axioms LibAccDegGe.exB_any_f
#print axioms LibAccDegGe.exists_max_q
#print axioms LibAccDegGe.deg_ge
