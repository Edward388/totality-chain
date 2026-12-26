/-
  lib/acc/AccBandGates.lean — T46 shared library, P vs NP cell 5' (round 1144). The gate-count bound of
  LibAccBigSmall without the gap between small and large fan-in: large gates need only fan-in at least U + 1.
  The vertex-degree bound needs fan-in U + 2 only for the given gate (deg_geB), so the double count bounds the inputs
  lying in some gate of fan-in at least U + 2 by the number of large gates (cover_good); inputs reached only by
  large gates of fan-in exactly U + 1 are at most (U + 1) times their number (cnt_union). Result (gates_band): some M
  has n <= M + (large gates) + (U + 1)*(large gates of fan-in U + 1) and M*M <= M + r*U*U.
    cnt_pos_of, exB_of, cnt_imp, cnt_or, cnt_union, deg_geB, cover_good, gates_band
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBigSmall
namespace LibAccBandGates
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl nc_dl)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccFacetList (subXL_congr cntS_eqOn)
open LibAccFacetLow (LowD)
open LibAccLowDeriv (tz0 ev_tz0)
open LibAccMaxBound (cnt)
open LibAccMaxBoundQ (max_bound_q cnt_le_mono)
open LibAccDegGe (cnt_congr cnt_false rmj rmj_ne cnt_rmj dS dT lowD_dS exB_any exB_any_t exB_any_f exists_max_q)
open LibAccCoverB (fact cof mul_cof fact_pos sumN sum_congr sum_le sum_swap sum_cond sum_const sum_ge_cnt cnt_le_n cof_anti)
open LibAccLowDegLarge (low_deg_large)
open LibAccBigSmall (cnt_gsum cnt_compl free_untouched)

theorem cnt_pos_of (P : Nat → Bool) (j : Nat) (h : P j = true) : ∀ n, j < n → 1 ≤ cnt P n
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, hj => by
    show 1 ≤ cnt P k + cond (P k) 1 0
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | .inl e => rw [← e, h]; exact Nat.le_add_left 1 _
    | .inr l => exact Nat.le_trans (cnt_pos_of P j h k l) (Nat.le_add_right _ _)

theorem exB_of (p : Nat → Bool) (g : Nat) (hp : p g = true) : ∀ r, g < r → exB_any p r = true
  | 0, l => absurd l (Nat.not_lt_zero g)
  | r + 1, l => by
    show (exB_any p r || p r) = true
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | .inl e => rw [← e, hp, Bool.or_true]
    | .inr l' => rw [exB_of p g hp r l']; rfl

theorem cnt_imp (P Q : Nat → Bool) (h : ∀ i, P i = true → Q i = true) : ∀ n, cnt P n ≤ cnt Q n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    show cnt P k + cond (P k) 1 0 ≤ cnt Q k + cond (Q k) 1 0
    refine Nat.add_le_add (cnt_imp P Q h k) ?_
    cases a : P k
    · exact Nat.zero_le _
    · rw [h k a]; exact Nat.le_refl _

theorem cnt_or (P Q : Nat → Bool) : ∀ n, cnt (fun i => P i || Q i) n ≤ cnt P n + cnt Q n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    show cnt (fun i => P i || Q i) k + cond (P k || Q k) 1 0 ≤ cnt P k + cond (P k) 1 0 + (cnt Q k + cond (Q k) 1 0)
    rw [Nat.add_assoc, Nat.add_left_comm (cond (P k) 1 0), ← Nat.add_assoc]
    refine Nat.add_le_add (cnt_or P Q k) ?_
    cases P k <;> cases Q k <;> decide

/-- **Union bound**: inputs touched by the gates with p touch at most the sum of their support sizes. -/
theorem cnt_union (S : Nat → Nat → Bool) (p : Nat → Bool) (n : Nat) : ∀ r,
    cnt (fun j => exB_any (fun g => p g && S g j) r) n ≤ sumN (fun g => cond (p g) (cnt (S g) n) 0) r
  | 0 => Nat.le_of_eq (cnt_false (fun j => exB_any (fun g => p g && S g j) 0) (fun _ => rfl) n)
  | r + 1 => by
    show cnt (fun j => exB_any (fun g => p g && S g j) r || (p r && S r j)) n
      ≤ sumN (fun g => cond (p g) (cnt (S g) n) 0) r + cond (p r) (cnt (S r) n) 0
    refine Nat.le_trans (cnt_or _ _ n) (Nat.add_le_add (cnt_union S p n r) ?_)
    cases p r
    · exact Nat.le_of_eq (cnt_false (fun j => false && S r j) (fun _ => rfl) n)
    · exact Nat.le_of_eq (cnt_congr _ _ n (fun i _ => rfl))

theorem deg_geB (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (j : Nat) (hj : j < n) (hT : 3 ≤ T)
    (hD : LowD n r (T + 1) S t) (q : Nat → Bool) (hq : ∀ g, q g = false → ∀ i, S g i = false)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (g : Nat) (hg : g < r) (hgj : S g j = true) (hfg : T + 2 ≤ cnt (S g) n) : cnt (S g) n ≤ cnt (fun g => S g j) r := by
  have qof : ∀ h, S h j = true → q h = true := fun h e => by
    cases c : q h
    · rw [hq h c j] at e; exact Bool.noConfusion e
    · rfl
  obtain ⟨g0, l0, q0, m⟩ := exists_max_q (fun g => S g j) (fun g => cnt (dS S j g) n) r g hg hgj
  have sz : ∀ h, S h j = true → cnt (dS S j h) n + 1 = cnt (S h) n := fun h hh => by
    rw [cnt_congr (dS S j h) (rmj (S h) j) n (fun i _ => by show (S h j && rmj (S h) j i) = _; rw [hh]; rfl)]
    exact cnt_rmj (S h) j hh n hj
  have hfan0 : T + 1 ≤ cnt (dS S j g0) n :=
    Nat.le_of_succ_le_succ (show T + 1 + 1 ≤ cnt (dS S j g0) n + 1 by
      rw [sz g0 q0]
      refine Nat.le_trans hfg ?_
      rw [← sz g hgj, ← sz g0 q0]
      exact Nat.succ_le_succ (m g hg hgj))
  have hdist0 : ∀ h, h < r → h ≠ g0 → (∀ i, i < n → dS S j g0 i = dS S j h i) → False := fun h hh hne e => by
    cases a : S h j
    · have z : cnt (dS S j g0) n = 0 := by
        rw [cnt_congr _ (dS S j h) n e]
        exact cnt_false _ (fun i => by show (S h j && rmj (S h) j i) = false; rw [a]; rfl) n
      rw [z] at hfan0; exact Nat.not_succ_le_zero _ hfan0
    · apply hdist g0 h l0 hh (qof g0 q0) (qof h a) (fun e' => hne e'.symm)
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
    rw [q0]; exact nc_dl _ (hnc g0 l0 (qof g0 q0))
  have hq : ∀ h, h < r → S h j = false → ∀ i, dS S j h i = false := fun h _ a i => by
    show (S h j && rmj (S h) j i) = false; rw [a]; rfl
  have mb := max_bound_q n r T (dS S j) (dT S t j) g0 (lowD_dS n r T S t j hj hD) hT hfan0 hdist0 hmax l0 hnc0
    (fun g => S g j) q0 hq
  rw [← sz g hgj]
  exact Nat.le_trans (Nat.succ_le_succ (m g hg hgj)) mb


/-- **Inputs through a gate of fan-in at least T + 2 are at most the selected gates.** As cover_le_Bq, but the
  selected gates need only fan-in at least T + 1; counted are the inputs lying in some gate of fan-in >= T + 2. -/
theorem cover_good (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (hT : 3 ≤ T)
    (hD : LowD n r (T + 1) S t) (q : Nat → Bool) (hq : ∀ g, q g = false → ∀ i, S g i = false)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan1 : ∀ g, g < r → q g = true → T + 1 ≤ cnt (S g) n) :
    cnt (fun j => exB_any (fun g => S g j && Nat.ble (T + 2) (cnt (S g) n)) r) n ≤ cnt q r := by
  have hs1 : ∀ g, g < r → q g = true → 1 ≤ cnt (S g) n := fun g hg hqg =>
    Nat.le_trans (Nat.succ_le_succ (Nat.zero_le T)) (hfan1 g hg hqg)
  have tot : sumN (fun g => sumN (fun j => cond (S g j) (cof n (cnt (S g) n)) 0) n) r = fact n * cnt q r := by
    refine Eq.trans (sum_congr _ (fun g => cond (q g) (fact n) 0) r (fun g hg => ?_)) (sum_cond q (fact n) r)
    show sumN (fun j => cond (S g j) (cof n (cnt (S g) n)) 0) n = cond (q g) (fact n) 0
    cases c : q g
    · rw [sum_cond, cnt_false _ (hq g c) n]; rfl
    · rw [sum_cond, Nat.mul_comm, mul_cof n _ (hs1 g hg c) (cnt_le_n _ n)]; rfl
  have per : ∀ j, j < n → cond (exB_any (fun g => S g j && Nat.ble (T + 2) (cnt (S g) n)) r) (fact n) 0
      ≤ sumN (fun g => cond (S g j) (cof n (cnt (S g) n)) 0) r := fun j hj => by
    cases a : exB_any (fun g => S g j && Nat.ble (T + 2) (cnt (S g) n)) r
    · exact Nat.zero_le _
    · obtain ⟨g1, l1, q1⟩ := exB_any_t _ r a
      have s1 : S g1 j = true := by revert q1; cases S g1 j <;> intro h <;> first | rfl | exact Bool.noConfusion h
      have f1 : T + 2 ≤ cnt (S g1) n := Nat.le_of_ble_eq_true (by revert q1; rw [s1]; exact id)
      obtain ⟨g0, l0, q0, m⟩ := exists_max_q (fun g => S g j) (fun g => cnt (S g) n) r g1 l1 s1
      have dg := deg_geB n r T S t j hj hT hD q hq hnc hdist g0 l0 q0 (Nat.le_trans f1 (m g1 l1 s1))
      have lo := sum_ge_cnt (fun g => S g j) (fun g => cof n (cnt (S g) n)) (cof n (cnt (S g0) n)) r
        (fun g hg p => cof_anti n _ _ (cnt_pos_of _ j p n hj) (m g hg p) (cnt_le_n _ n))
      refine Nat.le_trans ?_ lo
      show fact n ≤ cof n (cnt (S g0) n) * cnt (fun g => S g j) r
      rw [← mul_cof n _ (cnt_pos_of _ j q0 n hj) (cnt_le_n _ n), Nat.mul_comm]
      exact Nat.mul_le_mul_left _ dg
  have big := Nat.le_trans (sum_le _ _ n per) (Nat.le_of_eq (Eq.trans (sum_swap (fun j g => cond (S g j) (cof n (cnt (S g) n)) 0) r n) tot))
  rw [sum_cond] at big
  exact Nat.le_of_mul_le_mul_left big (fact_pos n)

/-- **Gate-count bound with large gates, band allowed.** An XOR of 0/1-weight MOD_3 gates computing the second count
  bit on n inputs whose gates are small (at most U inputs, U >= 3) or large (in q: non-constant, on pairwise different
  supports, at least U + 1 inputs) has some M with n <= M + (large gates) + (U + 1) * (large gates of exactly U + 1
  inputs) and M*M <= M + r*U*U. -/
theorem gates_band (n r U : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (q : Nat → Bool) (hU : 3 ≤ U)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsmall : ∀ g, g < r → q g = false → cnt (S g) n ≤ U)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan1 : ∀ g, g < r → q g = true → U + 1 ≤ cnt (S g) n) :
    ∃ M, n ≤ M + cnt q r + (U + 1) * cnt (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) r ∧ M * M ≤ M + r * (U * U) := by
  have L0 := low_deg_large n r U S t q (Nat.le_trans (Nat.le_succ 2) hU) hC hsmall
  have L1 : LowD n r (U + 1) (fun g i => q g && S g i) (fun g => cond (q g) (t g) tz0) := by
    intro L x hnd hlt hlen
    refine Eq.trans (subXL_congr L _ _ x (fun y _ => xsF_congr _ _ y r (fun g _ => ?_))) (L0 L x hnd hlt hlen)
    show ev (cond (q g) (t g) tz0) (cntS (fun i => q g && S g i) y n) = ev (cond (q g) (t g) tz0) (cntS (S g) y n)
    cases a : q g
    · show ev tz0 _ = ev tz0 _
      rw [ev_tz0, ev_tz0]
    · show ev (t g) _ = ev (t g) _
      rw [cntS_eqOn (fun i => true && S g i) (S g) y n (fun i _ => by cases S g i <;> rfl)]
  have same : ∀ g, q g = true → cnt (fun i => q g && S g i) n = cnt (S g) n := fun g a =>
    cnt_congr _ _ n (fun i _ => by show (q g && S g i) = S g i; rw [a]; rfl)
  have good := cover_good n r U (fun g i => q g && S g i) (fun g => cond (q g) (t g) tz0) hU L1 q
    (fun g a i => by show (q g && S g i) = false; rw [a]; rfl)
    (fun g hg a => by show nc (cond (q g) (t g) tz0) = true; rw [a]; exact hnc g hg a)
    (fun g g' hg hg' a a' hne e => hdist g g' hg hg' a a' hne (fun i hi => by
      have ei := e i hi
      have u : (q g && S g i) = S g i := by rw [a]; rfl
      have v : (q g' && S g' i) = S g' i := by rw [a']; rfl
      rw [u, v] at ei; exact ei))
    (fun g hg a => by rw [same g a]; exact hfan1 g hg a)
  have band := cnt_union S (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) n r
  have sumB : sumN (fun g => cond (q g && Nat.beq (cnt (S g) n) (U + 1)) (cnt (S g) n) 0) r
      = (U + 1) * cnt (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) r := by
    refine Eq.trans (sum_congr _ (fun g => cond (q g && Nat.beq (cnt (S g) n) (U + 1)) (U + 1) 0) r (fun g _ => ?_))
      (sum_cond _ (U + 1) r)
    cases a : (q g && Nat.beq (cnt (S g) n) (U + 1))
    · rfl
    · have b : Nat.beq (cnt (S g) n) (U + 1) = true := by
        revert a; cases Nat.beq (cnt (S g) n) (U + 1) <;> cases q g <;> intro h <;> first | rfl | exact Bool.noConfusion h
      show cnt (S g) n = U + 1
      exact Nat.eq_of_beq_eq_true b
  rw [sumB] at band
  have split := cnt_imp (fun j => exB_any (fun g => q g && S g j) r)
    (fun j => exB_any (fun g => (q g && S g j) && Nat.ble (U + 2) (cnt (fun i => q g && S g i) n)) r
      || exB_any (fun g => (q g && Nat.beq (cnt (S g) n) (U + 1)) && S g j) r) (fun j hj => by
      obtain ⟨g, hg, hqs⟩ := exB_any_t _ r hj
      have qg : q g = true := by revert hqs; cases q g <;> intro h <;> first | rfl | exact Bool.noConfusion h
      have sg : S g j = true := by revert hqs; rw [qg]; exact id
      cases b : Nat.ble (U + 2) (cnt (S g) n)
      · have lt : ¬ U + 2 ≤ cnt (S g) n := Nat.not_le_of_not_ble_eq_true (by rw [b]; exact Bool.noConfusion)
        have e : cnt (S g) n = U + 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le lt)) (hfan1 g hg qg)
        have bb : ((q g && Nat.beq (cnt (S g) n) (U + 1)) && S g j) = true := by
          rw [qg, sg, e, LibAccSubXor.bself]; rfl
        rw [exB_of (fun g => (q g && Nat.beq (cnt (S g) n) (U + 1)) && S g j) g bb r hg, Bool.or_true]
      · have gg : ((q g && S g j) && Nat.ble (U + 2) (cnt (fun i => q g && S g i) n)) = true := by
          rw [same g qg, qg, sg, b]; rfl
        rw [exB_of (fun g => (q g && S g j) && Nat.ble (U + 2) (cnt (fun i => q g && S g i) n)) g gg r hg, Bool.true_or]) n
  have tb := Nat.le_trans split (Nat.add_le_add (Nat.le_trans (Nat.le_of_eq rfl) good) band |> Nat.le_trans (cnt_or _ _ n))
  refine ⟨LibAccDep2Sep.gsum (fun b => LibAccHashCnt.ind (!exB_any (fun g => q g && S g b) r)) n, ?_, free_untouched n r U S t q hC hsmall⟩
  have e := cnt_compl (fun j => exB_any (fun g => q g && S g j) r) n
  refine Nat.le_trans (Nat.le_of_eq e.symm) ?_
  rw [← cnt_gsum (fun b => !exB_any (fun g => q g && S g b) r) n, Nat.add_assoc, Nat.add_comm _ (cnt q r + _)]
  exact Nat.add_le_add_right tb _

end LibAccBandGates

#print axioms LibAccBandGates.cnt_pos_of
#print axioms LibAccBandGates.exB_of
#print axioms LibAccBandGates.cnt_imp
#print axioms LibAccBandGates.cnt_or
#print axioms LibAccBandGates.cnt_union
#print axioms LibAccBandGates.deg_geB
#print axioms LibAccBandGates.cover_good
#print axioms LibAccBandGates.gates_band
