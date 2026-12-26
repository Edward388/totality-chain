/-
  lib/acc/AccCoverQ.lean — T46 shared library, P vs NP cell 5' (round 1142). Selected-gate versions of the vertex
  degree bound (deg_geQ) and the covering bound (cover_le_Bq), where gates outside q have empty support and the
  hypotheses are needed only for gates in q; combined with LibAccLowDegLarge.low_deg_large: in an XOR of MOD_3 gates
  computing the second count bit, with gates outside q of fan-in at most U (U >= 3) and the gates in q non-constant,
  on different supports of fan-in at least U + 2, the gates in q touch at most as many inputs as there are of them
  (big_cover).
    deg_geQ, cover_le_Bq, big_cover
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLowDegLarge
namespace LibAccCoverQ
set_option autoImplicit false
open LibAccDelta3 (T3 nc dl nc_dl)
open LibAccSubXor (ev)
open LibAccFacetCount (cntS)
open LibAccFacetLow (LowD)
open LibAccLowDeriv (tz0)
open LibAccMaxBound (cnt)
open LibAccMaxBoundQ (max_bound_q)
open LibAccDegGe (cnt_congr cnt_false rmj rmj_ne cnt_rmj dS dT lowD_dS exB_any exB_any_t exists_max_q)
open LibAccCoverB (fact cof mul_cof fact_pos sumN sum_congr sum_le sum_swap sum_cond sum_const sum_ge_cnt cnt_le_n cof_anti)

/-- **Vertex degree at least support size.** For a degree-below-(T+1) XOR of non-constant MOD_3 gates (T >= 3) on
  pairwise different supports below n, each of size at least T + 2, and an input j < n: every gate containing j has
  support size at most the number of gates containing j. -/
theorem deg_geQ (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (j : Nat) (hj : j < n) (hT : 3 ≤ T)
    (hD : LowD n r (T + 1) S t) (q : Nat → Bool) (hq : ∀ g, q g = false → ∀ i, S g i = false)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan : ∀ g, g < r → q g = true → T + 2 ≤ cnt (S g) n)
    (g : Nat) (hg : g < r) (hgj : S g j = true) : cnt (S g) n ≤ cnt (fun g => S g j) r := by
  have qof : ∀ h, S h j = true → q h = true := fun h e => by
    cases c : q h
    · rw [hq h c j] at e; exact Bool.noConfusion e
    · rfl
  obtain ⟨g0, l0, q0, m⟩ := exists_max_q (fun g => S g j) (fun g => cnt (dS S j g) n) r g hg hgj
  have sz : ∀ h, S h j = true → cnt (dS S j h) n + 1 = cnt (S h) n := fun h hh => by
    rw [cnt_congr (dS S j h) (rmj (S h) j) n (fun i _ => by show (S h j && rmj (S h) j i) = _; rw [hh]; rfl)]
    exact cnt_rmj (S h) j hh n hj
  have hfan0 : T + 1 ≤ cnt (dS S j g0) n :=
    Nat.le_of_succ_le_succ (show T + 1 + 1 ≤ cnt (dS S j g0) n + 1 by rw [sz g0 q0]; exact hfan g0 l0 (qof g0 q0))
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

/-- **Covered inputs at most selected gates** (gates outside q have empty support). A degree-below-(T+1) XOR (T >= 3) of r non-constant MOD_3 gates on pairwise
  different supports below n, each of size at least T + 2, touches at most r inputs below n. -/
theorem cover_le_Bq (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (hT : 3 ≤ T)
    (hD : LowD n r (T + 1) S t) (q : Nat → Bool) (hq : ∀ g, q g = false → ∀ i, S g i = false)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan : ∀ g, g < r → q g = true → T + 2 ≤ cnt (S g) n) :
    cnt (fun j => exB_any (fun g => S g j) r) n ≤ cnt q r := by
  have qof : ∀ h j, S h j = true → q h = true := fun h j e => by
    cases c : q h
    · rw [hq h c j] at e; exact Bool.noConfusion e
    · rfl
  have hs1 : ∀ g, g < r → q g = true → 1 ≤ cnt (S g) n := fun g hg hqg => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (T + 1))) (hfan g hg hqg)
  have tot : sumN (fun g => sumN (fun j => cond (S g j) (cof n (cnt (S g) n)) 0) n) r = fact n * cnt q r := by
    refine Eq.trans (sum_congr _ (fun g => cond (q g) (fact n) 0) r (fun g hg => ?_)) (sum_cond q (fact n) r)
    show sumN (fun j => cond (S g j) (cof n (cnt (S g) n)) 0) n = cond (q g) (fact n) 0
    cases c : q g
    · rw [sum_cond, LibAccDegGe.cnt_false _ (hq g c) n]; rfl
    · rw [sum_cond, Nat.mul_comm, mul_cof n _ (hs1 g hg c) (cnt_le_n _ n)]; rfl
  have per : ∀ j, j < n → cond (exB_any (fun g => S g j) r) (fact n) 0
      ≤ sumN (fun g => cond (S g j) (cof n (cnt (S g) n)) 0) r := fun j hj => by
    cases a : exB_any (fun g => S g j) r
    · exact Nat.zero_le _
    · obtain ⟨g1, l1, q1⟩ := exB_any_t _ r a
      obtain ⟨g0, l0, q0, m⟩ := exists_max_q (fun g => S g j) (fun g => cnt (S g) n) r g1 l1 q1
      have dg := deg_geQ n r T S t j hj hT hD q hq hnc hdist hfan g0 l0 q0
      have lo := sum_ge_cnt (fun g => S g j) (fun g => cof n (cnt (S g) n)) (cof n (cnt (S g0) n)) r
        (fun g hg p => cof_anti n _ _ (hs1 g hg (qof g j p)) (m g hg p) (cnt_le_n _ n))
      refine Nat.le_trans ?_ lo
      show fact n ≤ cof n (cnt (S g0) n) * cnt (fun g => S g j) r
      rw [← mul_cof n _ (hs1 g0 l0 (qof g0 j q0)) (cnt_le_n _ n), Nat.mul_comm]
      exact Nat.mul_le_mul_left _ dg
  have big := Nat.le_trans (sum_le _ _ n per) (Nat.le_of_eq (Eq.trans (sum_swap (fun j g => cond (S g j) (cof n (cnt (S g) n)) 0) r n) tot))
  rw [sum_cond] at big
  exact Nat.le_of_mul_le_mul_left big (fact_pos n)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (xsF_congr)
open LibAccFacetList (subXL_congr cntS_eqOn)
open LibAccLowDeriv (ev_tz0)
open LibAccLowDegLarge (low_deg_large)

/-- **The large gates of a second-count-bit circuit touch at most as many inputs as there are large gates.** Gates
  outside q have support size at most U (U >= 3); the gates in q are non-constant, on pairwise different supports,
  of size at least U + 2. -/
theorem big_cover (n r U : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (q : Nat → Bool) (hU : 3 ≤ U)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsmall : ∀ g, g < r → q g = false → cnt (S g) n ≤ U)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan : ∀ g, g < r → q g = true → U + 2 ≤ cnt (S g) n) :
    cnt (fun j => exB_any (fun g => q g && S g j) r) n ≤ cnt q r := by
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
  have same : ∀ g, q g = true → ∀ i, (q g && S g i) = S g i := fun g a i => by rw [a]; rfl
  exact cover_le_Bq n r U (fun g i => q g && S g i) (fun g => cond (q g) (t g) tz0) hU L1 q
    (fun g a i => by show (q g && S g i) = false; rw [a]; rfl)
    (fun g hg a => by show nc (cond (q g) (t g) tz0) = true; rw [a]; exact hnc g hg a)
    (fun g g' hg hg' a a' hne e => hdist g g' hg hg' a a' hne (fun i hi => by
      have ei := e i hi; rw [same g a i, same g' a' i] at ei; exact ei))
    (fun g hg a => by rw [cnt_congr _ (S g) n (fun i _ => same g a i)]; exact hfan g hg a)

end LibAccCoverQ

#print axioms LibAccCoverQ.deg_geQ
#print axioms LibAccCoverQ.cover_le_Bq
#print axioms LibAccCoverQ.big_cover
