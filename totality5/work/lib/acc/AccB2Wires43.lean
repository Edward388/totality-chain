/-
  lib/acc/AccB2Wires43.lean — T46 shared library, P vs NP cell 5' (round 742). **Two wire bounds for depth-2
  MOD_2-of-MOD_6 circuits computing the second count bit.** Gates are y -> Fm (fm g) (|y and S_g| mod 6) for arbitrary
  gate functions fm g < 64, XORed at the top, with pairwise different gate sets (merging two gates on the same set
  into one count gate only lowers the wire count). Let m be the largest size of a non-affine gate, attained by g0, and
  W the total number of wires. Then n * n <= n + m * W (pairs_bound: pair counting over the non-affine gates), and if
  m >= 9 then some d >= m - 3 has (m / 3) * d <= W (top_bound: the top-degree coefficient of g0, window + partners).
  Together W >= max(n (n - 1) / m, (m / 3)(m - 3)), so W is at least of order n^{4/3}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAffPair
namespace LibAccB2Wires43
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le)
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd)
open LibAccMod3Gates (sz sz_gsum)
open LibAccDegCancel (allB)
open LibAccSubPeriod (Fm affine window)
open LibAccAffPair (aff_high pair_two elems elems_lt elems_nd elems_in elems_all elems_len)
open LibAccTopPartners (top_partners allB_of)
open LibAccPairCount2 (pair_count2F)

theorem ind_and_le (a b : Bool) : ind (a && b) ≤ ind a := by cases a <;> cases b <;> decide

theorem nonaff_of (m k : Nat) (h : sub (k + 2) (Fm m) = true) : affine m = false := by
  cases a : affine m
  · rfl
  · rw [aff_high m a k] at h; exact Bool.noConfusion h

/-- **Pair counting over the non-affine gates.** -/
theorem pairs_bound (n r m : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsz : ∀ g, g < r → affine (fm g) = false → sz (S g) n ≤ m) :
    n * n ≤ n + m * gsum (fun g => sz (S g) n) r := by
  let T : Nat → Nat → Bool := fun g b => S g b && !affine (fm g)
  have pc := pair_count2F n r m T
    (fun b c hb hc hbc => by
      obtain ⟨g, hg, h1, h2, h3⟩ := pair_two n r S (fun g => Fm (fm g)) hC b c hb hc hbc
      have na : affine (fm g) = false := nonaff_of (fm g) 0 h3
      refine ⟨g, hg, ?_, ?_⟩
      · show (S g b && !affine (fm g)) = true; rw [h1, na]; rfl
      · show (S g c && !affine (fm g)) = true; rw [h2, na]; rfl)
    (fun g hg => by
      cases a : affine (fm g)
      · have e : gsum (fun b => ind (T g b)) n = sz (S g) n := by
          rw [← sz_gsum]
          exact gsum_congr _ _ n (fun b _ => by show ind (S g b && !affine (fm g)) = ind (S g b); rw [a, Bool.not_false, Bool.and_true])
        rw [e]; exact hsz g hg a
      · have e : gsum (fun b => ind (T g b)) n = gsum (fun _ => 0) n :=
          gsum_congr _ _ n (fun b _ => by show ind (S g b && !affine (fm g)) = 0; rw [a, Bool.not_true, Bool.and_false]; rfl)
        rw [e, LibAccHashCnt.gsum_const, Nat.mul_zero]; exact Nat.zero_le m)
  have le1 : gsum (fun g => gsum (fun b => ind (T g b)) n) r ≤ gsum (fun g => sz (S g) n) r :=
    gsum_le _ _ r (fun g _ => by
      rw [← sz_gsum]
      exact gsum_le _ _ n (fun b _ => ind_and_le (S g b) (!affine (fm g))))
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) pc) (Nat.add_le_add_left (Nat.mul_le_mul_left m le1) n)

theorem le3_of (d t : Nat) : d + t ≤ d + 3 → t ≤ 3 := by
  induction d with
  | zero => intro h; rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ d ih => intro h; rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

/-- **The top-degree bound.** -/
theorem top_bound (n r m g0 : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => Fm (fm g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hfm : ∀ g, g < r → fm g < 64)
    (hsz : ∀ g, g < r → affine (fm g) = false → sz (S g) n ≤ m)
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j)
    (hg0 : g0 < r) (ha0 : affine (fm g0) = false) (hm0 : sz (S g0) n = m) (h9 : 9 ≤ m) :
    ∃ d, m ≤ d + 3 ∧ LibMod.dv 3 m * d ≤ gsum (fun g => sz (S g) n) r := by
  obtain ⟨d, hd1, hd2, hco⟩ := window (fm g0) (hfm g0 hg0) ha0 m h9
  have d3 : 3 ≤ d := by
    have a : 9 ≤ d + 3 := Nat.le_trans h9 hd1
    exact Nat.le_trans (by decide : 3 ≤ 6) (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ a)))
  obtain ⟨k, hk⟩ := Nat.le.dest d3
  have dk : d = k + 3 := by rw [← hk, Nat.add_comm]
  obtain ⟨t, ht⟩ := Nat.le.dest hd2
  rw [dk] at hco ht hd1
  let E := elems (S g0) n
  have Elen : E.length = k + 3 + t := by rw [elems_len, hm0, ← ht]
  have hmax : ∀ g, g < r → sub (k + 3) (Fm (fm g)) = true → sz (S g) n ≤ k + 3 + t := fun g hg h => by
    rw [ht]; exact hsz g hg (nonaff_of (fm g) (k + 1) h)
  have hd' : ∀ g, g < r → g ≠ g0 → ∃ j, j < n ∧ S g j ≠ S g0 j := fun g hg hne => hdist g g0 hg hg0 hne
  have TP := fun q hq => top_partners n r k t q S (fun g => Fm (fm g)) hC g0 hg0 hco E (elems_nd _ n)
    (elems_lt _ n) (allB_of _ E (elems_in _ n)) (elems_all _ n) Elen hq hmax hd'
  cases t with
  | zero =>
    exfalso
    have c := TP (gsum (fun g => sz (S g) n) r + 1) (by rw [Nat.mul_zero]; exact Nat.zero_le _)
    have c2 : gsum (fun g => sz (S g) n) r + 1 ≤ (gsum (fun g => sz (S g) n) r + 1) * (k + 3) := by
      rw [Nat.mul_succ]; exact Nat.le_add_left _ _
    exact Nat.not_succ_le_self _ (Nat.le_trans c2 c)
  | succ t =>
    have t3 : t + 1 ≤ 3 := le3_of (k + 3) (t + 1) (by rw [ht]; exact hd1)
    have q3 : LibMod.dv 3 m * 3 ≤ m := by
      have s := LibMod.spec 3 m
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq s.symm)
    have hq : LibMod.dv 3 m * (t + 1) ≤ k + 3 + (t + 1) := by
      rw [ht]; exact Nat.le_trans (Nat.mul_le_mul_left _ t3) q3
    exact ⟨k + 3, hd1, TP (LibMod.dv 3 m) hq⟩

end LibAccB2Wires43

#print axioms LibAccB2Wires43.ind_and_le
#print axioms LibAccB2Wires43.nonaff_of
#print axioms LibAccB2Wires43.pairs_bound
#print axioms LibAccB2Wires43.le3_of
#print axioms LibAccB2Wires43.top_bound
