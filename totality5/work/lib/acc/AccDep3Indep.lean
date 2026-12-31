import lib.acc.AccIndep
import lib.acc.AccDep3ZsK
import lib.acc.AccDep3Sub
/-
  lib/acc/AccDep3Indep.lean — T46 shared library, P vs NP cell 5' (round 407, wall W60/depth 3: no bad bottom gates on
  an independent set). Two inputs conflict when some bottom gate has nonzero weight mod 6 on both (cfl). On the greedy
  independent set X = GX cfl (AccIndep) no bottom gate has two nonzero X-positions (no_bad), so the depth-3 bound of
  AccDep3Sub applies with s = 0 and blocks of 6u inputs: if every input has at most D later conflicts, some K has
  n ≤ (D+1)(K 6u + 6u) and 2KJ ≤ 8(12+2Q) W_m + K whenever 8(12+2Q) 2^J ≤ K (dep3_indep). For bottom fan-in d and
  at most e bottom gates per input, D ≤ d e.
    anyN_of, cX_le_one, no_bad, dep3_indep
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Indep
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccHashCnt (ind)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccDep3Sub (abX BdX size_sub dep3_sub)
open LibAccDep3Pred (KbP)
open LibAccZsWin (anyN)
open LibAccIndep (GX indep greedy_size)

/-- bottom conflict: some gate t < R has nonzero weight on both inputs. -/
def cfl (ab : Nat → Nat → Nat) (R : Nat) (j' j : Nat) : Bool := anyN (fun t => Ns ab t j' && Ns ab t j) R

theorem anyN_of (f : Nat → Bool) (t : Nat) (h : f t = true) : ∀ R, t < R → anyN f R = true
  | 0, ht => absurd ht (Nat.not_lt_zero t)
  | R + 1, ht => by
    show (anyN f R || f R) = true
    match Nat.lt_or_ge t R with
    | .inl l => rw [anyN_of f t h R l]; rfl
    | .inr g =>
      have e : t = R := Nat.le_antisymm (Nat.le_of_lt_succ ht) g
      rw [← e, h]; cases anyN f t <;> rfl

theorem cX_le_one (Q : Nat → Bool) : ∀ n, (∀ j j', j < j' → j' < n → Q j = true → Q j' = true → False) → cX Q n ≤ 1
  | 0, _ => Nat.zero_le 1
  | n + 1, h => by
    show cX Q n + ind (Q n) ≤ 1
    cases hq : Q n with
    | false => exact cX_le_one Q n (fun j j' hjj hj' => h j j' hjj (Nat.lt_succ_of_lt hj'))
    | true =>
      have z : cX Q n = 0 := LibAccZsBlk.gsum_zero' (fun j => ind (Q j)) n (fun j hj => by
        cases hqj : Q j with
        | false => rfl
        | true => exact absurd (h j n hj (Nat.lt_succ_self n) hqj hq) id)
      rw [z]; exact Nat.le_refl 1

/-- **No bad bottom gate on the greedy independent set.** -/
theorem no_bad (ab : Nat → Nat → Nat) (R n t : Nat) (ht : t < R) : BdX (GX (cfl ab R)) n ab t = false := by
  have h1 : cX (fun j => Ns ab t j && GX (cfl ab R) j) n ≤ 1 := cX_le_one _ n (fun j j' hjj _ q q' => by
    cases hn : Ns ab t j with
    | false => rw [hn] at q; exact Bool.noConfusion q
    | true =>
      cases hn' : Ns ab t j' with
      | false => rw [hn'] at q'; exact Bool.noConfusion q'
      | true =>
        cases hx : GX (cfl ab R) j with
        | false => rw [hn, hx] at q; exact Bool.noConfusion q
        | true =>
          cases hx' : GX (cfl ab R) j' with
          | false => rw [hn', hx'] at q'; exact Bool.noConfusion q'
          | true =>
            have hc : cfl ab R j j' = true :=
              anyN_of (fun t => Ns ab t j && Ns ab t j') t (by rw [hn, hn']; rfl) R ht
            rw [indep (cfl ab R) j j' hx hx' hjj] at hc
            exact Bool.noConfusion hc)
  show Nat.ble 2 (cX (fun j => Ns ab t j && GX (cfl ab R) j) n) = false
  cases hb : Nat.ble 2 (cX (fun j => Ns ab t j && GX (cfl ab R) j) n) with
  | false => rfl
  | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true hb) h1) (by decide)

/-- **Depth-3 bound from bounded bottom conflicts.** -/
theorem dep3_indep (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u D : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hD : ∀ j', j' < n → gsum (fun j => cond (cfl ab R j' j) 1 0) n ≤ D)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K, n ≤ (D + 1) * (K * (6 * u) + 6 * u) ∧ ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
      2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  refine ⟨KbP (BdX (GX (cfl ab R)) n ab) R (abX (GX (cfl ab R)) n ab) (cntS (GX (cfl ab R)) n) u, ?_,
    fun J hJ => dep3_sub Q h6 n R r u ab hb wm hm T (GX (cfl ab R)) hu0 hu hc J hJ⟩
  have hs := size_sub (GX (cfl ab R)) n R ab u hu0
  have hs0 : cntS (BdX (GX (cfl ab R)) n ab) R = 0 :=
    LibAccDep3ZsK.cnt_zero_of _ R (fun t ht => no_bad ab R n t ht)
  rw [hs0, Nat.pow_zero, Nat.one_mul] at hs
  exact Nat.le_trans (greedy_size (cfl ab R) n D hD) (Nat.mul_le_mul_left _ hs)

end LibAccDep3Indep

#print axioms LibAccDep3Indep.anyN_of
#print axioms LibAccDep3Indep.cX_le_one
#print axioms LibAccDep3Indep.no_bad
#print axioms LibAccDep3Indep.dep3_indep
