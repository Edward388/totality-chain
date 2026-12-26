/-
  lib/acc/AccW66ForcedD.lean — T46 shared library, P vs NP cell 5' (round 1326, one round of the W66par' iteration).
  w66_or_forcedD: large gates with tracking bits d (AccParCirc.GD, pattern delta t = d mod 2), any starting set R of
  inputs. There are M, R' contained in R and a mod-2 combination c of the large gates (with constant c k) such that
  c reads every input p of R' with c'.v_p = c k (an affine condition on the odd-weight pattern v_p), the pattern
  delta violates it (c'.delta != c k), |R| <= (k+1) M + |R'|, and the unit bound holds with m = M / (2k+1).
  Built from AccPickBlocks.pick_blocks on augmented vectors (v_p, 1) with target (delta, 1) and
  AccW66BlocksD.w66_blocksD. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66BlocksD
import lib.acc.AccW66Forced
namespace LibAccW66ForcedD
open LibMod (md dv)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Alt (bx xs dot xs_congr beq_self)
open LibAccF2Shrink (cntX)
open LibAccF2Dep (sumN_congr)
open LibAccWinAlt (od md2_sum)
open LibAccPickBlocks (Good pick_blocks)
open LibAccParCirc (GD prj)
open LibAccUnitBlkD (wD dD)
open LibAccW66Forced (nthF good_sub good_disj good_prop lt_of_xs)

/-- **w66_or_forcedD.** -/
theorem w66_or_forcedD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G) (R : Nat → Bool) :
    ∃ (M : Nat) (R' : Nat → Bool) (c : Nat → Bool), (∀ p, R' p = true → R p = true) ∧
      (∀ p, p < n → R' p = true → bx (xs (fun t => c t && od (wAt (wD L t) p)) L.length) (c L.length) = false) ∧
      bx (xs (fun t => c t && od (dD L t)) L.length) (c L.length) = true ∧
      cntX R n ≤ (L.length + 1) * M + cntX R' n ∧
      ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
        ∀ t : Nat, dv (2 * L.length + 1) M * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  let k := L.length
  let W := 2 * k + 1
  let g : Nat → Nat → Bool := fun p i => cond (Nat.beq i k) true (od (wAt (wD L i) p))
  let tgt : Nat → Bool := fun i => cond (Nat.beq i k) true (od (dD L i))
  have lt_ne : ∀ i, i < k → Nat.beq i k = false := fun i hi => by
    cases e : Nat.beq i k
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl _)
  obtain ⟨bs, R', c, hg, hsub, hcnt, hc1, hc2⟩ := pick_blocks (k + 1) n g tgt k (Nat.lt_succ_self k)
    (show cond (Nat.beq k k) true _ = true by rw [beq_self]; rfl) (cntX R n) R (Nat.le_refl _)
  have hdl : ∀ (v : Nat → Bool), dot c v k = xs (fun t => c t && v t) k := fun _ => rfl
  have hforce : ∀ p, p < n → R' p = true → bx (xs (fun t => c t && od (wAt (wD L t) p)) k) (c k) = false := fun p hp hR => by
    have e : bx (dot c (g p) k) (c k && g p k) = false := hc1 p hp hR
    have e2 : dot c (g p) k = xs (fun t => c t && od (wAt (wD L t) p)) k :=
      xs_congr _ _ k (fun i hi => by show (c i && cond (Nat.beq i k) true _) = _; rw [lt_ne i hi]; rfl)
    have e3 : (c k && g p k) = c k := by show (c k && cond (Nat.beq k k) true _) = c k; rw [beq_self]; cases c k <;> rfl
    rw [e2, e3] at e; exact e
  have htg : bx (xs (fun t => c t && od (dD L t)) k) (c k) = true := by
    have e : bx (dot c tgt k) (c k && tgt k) = true := hc2
    have e2 : dot c tgt k = xs (fun t => c t && od (dD L t)) k :=
      xs_congr _ _ k (fun i hi => by show (c i && cond (Nat.beq i k) true _) = _; rw [lt_ne i hi]; rfl)
    have e3 : (c k && tgt k) = c k := by show (c k && cond (Nat.beq k k) true _) = c k; rw [beq_self]; cases c k <;> rfl
    rw [e2, e3] at e; exact e
  refine ⟨bs.length, R', c, hsub, hforce, htg, hcnt, ?_⟩
  -- unit side
  let B : Nat → Nat → Bool := nthF bs
  have hWm : ∀ j C, j < dv W bs.length → C < W → W * j + C < bs.length := fun j C hj hC => by
    have hs := LibMod.spec W bs.length
    have a : W * j + C < W * (j + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hC _
    have b : W * (j + 1) ≤ W * dv W bs.length := Nat.mul_le_mul_left W hj
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a b) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hs.symm))
  refine LibAccW66BlocksD.w66_blocksD n L G psi hc x hx D hfan (k + 1) (dv W bs.length) (Nat.succ_pos k) B
    (fun b b' q hne hb => ?_) (fun b => ?_) (fun j C t hj hC ht => ?_) (fun j C hj hC => ?_)
  · cases Nat.lt_or_ge b b' with
    | inl q1 => exact good_disj (k + 1) n g tgt bs _ hg b b' q q1 hb
    | inr q1 =>
      have q2 : b' < b := Nat.lt_of_le_of_ne q1 (fun e => hne e.symm)
      cases e : B b' q
      · rfl
      · have := good_disj (k + 1) n g tgt bs _ hg b' b q q2 e
        have hb' : nthF bs b q = true := hb
        rw [hb'] at this; exact Bool.noConfusion this
  · cases Nat.lt_or_ge b bs.length with
    | inl q1 => exact (good_prop (k + 1) n g tgt bs _ hg b q1).1
    | inr q1 =>
      have z : ∀ q, B b q = false := fun q => LibAccW66Forced.w66_or_forced.nth_out bs b q q1
      show cntX (B b) n ≤ k + 1
      unfold cntX
      rw [LibAccW66Blocks.sumN_zero _ (fun p => by rw [z p]; rfl) n]; exact Nat.zero_le _
  · have gp := (good_prop (k + 1) n g tgt bs _ hg _ (hWm j C hj hC)).2 t (Nat.lt_succ_of_lt ht)
    have e : xs (fun p => B (W * j + C) p && od (wAt (wD L t) p)) n = od (dD L t) := by
      have gt : tgt t = od (dD L t) := by show cond (Nat.beq t k) true _ = _; rw [lt_ne t ht]; rfl
      rw [← gt]
      refine (xs_congr _ _ n (fun p _ => ?_)).trans gp
      show (B (W * j + C) p && od (wAt (wD L t) p)) = (B (W * j + C) p && cond (Nat.beq t k) true _)
      rw [lt_ne t ht]; rfl
    show md 2 (sumN (fun q => cond (B (W * j + C) q) 1 0 * wAt (wD L t) q) n) = md 2 (dD L t)
    rw [md2_sum, e, LibAccWinAlt.md2_val (dD L t)]
  · have gp := (good_prop (k + 1) n g tgt bs _ hg _ (hWm j C hj hC)).2 k (Nat.lt_succ_self k)
    have e : xs (fun p => B (W * j + C) p && od 1) n = true := by
      have t1 : tgt k = true := by show cond (Nat.beq k k) true _ = true; rw [beq_self]; rfl
      rw [← t1]
      refine (xs_congr _ _ n (fun p _ => ?_)).trans gp
      show (B (W * j + C) p && true) = (B (W * j + C) p && cond (Nat.beq k k) true _)
      rw [beq_self]; rfl
    show md 2 (cntX (B (W * j + C)) n) = 1
    rw [lt_of_xs, md2_sum _ (fun _ => 1), e]; rfl

end LibAccW66ForcedD

#print axioms LibAccW66ForcedD.w66_or_forcedD
