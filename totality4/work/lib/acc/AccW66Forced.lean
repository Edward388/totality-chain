/-
  lib/acc/AccW66Forced.lean — T46 shared library, P vs NP cell 5' (round 1314, unit bound or a large forced set).
  w66_or_forced: for a depth-2 MOD_6 circuit (k large gates L, small gates G of fan-in at most D, top reading the
  number of gates on mod 6) computing the second count bit on n inputs, there are M, a set R' of inputs and a mod-2
  combination c of the large gates such that c reads every input of R' with odd weight, n <= (k+1) M + |R'|, and the
  unit bound holds with m = M / (2k+1): m (t+1) <= sumDeg G ps + 11 (t D + 2)(t + 1) for all t.
  So either |R'| > n/2 (one combination of large gates reads more than half of the inputs oddly: wall W66par') or
  the small-gate wires are at least of order (n / ((k+1)(2k+1)))^2 / D. Built from AccPickBlocks.pick_blocks on the
  augmented vectors (weights mod 2, 1) and AccW66Blocks.w66_blocks. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66Blocks
import lib.acc.AccPickBlocks
namespace LibAccW66Forced
open LibMod (md dv)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccUnitBlk (nthW)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Alt (bx xs dot xs_congr beq_self)
open LibAccF2Shrink (cntX)
open LibAccF2Dep (sumN_congr)
open LibAccWinAlt (od md2_sum)
open LibAccPickBlocks (Good pick_blocks)

def nthF : List (Nat → Bool) → Nat → Nat → Bool
  | [], _, _ => false
  | b :: _, 0, q => b q
  | _ :: bs, j + 1, q => nthF bs j q

theorem good_sub (K S : Nat) (g : Nat → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (bs : List (Nat → Bool)) (R : Nat → Bool), Good K S g tgt R bs → ∀ j q, nthF bs j q = true → R q = true
  | [], _, _, _, _, h => Bool.noConfusion h
  | _ :: _, _, hg, 0, q, h => hg.1 q h
  | b :: bs, R, hg, j + 1, q, h => by
    have := good_sub K S g tgt bs _ hg.2.2.2 j q h
    cases e : R q
    · have t : (R q && !b q) = true := this
      rw [e] at t; exact Bool.noConfusion t
    · rfl

theorem good_disj (K S : Nat) (g : Nat → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (bs : List (Nat → Bool)) (R : Nat → Bool), Good K S g tgt R bs →
      ∀ j j' q, j < j' → nthF bs j q = true → nthF bs j' q = false
  | [], _, _, _, _, _, _, _ => rfl
  | _ :: _, _, _, _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | b :: bs, R, hg, 0, j' + 1, q, _, h => by
    show nthF bs j' q = false
    cases e : nthF bs j' q
    · rfl
    · have t : (R q && !b q) = true := good_sub K S g tgt bs _ hg.2.2.2 j' q e
      have hb : b q = true := h
      rw [hb] at t
      have hf : (R q && !true) = false := by cases R q <;> rfl
      rw [hf] at t; exact Bool.noConfusion t
  | _ :: bs, _, hg, j + 1, j' + 1, q, hj, h => good_disj K S g tgt bs _ hg.2.2.2 j j' q (Nat.lt_of_succ_lt_succ hj) h

theorem good_prop (K S : Nat) (g : Nat → Nat → Bool) (tgt : Nat → Bool) :
    ∀ (bs : List (Nat → Bool)) (R : Nat → Bool), Good K S g tgt R bs → ∀ j, j < bs.length →
      cntX (nthF bs j) S ≤ K ∧ ∀ i, i < K → xs (fun p => nthF bs j p && g p i) S = tgt i
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, hg, 0, _ => ⟨hg.2.1, hg.2.2.1⟩
  | _ :: bs, _, hg, j + 1, h => good_prop K S g tgt bs _ hg.2.2.2 j (Nat.lt_of_succ_lt_succ h)

theorem cnt_all : ∀ n : Nat, cntX (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by show sumN (fun _ => cond true 1 0) n + 1 = n + 1; exact congrArg (· + 1) (cnt_all n)

theorem lt_of_xs (S : Nat) (b : Nat → Bool) : cntX b S = sumN (fun p => cond (b p) 1 0 * 1) S :=
  sumN_congr _ _ (fun _ => (Nat.mul_one _).symm) S

/-- **w66_or_forced.** -/
theorem w66_or_forced (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G) :
    ∃ (M : Nat) (R' : Nat → Bool) (c : Nat → Bool),
      (∀ p, p < n → R' p = true → xs (fun t => c t && od (wAt (nthW L t) p)) L.length = true) ∧
      n ≤ (L.length + 1) * M + cntX R' n ∧
      ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
        ∀ t : Nat, dv (2 * L.length + 1) M * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  let k := L.length
  let W := 2 * k + 1
  let g : Nat → Nat → Bool := fun p i => cond (Nat.beq i k) true (od (wAt (nthW L i) p))
  let tgt : Nat → Bool := fun i => Nat.beq i k
  have lt_ne : ∀ i, i < k → Nat.beq i k = false := fun i hi => by
    cases e : Nat.beq i k
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl _)
  obtain ⟨bs, R', c, hg, _, hcnt, hc1, hc2⟩ := pick_blocks (k + 1) n g tgt k (Nat.lt_succ_self k) (beq_self k) n
    (fun _ => true) (by rw [cnt_all]; exact Nat.le_refl n)
  rw [cnt_all] at hcnt
  -- forced side
  have hck : c k = true := by
    have e : bx (dot c tgt k) (c k && Nat.beq k k) = true := hc2
    have hdz : dot c tgt k = false := by
      unfold dot
      rw [xs_congr _ (fun _ => false) k (fun i hi => by show (c i && Nat.beq i k) = false; rw [lt_ne i hi]; cases c i <;> rfl)]
      exact LibAccF2Alt.xs_ind.zero k
    rw [hdz, beq_self] at e
    cases hh : c k
    · rw [hh] at e; exact e
    · rfl
  have hforce : ∀ p, p < n → R' p = true → xs (fun t => c t && od (wAt (nthW L t) p)) k = true := fun p hp hR => by
    have e : bx (dot c (g p) k) (c k && g p k) = false := hc1 p hp hR
    have e2 : dot c (g p) k = xs (fun t => c t && od (wAt (nthW L t) p)) k := by
      unfold dot
      exact xs_congr _ _ k (fun i hi => by show (c i && cond (Nat.beq i k) true _) = _; rw [lt_ne i hi]; rfl)
    have e3 : g p k = true := by show cond (Nat.beq k k) true _ = true; rw [beq_self]; rfl
    rw [e2, hck, e3] at e
    generalize xs (fun t => c t && od (wAt (nthW L t) p)) k = z at e
    cases z
    · exact Bool.noConfusion e
    · rfl
  refine ⟨bs.length, R', c, hforce, hcnt, ?_⟩
  -- unit side
  let B : Nat → Nat → Bool := nthF bs
  have hWm : ∀ j C, j < dv W bs.length → C < W → W * j + C < bs.length := fun j C hj hC => by
    have hs := LibMod.spec W bs.length
    have a : W * j + C < W * (j + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hC _
    have b : W * (j + 1) ≤ W * dv W bs.length := Nat.mul_le_mul_left W hj
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a b) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hs.symm))
  refine LibAccW66Blocks.w66_blocks n L G psi hc x hx D hfan (k + 1) (dv W bs.length) (Nat.succ_pos k) B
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
      have z : ∀ q, B b q = false := fun q => nth_out bs b q q1
      show cntX (B b) n ≤ k + 1
      unfold cntX
      rw [LibAccW66Blocks.sumN_zero _ (fun p => by rw [z p]; rfl) n]; exact Nat.zero_le _
  · have gp := (good_prop (k + 1) n g tgt bs _ hg _ (hWm j C hj hC)).2 t (Nat.lt_succ_of_lt ht)
    have e : xs (fun p => B (W * j + C) p && od (wAt (nthW L t) p)) n = false := by
      rw [← lt_ne t ht]
      refine (xs_congr _ _ n (fun p _ => ?_)).trans gp
      show (B (W * j + C) p && od (wAt (nthW L t) p)) = (B (W * j + C) p && cond (Nat.beq t k) true _)
      rw [lt_ne t ht]; rfl
    show md 2 (sumN (fun q => cond (B (W * j + C) q) 1 0 * wAt (nthW L t) q) n) = 0
    rw [md2_sum, e]; rfl
  · have gp := (good_prop (k + 1) n g tgt bs _ hg _ (hWm j C hj hC)).2 k (Nat.lt_succ_self k)
    have e : xs (fun p => B (W * j + C) p && od 1) n = true := by
      have t1 : tgt k = true := beq_self k
      rw [← t1]
      refine (xs_congr _ _ n (fun p _ => ?_)).trans gp
      show (B (W * j + C) p && true) = (B (W * j + C) p && cond (Nat.beq k k) true _)
      rw [beq_self]; rfl
    show md 2 (cntX (B (W * j + C)) n) = 1
    rw [lt_of_xs, md2_sum _ (fun _ => 1), e]; rfl
where
  nth_out : ∀ (bs : List (Nat → Bool)) (j q : Nat), bs.length ≤ j → nthF bs j q = false
    | [], _, _, _ => rfl
    | _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
    | _ :: bs, j + 1, q, h => nth_out bs j q (Nat.le_of_succ_le_succ h)

end LibAccW66Forced

#print axioms LibAccW66Forced.good_sub
#print axioms LibAccW66Forced.good_disj
#print axioms LibAccW66Forced.good_prop
#print axioms LibAccW66Forced.cnt_all
#print axioms LibAccW66Forced.lt_of_xs
#print axioms LibAccW66Forced.w66_or_forced
