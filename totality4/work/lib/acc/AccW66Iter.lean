/-
  lib/acc/AccW66Iter.lean — T46 shared library, P vs NP cell 5' (round 1328, the forced-set iteration).
  w66_iter: for a depth-2 MOD_6 circuit (k large gates L, small gates G of fan-in at most D, top reading the number
  of gates on mod 6) computing the second count bit on n inputs, and any set R of inputs, there is M with
  |R| <= (k+1)(k+2) M and the unit bound floor(M/(2k+1)) (t+1) <= sumDeg G ps + 11 (t D + 2)(t + 1) for all t.
  Rounds: pick an input p of what is left, track the odd-weight pattern of p (AccW66ForcedD.w66_or_forcedD with
  tracking bits from p), keep the forced rest; the affine conditions form a chain, so after k+2 rounds nothing is
  left (AccAffChain.aff_chain). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW66ForcedD
import lib.acc.AccAffChain
namespace LibAccW66Iter
open LibMod (md dv)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Alt (bx xs xs_congr beq_self)
open LibAccF2Shrink (cntX)
open LibAccWinAlt (od)
open LibAccParCirc (GD prj)
open LibAccUnitBlkD (wD dD)
open LibAccUnitBlk (nthW)
open LibAccAffChain (Pr aff_chain)

def mk : List (List Nat × Nat) → (Nat → Bool) → Nat → List GD
  | [], _, _ => []
  | g :: L, d, s => (g.1, g.2, cond (d s) 1 0) :: mk L d (s + 1)

theorem prj_mk (d : Nat → Bool) : ∀ (L : List (List Nat × Nat)) (s : Nat), prj (mk L d s) = L
  | [], _ => rfl
  | g :: L, s => by show (g.1, g.2) :: prj (mk L d (s + 1)) = g :: L; rw [prj_mk d L (s + 1)]

theorem len_mk (d : Nat → Bool) : ∀ (L : List (List Nat × Nat)) (s : Nat), (mk L d s).length = L.length
  | [], _ => rfl
  | _ :: L, s => congrArg Nat.succ (len_mk d L (s + 1))

theorem wD_mk (d : Nat → Bool) : ∀ (L : List (List Nat × Nat)) (s t : Nat), wD (mk L d s) t = nthW L t
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: L, s, t + 1 => wD_mk d L (s + 1) t

theorem dD_mk (d : Nat → Bool) : ∀ (L : List (List Nat × Nat)) (s t : Nat), t < L.length → dD (mk L d s) t = cond (d (s + t)) 1 0
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, s, 0, _ => rfl
  | _ :: L, s, t + 1, h => by
    show dD (mk L d (s + 1)) t = _
    rw [dD_mk d L (s + 1) t (Nat.lt_of_succ_lt_succ h), show s + 1 + t = s + (t + 1) by lib_nat]

theorem od_cond (b : Bool) : od (cond b 1 0) = b := by cases b <;> rfl

theorem ex_of_cnt (R : Nat → Bool) : ∀ n : Nat, cntX R n ≠ 0 → ∃ p, p < n ∧ R p = true
  | 0, h => absurd rfl h
  | n + 1, h => by
    cases e : R n
    · have h' : cntX R n ≠ 0 := fun z => h (by
        show sumN (fun p => cond (R p) 1 0) n + cond (R n) 1 0 = 0
        rw [e]; exact z)
      obtain ⟨p, hp, hr⟩ := ex_of_cnt R n h'
      exact ⟨p, Nat.lt_succ_of_lt hp, hr⟩
    · exact ⟨n, Nat.lt_succ_self n, e⟩

theorem beq_lt {i j : Nat} (h : i < j) : Nat.beq i j = false := by
  cases e : Nat.beq i j
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e ▸ h) (Nat.lt_irrefl _)

/-- Unit bound with value M. -/
def Bd (n : Nat) (L G : List (List Nat × Nat)) (D M : Nat) : Prop :=
  ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧ ∀ t : Nat, dv (2 * L.length + 1) M * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1)

theorem bd0 (n : Nat) (L G : List (List Nat × Nat)) (D : Nat) : Bd n L G D 0 := by
  refine ⟨[], trivial, trivial, fun t => ?_⟩
  have e : dv (2 * L.length + 1) 0 = 0 := (LibMod.md_unique (Nat.succ_pos _) (show 0 = (2 * L.length + 1) * 0 + 0 from rfl)).2
  rw [e, Nat.zero_mul]; exact Nat.zero_le _

theorem iter (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G) :
    ∀ (f j : Nat) (C Dp : Nat → Nat → Bool) (R : Nat → Bool), j + f = L.length + 2 →
      (∀ i i', i < i' → i' < j → Pr L.length C (fun i => C i L.length) Dp i i' = false) →
      (∀ i, i < j → Pr L.length C (fun i => C i L.length) Dp i i = true) →
      (∀ p, p < n → R p = true → ∀ i, i < j →
        bx (xs (fun t => C i t && od (wAt (nthW L t) p)) L.length) (C i L.length) = false) →
      ∃ M, cntX R n ≤ (L.length + 1) * f * M ∧ Bd n L G D M
  | 0, j, C, Dp, _, hj, hlow, hdiag, _ => by
    have := aff_chain L.length C (fun i => C i L.length) Dp j hlow hdiag
    rw [Nat.add_zero] at hj
    rw [hj] at this
    exact absurd this (Nat.not_succ_le_self _)
  | f + 1, j, C, Dp, R, hj, hlow, hdiag, hinv => by
    cases Nat.decEq (cntX R n) 0 with
    | isTrue h0 => exact ⟨0, by rw [h0]; exact Nat.zero_le _, bd0 n L G D⟩
    | isFalse h0 =>
      obtain ⟨p, hp, hRp⟩ := ex_of_cnt R n h0
      let k := L.length
      let dl : Nat → Bool := fun t => od (wAt (nthW L t) p)
      let L' := mk L dl 0
      have hk : L'.length = k := len_mk dl L 0
      have hc' : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L') x + cntGW G x)) = b2t (cntB x) := by
        rw [prj_mk]; exact hc
      obtain ⟨M1, R', c, hsub, hforce, htg, hcnt, hbd⟩ := LibAccW66ForcedD.w66_or_forcedD n L' G psi hc' x hx D hfan R
      rw [hk] at hforce htg hcnt hbd
      have hforce' : ∀ q, q < n → R' q = true → bx (xs (fun t => c t && od (wAt (nthW L t) q)) k) (c k) = false :=
        fun q hq hr => by
          have e := hforce q hq hr
          rw [xs_congr _ (fun t => c t && od (wAt (nthW L t) q)) k (fun t _ => by rw [wD_mk])] at e
          exact e
      have htg' : bx (xs (fun t => c t && dl t) k) (c k) = true := by
        rw [xs_congr _ (fun t => c t && od (dD L' t)) k (fun t ht => by
          show (c t && dl t) = (c t && od (dD (mk L dl 0) t))
          rw [dD_mk dl L 0 t ht, od_cond, Nat.zero_add])]
        exact htg
      let C' : Nat → Nat → Bool := fun i => cond (Nat.beq i j) c (C i)
      let Dp' : Nat → Nat → Bool := fun i => cond (Nat.beq i j) dl (Dp i)
      have eC : ∀ i, i < j → C' i = C i := fun i hi => by show cond (Nat.beq i j) c (C i) = C i; rw [beq_lt hi]; rfl
      have eD : ∀ i, i < j → Dp' i = Dp i := fun i hi => by show cond (Nat.beq i j) dl (Dp i) = Dp i; rw [beq_lt hi]; rfl
      have eCj : C' j = c := by show cond (Nat.beq j j) c (C j) = c; rw [beq_self]; rfl
      have eDj : Dp' j = dl := by show cond (Nat.beq j j) dl (Dp j) = dl; rw [beq_self]; rfl
      have hlow' : ∀ i i', i < i' → i' < j + 1 → Pr k C' (fun i => C' i k) Dp' i i' = false := fun i i' h1 h2 => by
        have hij : i < j := Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ h2)
        show bx (xs (fun t => C' i t && Dp' i' t) k) (C' i k) = false
        rw [eC i hij]
        cases Nat.lt_or_ge i' j with
        | inl q => rw [eD i' q]; exact hlow i i' h1 q
        | inr q =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ h2) q, eDj]
          exact hinv p hp hRp i hij
      have hdiag' : ∀ i, i < j + 1 → Pr k C' (fun i => C' i k) Dp' i i = true := fun i hi => by
        show bx (xs (fun t => C' i t && Dp' i t) k) (C' i k) = true
        cases Nat.lt_or_ge i j with
        | inl q => rw [eC i q, eD i q]; exact hdiag i q
        | inr q => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) q, eCj, eDj]; exact htg'
      have hinv' : ∀ q, q < n → R' q = true → ∀ i, i < j + 1 →
          bx (xs (fun t => C' i t && od (wAt (nthW L t) q)) k) (C' i k) = false := fun q hq hr i hi => by
        cases Nat.lt_or_ge i j with
        | inl h => rw [eC i h]; exact hinv q hq (hsub q hr) i h
        | inr h => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) h, eCj]; exact hforce' q hq hr
      obtain ⟨M2, hM2, hbd2⟩ := iter n L G psi hc x hx D hfan f (j + 1) C' Dp' R'
        (by rw [Nat.add_assoc, Nat.add_comm 1 f]; exact hj) hlow' hdiag' hinv'
      cases Nat.le_total M1 M2 with
      | inl q =>
        refine ⟨M2, ?_, hbd2⟩
        have a : (k + 1) * M1 ≤ (k + 1) * M2 := Nat.mul_le_mul_left _ q
        have e : (k + 1) * (f + 1) * M2 = (k + 1) * M2 + (k + 1) * f * M2 := by
          generalize (k + 1) = K; generalize M2 = Y; lib_nat
        rw [e]
        exact Nat.le_trans hcnt (Nat.add_le_add a hM2)
      | inr q =>
        refine ⟨M1, ?_, hbd⟩
        have a : (k + 1) * f * M2 ≤ (k + 1) * f * M1 := Nat.mul_le_mul_left _ q
        have e : (k + 1) * (f + 1) * M1 = (k + 1) * M1 + (k + 1) * f * M1 := by
          generalize (k + 1) = K; generalize M1 = Y; lib_nat
        rw [e]
        exact Nat.le_trans hcnt (Nat.add_le_add_left (Nat.le_trans hM2 a) _)

/-- **w66_iter.** -/
theorem w66_iter (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G) (R : Nat → Bool) :
    ∃ M, cntX R n ≤ (L.length + 1) * (L.length + 2) * M ∧ Bd n L G D M :=
  iter n L G psi hc x hx D hfan (L.length + 2) 0 (fun _ _ => false) (fun _ _ => false) R (Nat.zero_add _)
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _))

end LibAccW66Iter

#print axioms LibAccW66Iter.prj_mk
#print axioms LibAccW66Iter.len_mk
#print axioms LibAccW66Iter.wD_mk
#print axioms LibAccW66Iter.dD_mk
#print axioms LibAccW66Iter.od_cond
#print axioms LibAccW66Iter.ex_of_cnt
#print axioms LibAccW66Iter.beq_lt
#print axioms LibAccW66Iter.bd0
#print axioms LibAccW66Iter.iter
#print axioms LibAccW66Iter.w66_iter
