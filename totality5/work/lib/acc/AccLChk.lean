/-
  lib/acc/AccLChk.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the plain checker of the
  advice language. agrH f g s N counts the agreements of f and g on s, …, s+N−1 (head-first recursion);
  agr_agrH: agr T U = agrH (bitAt T) (bitAt U) 0 N for lists of length N. chkL F t q G K A y0 z checks
  K ≤ agreement of bitG F t z with the point values of G on getW (cube q) i, i < 2^q, and agreeOn A y0 z; with
  2^q = 2|F|·2^t it is true exactly when K ≤ cntT (… lookT (cube q) (encAG F t z) …) (cube q) and agreeOn A y0 z
  = true (chkL_sound, chkL_complete), the two conditions inside AdvDetG.
    agrH, agrH_shift, agr_agrH, agrH_congr, bitAt_mapL, bitAt_tabA, chkL, agr_chk, chkL_sound, chkL_complete
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBitCost

namespace LibAccLChk
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccAdvice LibAccAmpLink LibAccAmpG LibAccEncGBit LibAccBitG LibAccFieldTable LibKumTower

def agrH (f g : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | s, N + 1 => eqb (f s) (g s) + agrH f g (s + 1) N

theorem agrH_shift (a b : Bool) (as bs : List Bool) : ∀ (N s : Nat),
    agrH (bitAt (a :: as)) (bitAt (b :: bs)) (s + 1) N = agrH (bitAt as) (bitAt bs) s N
  | 0, _ => rfl
  | N + 1, s => by
    show eqb (bitAt as s) (bitAt bs s) + agrH (bitAt (a :: as)) (bitAt (b :: bs)) (s + 1 + 1) N =
      eqb (bitAt as s) (bitAt bs s) + agrH (bitAt as) (bitAt bs) (s + 1) N
    rw [agrH_shift a b as bs N (s + 1)]

theorem agr_agrH : ∀ (T U : List Bool), U.length = T.length → agr T U = agrH (bitAt T) (bitAt U) 0 T.length
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | a :: as, b :: bs, h => by
    show eqb a b + agr as bs = eqb a b + agrH (bitAt (a :: as)) (bitAt (b :: bs)) (0 + 1) as.length
    rw [agrH_shift, agr_agrH as bs (Nat.succ.inj h)]

theorem agrH_congr (f g f' g' : Nat → Bool) : ∀ (N s : Nat), (∀ i, i < s + N → f i = f' i) →
    (∀ i, i < s + N → g i = g' i) → agrH f g s N = agrH f' g' s N
  | 0, _, _, _ => rfl
  | N + 1, s, hf, hg => by
    have e : s + 1 + N = s + (N + 1) := by lib_nat
    have hs : s < s + (N + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos N)
    show eqb (f s) (g s) + agrH f g (s + 1) N = eqb (f' s) (g' s) + agrH f' g' (s + 1) N
    rw [hf s hs, hg s hs, agrH_congr f g f' g' N (s + 1) (fun i hi => hf i (e ▸ hi)) (fun i hi => hg i (e ▸ hi))]

theorem bitAt_mapL (h : List Bool → Bool) : ∀ (ws : List (List Bool)) (r : Nat), r < ws.length →
    bitAt (mapL h ws) r = h (getW ws r)
  | [], _, hr => absurd hr (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ws, r + 1, hr => bitAt_mapL h ws r (Nat.le_of_succ_le_succ hr)

theorem bitAt_tabA (q : Nat) (G : AF) (i : Nat) (hi : i < 2 ^ q) :
    bitAt (tabA q G) i = evA (asgB (getW (cube q) i)) G :=
  bitAt_mapL _ (cube q) i (by rw [LibAccEwAvg.len_cube]; exact hi)

section
variable {R : Type} (F : FFData R)

/-- The plain checker: agreement of the encoded witness with G above K, and agreement with y0 on A. -/
def chkL (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (y0 z : List Bool) : Bool :=
  match Nat.ble K (agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => agreeOn A y0 z
  | false => false

theorem agr_chk (t q : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (z : List Bool) :
    cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) =
      agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q) := by
  have hl : (encAG F t z).length = 2 ^ q := (len_encAG F t z).trans hq.symm
  have hm : (tabA q G).length = (encAG F t z).length := by
    rw [hl]; show (mapL (fun y => evA (asgB y) G) (cube q)).length = 2 ^ q
    rw [len_mapL, LibAccEwAvg.len_cube]
  rw [cnt_agr q G (encAG F t z) hl, agr_agrH _ _ hm, hl]
  exact agrH_congr _ _ _ _ (2 ^ q) 0 (fun i _ => (bitG_eq F t z i).symm)
    (fun i hi => bitAt_tabA q G i (by rw [Nat.zero_add] at hi; exact hi))

/-- **Soundness of the checker.** -/
theorem chkL_sound (t q : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (K : Nat) (A : List Nat)
    (y0 z : List Bool) (h : chkL F t q G K A y0 z = true) :
    K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) ∧ agreeOn A y0 z = true := by
  rw [agr_chk F t q hq G z]
  revert h
  unfold chkL
  cases hb : Nat.ble K (agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => exact fun h => ⟨Nat.le_of_ble_eq_true hb, h⟩
  | false => exact fun h => Bool.noConfusion h

/-- **Completeness of the checker.** -/
theorem chkL_complete (t q : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (K : Nat) (A : List Nat)
    (y0 z : List Bool)
    (hK : K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q))
    (hA : agreeOn A y0 z = true) : chkL F t q G K A y0 z = true := by
  rw [agr_chk F t q hq G z] at hK
  unfold chkL
  rw [Nat.ble_eq_true_of_le hK]
  exact hA

end

end LibAccLChk

#print axioms LibAccLChk.agrH_shift
#print axioms LibAccLChk.agr_agrH
#print axioms LibAccLChk.agrH_congr
#print axioms LibAccLChk.bitAt_mapL
#print axioms LibAccLChk.bitAt_tabA
#print axioms LibAccLChk.agr_chk
#print axioms LibAccLChk.chkL_sound
#print axioms LibAccLChk.chkL_complete
