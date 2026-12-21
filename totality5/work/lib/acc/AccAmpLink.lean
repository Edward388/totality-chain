/-
  lib/acc/AccAmpLink.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification (II) linked to the scan frame.
  The agreement count used by the scan frame (cntT over cube q of F's value against lookT (cube q) T) is the word
  agreement agr T (tabA q F) (cnt_agr). Hence if a formula F agrees with the table T = encAR (k m) R t y (length
  2^q = 2·R·2^t) in at least R·2^t + d places, there are advice positions A with (|A|+1)·n ≤ R such that y is the
  only n-bit z whose table F agrees with in that many places and which agrees with y on A (amp_link). Window 5 turns
  this into an exact ACC formula for y via the NP characterization and the ACC hypothesis.
    agr_agrT, agr_comm, cnt_agr, amp_link
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpR
import lib.acc.AccHardExists

namespace LibAccAmpLink
open Found.Pnp815 LibAccEwAF2 LibAccTailCount LibAccEwHit LibAccEwSplit LibAccNWPolys LibAccPrgNextBit LibAccHardExists
open LibAccJohnson1 LibAccAdvice LibAccAmpR LibZp LibEulerCrit

theorem agr_agrT : ∀ (u v : List Bool), agr u v = agrT u v
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    show eqb a b + agr u v = agrT u v + (match xor b a with | false => 1 | true => 0)
    rw [agr_agrT u v]
    have e : eqb a b = (match xor b a with | false => 1 | true => 0) := by cases a <;> cases b <;> rfl
    rw [e]; exact Nat.add_comm _ _

theorem agr_comm : ∀ (u v : List Bool), agr u v = agr v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    show eqb a b + agr u v = eqb b a + agr v u
    rw [agr_comm u v]
    have e : eqb a b = eqb b a := by cases a <;> cases b <;> rfl
    rw [e]

/-- **The scan frame's agreement count is the word agreement with the formula's table.** -/
theorem cnt_agr (q : Nat) (F : AF) (T : List Bool) (hT : T.length = 2 ^ q) :
    cntT (fun z => beq' (evA (asgB z) F) (lookT (cube q) T z)) (cube q) = agr T (tabA q F) := by
  rw [← agr_map, map_look' (cube q) T (LibAccConcatPos.nd_cube q) (hT.trans (LibAccEwAvg.len_cube q).symm),
    ← agr_agrT, agr_comm]
  rfl

/-- **Amplification linked to the scan frame.** -/
theorem amp_link (m : Nat) (hp : Prime1 (k m)) (hK : 2 ≤ k m + 1) (n R t c d q : Nat) (hR : R ≤ k m + 1)
    (hT : k m + 1 ≤ 2 ^ (t + 1)) (hcd : R * 2 ^ t = c * d) (hc : 1 ≤ c) (hRn : 2 * n * (c * c) ≤ R)
    (hq : 2 ^ q = 2 * (R * 2 ^ t)) (F : AF) (y : List Bool) (hy : y.length = n)
    (hya : R * 2 ^ t + d ≤ cntT (fun z => beq' (evA (asgB z) F) (lookT (cube q) (encAR (k m) R t y) z)) (cube q)) :
    ∃ A : List Nat, (A.length + 1) * n ≤ R ∧
      ∀ z, z.length = n →
        R * 2 ^ t + d ≤ cntT (fun w => beq' (evA (asgB w) F) (lookT (cube q) (encAR (k m) R t z) w)) (cube q) →
        agreeOn A y z = true → z = y := by
  have hl : ∀ z : List Bool, (encAR (k m) R t z).length = 2 ^ q := fun z => (len_encAR _ R t z).trans hq.symm
  have hfw : (tabA q F).length = 2 * (R * 2 ^ t) := by
    show (mapL (fun y => evA (asgB y) F) (cube q)).length = _
    rw [len_mapL, LibAccEwAvg.len_cube, hq]
  rw [cnt_agr q F _ (hl y)] at hya
  match amp_r m hp hK n R t c d hR hT hcd hc hRn (tabA q F) y hfw hy hya with
  | ⟨A, hA, hu⟩ =>
    exact ⟨A, hA, fun z hz hza hag => hu z hz (by rw [cnt_agr q F _ (hl z)] at hza; exact hza) hag⟩

end LibAccAmpLink

#print axioms LibAccAmpLink.agr_agrT
#print axioms LibAccAmpLink.agr_comm
#print axioms LibAccAmpLink.cnt_agr
#print axioms LibAccAmpLink.amp_link
