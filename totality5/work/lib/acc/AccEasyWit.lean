/-
  lib/acc/AccEasyWit.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, easy-witness frame
  (I)): approximately easy witnesses. EasyA V q W Mm K x says some witness y of length 2^q with V x y = true has a
  formula of moduli ≤ Mm and code length ≤ W agreeing with its function in at least K places. If x has no such witness,
  every witness y is approximately hard (wit_hard), so the seed scan built from any witness decides gap satisfiability
  (scan_wit, via scan_tab).
    EasyA, wit_hard, scan_wit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScanTab

namespace LibAccEasyWit
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccHardExists LibAccScanTab
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibEulerCrit LibZp LibFFInst

def EasyA (V : List Bool → List Bool → Bool) (q W Mm K : Nat) (x : List Bool) : Prop :=
  ∃ y : List Bool, y.length = 2 ^ q ∧ V x y = true ∧ ∃ F : AF, ModLe Mm F ∧ 3 * szA F + lvA F ≤ W ∧
    K ≤ cntT (fun z => beq' (evA (asgB z) F) (lookT (cube q) y z)) (cube q)

/-- **No approximately easy witness: every witness is approximately hard.** -/
theorem wit_hard (V : List Bool → List Bool → Bool) (q W Mm K : Nat) (x y : List Bool)
    (hy : y.length = 2 ^ q) (hV : V x y = true) (hne : ¬ EasyA V q W Mm K x) :
    ∀ F : AF, ModLe Mm F → 3 * szA F + lvA F ≤ W →
      cntT (fun z => beq' (evA (asgB z) F) (lookT (cube q) y z)) (cube q) < K := by
  intro F hM hW
  cases Nat.decLt (cntT (fun z => beq' (evA (asgB z) F) (lookT (cube q) y z)) (cube q)) K with
  | isTrue h => exact h
  | isFalse h => exact absurd ⟨y, hy, hV, F, hM, hW, Nat.ge_of_not_lt h⟩ hne

/-- **The scan built from any witness of an x without approximately easy witnesses decides gap satisfiability.** -/
theorem scan_wit (V : List Bool → List Bool → Bool) (x y : List Bool)
    (m t kk M d Mm K : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (hy : y.length = 2 ^ ((k m + 1) * 2 ^ (t + 1))) (hV : V x y = true)
    (hne : ¬ EasyA V ((k m + 1) * 2 ^ (t + 1)) (3 * (szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1) +
        lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk)))) Mm K x)
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * K ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let f := lookT (cube ((k m + 1) * 2 ^ (t + 1))) y
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) :=
  scan_tab m t kk M d Mm K D y hp hT hM hD (wit_hard V _ _ Mm K x y hy hV hne) hK

end LibAccEasyWit

#print axioms LibAccEasyWit.wit_hard
#print axioms LibAccEasyWit.scan_wit
