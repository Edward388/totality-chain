/-
  lib/acc/AccFindHard.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the deterministic search
  for a hard instance at one length, without excluded middle. hardC x := (some y0 of length 2^w has V x y0) and
  easyB finds no easy witness for x. findH scans the words of length l in order and returns the first x with
  hardC x. If it returns x, then |x| = l, x has a witness and no easy witness (findH_some). If it returns nothing,
  every witness of every instance of length l has an easy witness formula (findH_none). This is the per-length
  dichotomy used by the final algorithm.
    firstC, firstC_sound, firstC_none, hardC, findH, findH_some, findH_none
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEasyCost

namespace LibAccFindHard
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split LibAccGapScan

def firstC (c : List Bool → Bool) : List (List Bool) → Option (List Bool)
  | [] => none
  | w :: ws => match c w with
    | true => some w
    | false => firstC c ws

theorem firstC_sound (c : List Bool → Bool) (n : Nat) :
    ∀ (ws : List (List Bool)) (x : List Bool), allLen n ws → firstC c ws = some x → x.length = n ∧ c x = true
  | [], _, _, h => nomatch h
  | w :: ws, x, ha, h => by
    revert h
    show (match c w with | true => some w | false => firstC c ws) = some x → _
    cases hc : c w with
    | true =>
      intro h
      have e : w = x := Option.some.inj h
      subst e
      exact ⟨ha.1, hc⟩
    | false => exact firstC_sound c n ws x ha.2

theorem firstC_none (c : List Bool → Bool) : ∀ ws : List (List Bool), firstC c ws = none → anyC c ws = false
  | [], _ => rfl
  | w :: ws, h => by
    revert h
    show (match c w with | true => some w | false => firstC c ws) = none → (c w || anyC c ws) = false
    cases c w with
    | true => intro h; exact nomatch h
    | false => intro h; exact firstC_none c ws h

/-- x is hard: it has a witness of length 2^w and no easy witness. -/
def hardC (V : List Bool → List Bool → Bool) (w Mh d Fb B : Nat) (x : List Bool) : Bool :=
  anyC (V x) (cube (2 ^ w)) && !easyB V x w Mh d Fb B

def findH (V : List Bool → List Bool → Bool) (l w Mh d Fb B : Nat) : Option (List Bool) :=
  firstC (hardC V w Mh d Fb B) (cube l)

theorem anyC_len (c : List Bool → Bool) (n : Nat) :
    ∀ ws : List (List Bool), allLen n ws → anyC c ws = true → ∃ y, y.length = n ∧ c y = true
  | [], _, h => nomatch h
  | w :: ws, ha, h => by
    revert h
    show (c w || anyC c ws) = true → _
    cases hc : c w with
    | true => intro _; exact ⟨w, ha.1, hc⟩
    | false => intro h; exact anyC_len c n ws ha.2 h

/-- **Found: a hard instance of length l.** -/
theorem findH_some (V : List Bool → List Bool → Bool) (l w Mh d Fb B : Nat) (x : List Bool)
    (h : findH V l w Mh d Fb B = some x) :
    x.length = l ∧ (∃ y0, y0.length = 2 ^ w ∧ V x y0 = true) ∧ easyB V x w Mh d Fb B = false := by
  have ⟨hl, hc⟩ := firstC_sound _ l (cube l) x (allLen_cube l) h
  refine ⟨hl, ?_, ?_⟩
  · revert hc
    show (anyC (V x) (cube (2 ^ w)) && !easyB V x w Mh d Fb B) = true → _
    cases ha : anyC (V x) (cube (2 ^ w)) with
    | true => intro _; exact anyC_len (V x) (2 ^ w) _ (allLen_cube _) ha
    | false => intro h; exact nomatch h
  · revert hc
    show (anyC (V x) (cube (2 ^ w)) && !easyB V x w Mh d Fb B) = true → _
    cases easyB V x w Mh d Fb B with
    | true => cases anyC (V x) (cube (2 ^ w)) <;> intro h <;> exact nomatch h
    | false => intro _; rfl

/-- **Not found: every witness at length l has an easy witness formula.** -/
theorem findH_none (V : List Bool → List Bool → Bool) (l w Mh d Fb B : Nat) (h : findH V l w Mh d Fb B = none)
    (x : List Bool) (hx : x.length = l) (y0 : List Bool) (hy : y0.length = 2 ^ w) (hV : V x y0 = true) :
    ∃ f : AF, ModLe Mh f ∧ dpA f ≤ d + 2 ∧ mzP f < Fb ∧ (encAP f []).length < B ∧ V x (tabA w f) = true := by
  have ha : anyC (V x) (cube (2 ^ w)) = true := by
    have h1 := anyC_cube y0 (V x) hV
    rw [hy] at h1
    exact h1
  cases he : easyB V x w Mh d Fb B with
  | true => exact easyB_true V x w Mh d Fb B he
  | false =>
    have hc : hardC V w Mh d Fb B x = true := by
      show (anyC (V x) (cube (2 ^ w)) && !easyB V x w Mh d Fb B) = true
      rw [ha, he]; rfl
    have h2 := anyC_cube x (hardC V w Mh d Fb B) hc
    rw [hx, firstC_none _ _ h] at h2
    exact nomatch h2

end LibAccFindHard

#print axioms LibAccFindHard.firstC_sound
#print axioms LibAccFindHard.firstC_none
#print axioms LibAccFindHard.anyC_len
#print axioms LibAccFindHard.findH_some
#print axioms LibAccFindHard.findH_none
