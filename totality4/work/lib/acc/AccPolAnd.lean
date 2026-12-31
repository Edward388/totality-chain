/-
  lib/acc/AccPolAnd.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, from the folded polynomial to SYM∘AND):
  an integer polynomial (list of (coefficient, mask)) at a 0/1 point is a difference of two counts of true AND gates.
  Each term (c, ms) gives c⁺ copies of the AND gate on ms to the positive list and c⁻ copies to the negative list;
  the two lists together have norm P gates.
    allT, bI, monI_bool        a monomial at a 0/1 point is the AND of its variables
    repL, posL, negL, cntA     the two lists of AND gates and their count of true gates
    split_int, abs_split       c = c⁺ − c⁻, |c| = c⁺ + c⁻
    evalI_and                  evalI P (0/1 point of b) = cntA b (posL P) − cntA b (negL P)
    len_and                    lenL (posL P) + lenL (negL P) = norm P
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepthLog

namespace LibAccPolAnd
open LibInt LibAccEvalI

/-- 0/1 integer of a Boolean. -/
def bI : Bool → Int
  | true => 1
  | false => 0

/-- the AND of the variables in a mask. -/
def allT (b : Nat → Bool) : List Nat → Bool
  | [] => true
  | i :: is => b i && allT b is

theorem monI_bool (b : Nat → Bool) : ∀ ms, monI (fun i => bI (b i)) ms = bI (allT b ms)
  | [] => rfl
  | i :: is => by
    show bI (b i) * monI (fun i => bI (b i)) is = bI (b i && allT b is)
    rw [monI_bool b is]
    cases b i with
    | true => show 1 * bI (allT b is) = bI (allT b is); lib_int
    | false => show 0 * bI (allT b is) = 0; lib_int

theorem ofNat_add' (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

/-- k copies of the mask ms. -/
def repL (ms : List Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 => ms :: repL ms k

def appL : List (List Nat) → List (List Nat) → List (List Nat)
  | [], r => r
  | a :: l, r => a :: appL l r

def posL : List (Int × List Nat) → List (List Nat)
  | [] => []
  | (c, ms) :: r => appL (repL ms c.toNat) (posL r)

def negL : List (Int × List Nat) → List (List Nat)
  | [] => []
  | (c, ms) :: r => appL (repL ms (-c).toNat) (negL r)

/-- the number of true AND gates. -/
def cntA (b : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | ms :: l => (match allT b ms with | true => 1 | false => 0) + cntA b l

def lenL : List (List Nat) → Nat
  | [] => 0
  | _ :: l => lenL l + 1

theorem cntA_app (b : Nat → Bool) (r : List (List Nat)) : ∀ l, cntA b (appL l r) = cntA b l + cntA b r
  | [] => (Nat.zero_add _).symm
  | ms :: l => by
    show (match allT b ms with | true => 1 | false => 0) + cntA b (appL l r) =
      (match allT b ms with | true => 1 | false => 0) + cntA b l + cntA b r
    rw [cntA_app b r l, Nat.add_assoc]

theorem lenL_app (r : List (List Nat)) : ∀ l, lenL (appL l r) = lenL l + lenL r
  | [] => (Nat.zero_add _).symm
  | _ :: l => by
    show lenL (appL l r) + 1 = lenL l + 1 + lenL r
    rw [lenL_app r l]; generalize lenL l = a; generalize lenL r = c; lib_nat

theorem cntA_rep (b : Nat → Bool) (ms : List Nat) : ∀ k, Int.ofNat (cntA b (repL ms k)) = Int.ofNat k * bI (allT b ms)
  | 0 => by show (0 : Int) = 0 * bI (allT b ms); lib_int
  | k + 1 => by
    show Int.ofNat ((match allT b ms with | true => 1 | false => 0) + cntA b (repL ms k)) =
      Int.ofNat (k + 1) * bI (allT b ms)
    have ih := cntA_rep b ms k
    cases h : allT b ms with
    | true =>
      rw [h] at ih
      show Int.ofNat (1 + cntA b (repL ms k)) = Int.ofNat (k + 1) * 1
      rw [ofNat_add', ih]; show (1 : Int) + Int.ofNat k * 1 = (Int.ofNat k + 1) * 1; lib_int
    | false =>
      rw [h] at ih
      show Int.ofNat (0 + cntA b (repL ms k)) = Int.ofNat (k + 1) * 0
      rw [ofNat_add', ih]; show (0 : Int) + Int.ofNat k * 0 = Int.ofNat (k + 1) * 0; lib_int

theorem lenL_rep (ms : List Nat) : ∀ k, lenL (repL ms k) = k
  | 0 => rfl
  | k + 1 => by show lenL (repL ms k) + 1 = k + 1; rw [lenL_rep ms k]

/-- c = c⁺ − c⁻. -/
theorem split_int : ∀ c : Int, c = Int.ofNat c.toNat - Int.ofNat (-c).toNat
  | Int.ofNat 0 => rfl
  | Int.ofNat (m + 1) => by show Int.ofNat (m + 1) = Int.ofNat (m + 1) - Int.ofNat 0; lib_int
  | Int.negSucc m => by show Int.negSucc m = Int.ofNat 0 - Int.ofNat (m + 1); rfl

/-- |c| = c⁺ + c⁻. -/
theorem abs_split : ∀ c : Int, c.natAbs = c.toNat + (-c).toNat
  | Int.ofNat 0 => rfl
  | Int.ofNat (m + 1) => rfl
  | Int.negSucc m => by show m + 1 = 0 + (m + 1); rw [Nat.zero_add]

/-- **An integer polynomial at a 0/1 point is (true positive ANDs) − (true negative ANDs).** -/
theorem evalI_and (b : Nat → Bool) : ∀ P : List (Int × List Nat),
    evalI P (fun i => bI (b i)) = Int.ofNat (cntA b (posL P)) - Int.ofNat (cntA b (negL P))
  | [] => rfl
  | (c, ms) :: r => by
    show c * monI (fun i => bI (b i)) ms + evalI r (fun i => bI (b i)) =
      Int.ofNat (cntA b (appL (repL ms c.toNat) (posL r))) - Int.ofNat (cntA b (appL (repL ms (-c).toNat) (negL r)))
    rw [monI_bool, evalI_and b r, cntA_app, cntA_app, ofNat_add', ofNat_add', cntA_rep, cntA_rep]
    have hc := split_int c
    generalize Int.ofNat c.toNat = A at hc ⊢
    generalize Int.ofNat (-c).toNat = B at hc ⊢
    generalize bI (allT b ms) = t
    generalize Int.ofNat (cntA b (posL r)) = X
    generalize Int.ofNat (cntA b (negL r)) = Y
    rw [hc]; lib_int

/-- **The two lists have norm P gates in total.** -/
theorem len_and : ∀ P : List (Int × List Nat), lenL (posL P) + lenL (negL P) = norm P
  | [] => rfl
  | (c, ms) :: r => by
    show lenL (appL (repL ms c.toNat) (posL r)) + lenL (appL (repL ms (-c).toNat) (negL r)) = c.natAbs + norm r
    rw [lenL_app, lenL_app, lenL_rep, lenL_rep, abs_split, ← len_and r]
    generalize c.toNat = a; generalize (-c).toNat = d; generalize lenL (posL r) = u; generalize lenL (negL r) = w
    lib_nat

end LibAccPolAnd

#print axioms LibAccPolAnd.monI_bool
#print axioms LibAccPolAnd.cntA_app
#print axioms LibAccPolAnd.lenL_app
#print axioms LibAccPolAnd.cntA_rep
#print axioms LibAccPolAnd.lenL_rep
#print axioms LibAccPolAnd.split_int
#print axioms LibAccPolAnd.abs_split
#print axioms LibAccPolAnd.evalI_and
#print axioms LibAccPolAnd.len_and

#print axioms LibAccPolAnd.ofNat_add'
