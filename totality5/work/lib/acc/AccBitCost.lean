/-
  lib/acc/AccBitCost.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: operation count of the bit
  function (requested by window 5, 2026-12-19 22:18 PST, item (a)). Instrumented versions return the value and a step
  count: evC (Horner evaluation, 2 field operations per coefficient: evC_fst, evC_snd), posC (element code by linear
  search, at most |F| comparisons: posC_fst, posC_snd), goC (block walk, 1 step per skipped block, plus at the target
  block the evaluation, the search and blockCost t = 2(t+1) + 2^(t+1) for the binary code, mask lookup and inner
  product). bitGC F t z i has first component bitG F t z i (bitGC_fst) and step count at most
  |F| + 2|z| + |F| + blockCost t (bitGC_snd).
    evC, posC, blockCost, goC, bitGC, evC_fst, evC_snd, posC_fst, posC_snd, goC_fst, goC_snd, len_cfL', bitGC_fst, bitGC_snd
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBitG

namespace LibAccBitCost
open DetChain LibRing LibPoly LibAccEwSplit LibAccEwParity LibAccHadAgree LibAccNWGen LibAccAdvice LibAccEncW
open LibAccFieldTable LibKumTower LibAccEncG LibAccAmpG LibAccEncGBit LibAccBitG

section
variable {R : Type} (F : FFData R)

def evC (x : R) : List R → R × Nat
  | [] => (F.K.zero, 0)
  | c :: p => (F.K.add c (F.K.mul x (evC x p).1), (evC x p).2 + 2)

def posC (x : R) : List R → Nat × Nat
  | [] => (0, 0)
  | a :: l => match F.dec x a with
    | isTrue _ => (0, 1)
    | isFalse _ => ((posC x l).1 + 1, (posC x l).2 + 1)

def blockCost (t : Nat) : Nat := 2 * (t + 1) + 2 ^ (t + 1)

def goC (t : Nat) (p : List R) : List R → Nat → Bool × Nat
  | [], _ => (false, 0)
  | x :: xs, i => match Nat.decLt i (2 ^ (t + 1)) with
    | isTrue _ => (dotB (getW (cube (t + 1)) i) (binT (t + 1) (posC F (evC F x p).1 F.els).1),
        (evC F x p).2 + (posC F (evC F x p).1 F.els).2 + blockCost t)
    | isFalse _ => ((goC t p xs (i - 2 ^ (t + 1))).1, (goC t p xs (i - 2 ^ (t + 1))).2 + 1)

def bitGC (t : Nat) (z : List Bool) (i : Nat) : Bool × Nat := goC F t (cfL F z) F.els i

theorem evC_fst (x : R) : ∀ p : List R, (evC F x p).1 = ev F.K p x
  | [] => rfl
  | c :: p => by
    show F.K.add c (F.K.mul x (evC F x p).1) = F.K.add c (F.K.mul x (ev F.K p x))
    rw [evC_fst x p]

theorem evC_snd (x : R) : ∀ p : List R, (evC F x p).2 = 2 * p.length
  | [] => rfl
  | _ :: p => by
    show (evC F x p).2 + 2 = 2 * (p.length + 1)
    rw [evC_snd x p]; generalize p.length = l; lib_nat

theorem posC_fst (x : R) : ∀ l : List R, (posC F x l).1 = posL F.dec x l
  | [] => rfl
  | a :: l => by
    show (match F.dec x a with | isTrue _ => ((0 : Nat), (1 : Nat)) | isFalse _ => ((posC F x l).1 + 1, (posC F x l).2 + 1)).1 =
      (match F.dec x a with | isTrue _ => 0 | isFalse _ => posL F.dec x l + 1)
    cases F.dec x a with
    | isTrue _ => rfl
    | isFalse _ => exact congrArg (· + 1) (posC_fst x l)

theorem posC_snd (x : R) : ∀ l : List R, (posC F x l).2 ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
    show (match F.dec x a with | isTrue _ => ((0 : Nat), (1 : Nat)) | isFalse _ => ((posC F x l).1 + 1, (posC F x l).2 + 1)).2 ≤ l.length + 1
    cases F.dec x a with
    | isTrue _ => exact Nat.succ_le_succ (Nat.zero_le _)
    | isFalse _ => exact Nat.succ_le_succ (posC_snd x l)

theorem goC_fst (t : Nat) (p : List R) : ∀ (xs : List R) (i : Nat), (goC F t p xs i).1 = goG F t p xs i
  | [], _ => rfl
  | x :: xs, i => by
    show (match Nat.decLt i (2 ^ (t + 1)) with
      | isTrue _ => (dotB (getW (cube (t + 1)) i) (binT (t + 1) (posC F (evC F x p).1 F.els).1),
          (evC F x p).2 + (posC F (evC F x p).1 F.els).2 + blockCost t)
      | isFalse _ => ((goC F t p xs (i - 2 ^ (t + 1))).1, (goC F t p xs (i - 2 ^ (t + 1))).2 + 1)).1 =
      (match Nat.decLt i (2 ^ (t + 1)) with
      | isTrue _ => dotB (getW (cube (t + 1)) i) (symb F (t + 1) p x)
      | isFalse _ => goG F t p xs (i - 2 ^ (t + 1)))
    cases Nat.decLt i (2 ^ (t + 1)) with
    | isTrue _ =>
      show dotB (getW (cube (t + 1)) i) (binT (t + 1) (posC F (evC F x p).1 F.els).1) =
        dotB (getW (cube (t + 1)) i) (binT (t + 1) (posL F.dec (ev F.K p x) F.els))
      rw [posC_fst, evC_fst]
    | isFalse _ => exact goC_fst t p xs (i - 2 ^ (t + 1))

theorem goC_snd (t : Nat) (p : List R) : ∀ (xs : List R) (i : Nat),
    (goC F t p xs i).2 ≤ xs.length + 2 * p.length + F.els.length + blockCost t
  | [], _ => Nat.zero_le _
  | x :: xs, i => by
    show (match Nat.decLt i (2 ^ (t + 1)) with
      | isTrue _ => (dotB (getW (cube (t + 1)) i) (binT (t + 1) (posC F (evC F x p).1 F.els).1),
          (evC F x p).2 + (posC F (evC F x p).1 F.els).2 + blockCost t)
      | isFalse _ => ((goC F t p xs (i - 2 ^ (t + 1))).1, (goC F t p xs (i - 2 ^ (t + 1))).2 + 1)).2 ≤
      (xs.length + 1) + 2 * p.length + F.els.length + blockCost t
    cases Nat.decLt i (2 ^ (t + 1)) with
    | isTrue _ =>
      show (evC F x p).2 + (posC F (evC F x p).1 F.els).2 + blockCost t ≤ _
      rw [evC_snd]
      have h := posC_snd F (evC F x p).1 F.els
      generalize (posC F (evC F x p).1 F.els).2 = s at h ⊢
      generalize F.els.length = N at h ⊢
      generalize blockCost t = b
      have e : (xs.length + 1) + 2 * p.length + N + b = (2 * p.length + N + b) + (xs.length + 1) := by
        generalize xs.length = l; generalize p.length = q; lib_nat
      rw [e]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h _) b) (Nat.le_add_right _ _)
    | isFalse _ =>
      show (goC F t p xs (i - 2 ^ (t + 1))).2 + 1 ≤ _
      have ih := goC_snd t p xs (i - 2 ^ (t + 1))
      have e : (xs.length + 1) + 2 * p.length + F.els.length + blockCost t =
          (xs.length + 2 * p.length + F.els.length + blockCost t) + 1 := by
        generalize xs.length = l; generalize p.length = q; generalize F.els.length = N; generalize blockCost t = b; lib_nat
      rw [e]
      exact Nat.succ_le_succ ih

theorem len_cfL' : ∀ z : List Bool, (cfL F z).length = z.length
  | [] => rfl
  | _ :: z => congrArg Nat.succ (len_cfL' z)

/-- **bitGC computes bitG.** -/
theorem bitGC_fst (t : Nat) (z : List Bool) (i : Nat) : (bitGC F t z i).1 = bitG F t z i :=
  goC_fst F t (cfL F z) F.els i

/-- **Step count of the bit function.** -/
theorem bitGC_snd (t : Nat) (z : List Bool) (i : Nat) :
    (bitGC F t z i).2 ≤ F.els.length + 2 * z.length + F.els.length + blockCost t := by
  have h := goC_snd F t (cfL F z) F.els i
  rw [len_cfL'] at h
  exact h

end

end LibAccBitCost

#print axioms LibAccBitCost.evC_fst
#print axioms LibAccBitCost.evC_snd
#print axioms LibAccBitCost.posC_fst
#print axioms LibAccBitCost.posC_snd
#print axioms LibAccBitCost.goC_fst
#print axioms LibAccBitCost.goC_snd
#print axioms LibAccBitCost.len_cfL'
#print axioms LibAccBitCost.bitGC_fst
#print axioms LibAccBitCost.bitGC_snd
