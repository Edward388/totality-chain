/-
  lib/acc/AccLChkBCost.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: step count of one run of
  the advice-bit checker chkLB (the verifier of the bit language). bitAtC reads a bit with at most |z| + 1 steps
  (bitAtC_fst, bitAtC_snd); agreeBC compares the advice bits with at most |A|·(|z| + 2) + 1 steps (agreeBC_fst,
  agreeBC_snd); chkLBC runs the agreement loop with any instrumented point evaluation gC of G (values equal to
  evA (asgB (getW (cube q) i)) G, steps ≤ C) and then the advice comparison: its value is chkLB (chkLBC_fst) and its
  steps are at most 2^q·(2|F| + 2|z| + blockCost t + C + 1) + |A|·(|z| + 2) + 1 (chkLBC_snd).
    bitAtC, bitAtC_fst, bitAtC_snd, agreeBC, agreeBC_fst, agreeBC_snd, chkLBC, chkLBC_fst, chkLBC_snd
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLBitAdv

namespace LibAccLChkBCost
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists
open LibAccJohnson1 LibAccAdvice LibAccLChk LibAccLChkCost LibAccLBitAdv LibAccBitCost LibAccBitG LibAccEncGBit
open LibAccFieldTable LibKumTower

def bitAtC : List Bool → Nat → Bool × Nat
  | [], _ => (false, 1)
  | x :: _, 0 => (x, 1)
  | _ :: xs, k + 1 => ((bitAtC xs k).1, (bitAtC xs k).2 + 1)

theorem bitAtC_fst : ∀ (z : List Bool) (i : Nat), (bitAtC z i).1 = bitAt z i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => bitAtC_fst xs k

theorem bitAtC_snd : ∀ (z : List Bool) (i : Nat), (bitAtC z i).2 ≤ z.length + 1
  | [], _ => Nat.le_refl 1
  | _ :: _, 0 => Nat.succ_le_succ (Nat.zero_le _)
  | _ :: xs, k + 1 => Nat.succ_le_succ (bitAtC_snd xs k)

def agreeBC : List Nat → List Bool → List Bool → Bool × Nat
  | [], _, _ => (true, 1)
  | _ :: _, [], _ => (false, 1)
  | i :: A, b :: bs, z => (eqbB b (bitAtC z i).1 && (agreeBC A bs z).1, (bitAtC z i).2 + 1 + (agreeBC A bs z).2)

theorem agreeBC_fst (z : List Bool) : ∀ (A : List Nat) (bs : List Bool), (agreeBC A bs z).1 = agreeB A bs z
  | [], _ => rfl
  | _ :: _, [] => rfl
  | i :: A, b :: bs => by
    show (eqbB b (bitAtC z i).1 && (agreeBC A bs z).1) = (eqbB b (bitAt z i) && agreeB A bs z)
    rw [bitAtC_fst, agreeBC_fst z A bs]

theorem agreeBC_snd (z : List Bool) : ∀ (A : List Nat) (bs : List Bool), (agreeBC A bs z).2 ≤ A.length * (z.length + 2) + 1
  | [], _ => Nat.le_of_eq (by show 1 = 0 * (z.length + 2) + 1; rw [Nat.zero_mul])
  | _ :: A, [] => Nat.le_add_left 1 _
  | i :: A, _ :: bs => by
    show (bitAtC z i).2 + 1 + (agreeBC A bs z).2 ≤ (A.length + 1) * (z.length + 2) + 1
    have e : (A.length + 1) * (z.length + 2) + 1 = (z.length + 1 + 1) + (A.length * (z.length + 2) + 1) := by
      generalize A.length = a; generalize z.length = l; lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add_right (bitAtC_snd z i) 1) (agreeBC_snd z A bs)

section
variable {R : Type} (F : FFData R)

def chkLBC (t q : Nat) (gC : Nat → Bool × Nat) (K : Nat) (A : List Nat) (bs z : List Bool) : Bool × Nat :=
  match Nat.ble K (agrHC (bitGC F t z) gC 0 (2 ^ q)).1 with
  | true => ((agreeBC A bs z).1, (agrHC (bitGC F t z) gC 0 (2 ^ q)).2 + (agreeBC A bs z).2)
  | false => (false, (agrHC (bitGC F t z) gC 0 (2 ^ q)).2)

theorem chkLBC_fst (t q : Nat) (G : AF) (gC : Nat → Bool × Nat) (hgv : ∀ i, (gC i).1 = evA (asgB (getW (cube q) i)) G)
    (K : Nat) (A : List Nat) (bs z : List Bool) : (chkLBC F t q gC K A bs z).1 = chkLB F t q G K A bs z := by
  have ha : (agrHC (bitGC F t z) gC 0 (2 ^ q)).1 = agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q) := by
    rw [agrHC_fst]
    exact agrH_congr _ _ _ _ (2 ^ q) 0 (fun i _ => bitGC_fst F t z i) (fun i _ => hgv i)
  unfold chkLBC chkLB
  rw [ha]
  cases Nat.ble K (agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => exact agreeBC_fst z A bs
  | false => rfl

/-- **Steps of one run of the advice-bit checker.** -/
theorem chkLBC_snd (t q : Nat) (gC : Nat → Bool × Nat) (C : Nat) (hg : ∀ i, (gC i).2 ≤ C)
    (K : Nat) (A : List Nat) (bs z : List Bool) :
    (chkLBC F t q gC K A bs z).2 ≤
      2 ^ q * ((F.els.length + 2 * z.length + F.els.length + blockCost t) + C + 1) + (A.length * (z.length + 2) + 1) := by
  have h1 := (agr_cost F t q z gC C hg).2
  unfold chkLBC
  cases Nat.ble K (agrHC (bitGC F t z) gC 0 (2 ^ q)).1 with
  | true => exact Nat.add_le_add h1 (agreeBC_snd z A bs)
  | false => exact Nat.le_trans h1 (Nat.le_add_right _ _)

end

end LibAccLChkBCost

#print axioms LibAccLChkBCost.bitAtC_fst
#print axioms LibAccLChkBCost.bitAtC_snd
#print axioms LibAccLChkBCost.agreeBC_fst
#print axioms LibAccLChkBCost.agreeBC_snd
#print axioms LibAccLChkBCost.chkLBC_fst
#print axioms LibAccLChkBCost.chkLBC_snd
