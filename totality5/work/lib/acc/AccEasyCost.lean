/-
  lib/acc/AccEasyCost.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the work of the finite
  search easyB. easyB V x m Mh d Fb B = anyUpTo (chkE …) B tries every word of length below B, so it makes
  2^B − 1 calls of chkE (calls_upTo). With a cost κ w for the call on the word w, the total work costUpTo κ B
  (every call is counted, no early exit) is at most (2^B − 1)·K when every call costs at most K (cost_upTo).
    sumC, costUpTo, callsUpTo, sumC_app, sumC_consL, sumC_cube, cost_upTo, sumC_one, calls_lower, calls_upTo
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGapUnsat

namespace LibAccEasyCost
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split LibAccGapScan

def sumC (κ : List Bool → Nat) : List (List Bool) → Nat
  | [] => 0
  | w :: ws => κ w + sumC κ ws

/-- The work of anyUpTo c B with cost κ per call. -/
def costUpTo (κ : List Bool → Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => sumC κ (cube l) + costUpTo κ l

def callsUpTo (B : Nat) : Nat := costUpTo (fun _ => 1) B

theorem sumC_app (κ : List Bool → Nat) : ∀ a b : List (List Bool), sumC κ (a ++ b) = sumC κ a + sumC κ b
  | [], b => (Nat.zero_add _).symm
  | w :: a, b => by
    show κ w + sumC κ (a ++ b) = κ w + sumC κ a + sumC κ b
    rw [sumC_app κ a b, Nat.add_assoc]

theorem sumC_consL (κ : List Bool → Nat) (c : Bool) :
    ∀ ws : List (List Bool), sumC κ (consL c ws) = sumC (fun v => κ (c :: v)) ws
  | [] => rfl
  | w :: ws => by
    show κ (c :: w) + sumC κ (consL c ws) = κ (c :: w) + sumC (fun v => κ (c :: v)) ws
    rw [sumC_consL κ c ws]

theorem sumC_cube (K : Nat) : ∀ (l : Nat) (κ : List Bool → Nat), (∀ w : List Bool, w.length = l → κ w ≤ K) →
    sumC κ (cube l) ≤ 2 ^ l * K
  | 0, κ, h => by
    show κ [] + 0 ≤ 1 * K
    rw [Nat.add_zero, Nat.one_mul]
    exact h [] rfl
  | l + 1, κ, h => by
    show sumC κ (consL false (cube l) ++ consL true (cube l)) ≤ 2 ^ l * 2 * K
    rw [sumC_app, sumC_consL, sumC_consL]
    have h0 := sumC_cube K l (fun v => κ (false :: v)) (fun v hv => h (false :: v) (congrArg Nat.succ hv))
    have h1 := sumC_cube K l (fun v => κ (true :: v)) (fun v hv => h (true :: v) (congrArg Nat.succ hv))
    have e : 2 ^ l * 2 * K = 2 ^ l * K + 2 ^ l * K := by generalize 2 ^ l = a; lib_nat
    rw [e]
    exact Nat.add_le_add h0 h1

/-- **Total work bound.** -/
theorem cost_upTo (κ : List Bool → Nat) (K : Nat) :
    ∀ B : Nat, (∀ w : List Bool, w.length < B → κ w ≤ K) → costUpTo κ B + K ≤ 2 ^ B * K
  | 0, _ => by show 0 + K ≤ 1 * K; rw [Nat.zero_add, Nat.one_mul]; exact Nat.le_refl K
  | B + 1, h => by
    show sumC κ (cube B) + costUpTo κ B + K ≤ 2 ^ B * 2 * K
    have h0 := sumC_cube K B κ (fun w hw => h w (by rw [hw]; exact Nat.lt_succ_self B))
    have h1 := cost_upTo κ K B (fun w hw => h w (Nat.lt_succ_of_lt hw))
    have e : 2 ^ B * 2 * K = 2 ^ B * K + 2 ^ B * K := by generalize 2 ^ B = a; lib_nat
    rw [e, Nat.add_assoc]
    exact Nat.add_le_add h0 h1

theorem sumC_one : ∀ ws : List (List Bool), sumC (fun _ => 1) ws = ws.length
  | [] => rfl
  | _ :: ws => by
    show 1 + sumC (fun _ => 1) ws = ws.length + 1
    rw [sumC_one ws, Nat.add_comm]

theorem calls_lower : ∀ B : Nat, 2 ^ B ≤ costUpTo (fun _ => 1) B + 1
  | 0 => Nat.le_refl 1
  | B + 1 => by
    show 2 ^ B * 2 ≤ sumC (fun _ => 1) (cube B) + costUpTo (fun _ => 1) B + 1
    rw [sumC_one, LibAccEwAvg.len_cube, Nat.add_assoc]
    have e : 2 ^ B * 2 = 2 ^ B + 2 ^ B := by generalize 2 ^ B = a; lib_nat
    rw [e]
    exact Nat.add_le_add_left (calls_lower B) _

/-- **Number of chkE calls: 2^B − 1.** -/
theorem calls_upTo (B : Nat) : callsUpTo B + 1 = 2 ^ B := by
  have h := cost_upTo (fun _ => 1) 1 B (fun _ _ => Nat.le_refl 1)
  rw [Nat.mul_one] at h
  exact Nat.le_antisymm h (calls_lower B)

end LibAccEasyCost

#print axioms LibAccEasyCost.sumC_app
#print axioms LibAccEasyCost.sumC_consL
#print axioms LibAccEasyCost.sumC_cube
#print axioms LibAccEasyCost.cost_upTo
#print axioms LibAccEasyCost.sumC_one
#print axioms LibAccEasyCost.calls_lower
#print axioms LibAccEasyCost.calls_upTo
