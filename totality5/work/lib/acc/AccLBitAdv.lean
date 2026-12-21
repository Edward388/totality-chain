/-
  lib/acc/AccLBitAdv.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the bit language with only
  the advice bits as input. advB A y0 lists the bits of y0 at the positions A; agreeB A bs z compares z with bs at A;
  agreeB A (advB A y0) z = agreeOn A y0 z (agreeB_adv). chkLB and bitLB are chkL and bitLG with the advice bits bs in
  place of y0, equal to them at bs = advB A y0 (chkLB_adv, bitLB_adv), so bitLB F t q G K A (advB A y0) n i =
  bitAt y0 i under the advice condition (bitLB_eq): the language input is (G, K, A, bs, i), of size
  |G| + |A|·(1 + log) + |A|.
    advB, agreeB, agreeB_adv, chkLB, chkLB_adv, anyL_congr, bitLB, bitLB_adv, bitLB_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLBit

namespace LibAccLBitAdv
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccAdvice LibAccAmpLink LibAccAmpG LibAccLChk LibAccLDecode LibAccLBit LibAccFieldTable LibKumTower LibAccBitG LibAccEncGBit

def advB (A : List Nat) (y0 : List Bool) : List Bool := match A with
  | [] => []
  | i :: A => bitAt y0 i :: advB A y0

def agreeB : List Nat → List Bool → List Bool → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | i :: A, b :: bs, z => eqbB b (bitAt z i) && agreeB A bs z

theorem agreeB_adv (y0 z : List Bool) : ∀ A : List Nat, agreeB A (advB A y0) z = agreeOn A y0 z
  | [] => rfl
  | i :: A => by
    show (eqbB (bitAt y0 i) (bitAt z i) && agreeB A (advB A y0) z) =
      (eqbB (bitAt y0 i) (bitAt z i) && allN (fun i => eqbB (bitAt y0 i) (bitAt z i)) A)
    rw [agreeB_adv y0 z A]; rfl

theorem anyL_congr (p p' : List Bool → Bool) : ∀ ws : List (List Bool), (∀ z, p z = p' z) → anyL p ws = anyL p' ws
  | [], _ => rfl
  | w :: ws, h => by
    show (match p w with | true => true | false => anyL p ws) = (match p' w with | true => true | false => anyL p' ws)
    rw [h w, anyL_congr p p' ws h]

section
variable {R : Type} (F : FFData R)

def chkLB (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (bs z : List Bool) : Bool :=
  match Nat.ble K (agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => agreeB A bs z
  | false => false

theorem chkLB_adv (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (y0 z : List Bool) :
    chkLB F t q G K A (advB A y0) z = chkL F t q G K A y0 z := by
  unfold chkLB chkL
  cases Nat.ble K (agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => exact agreeB_adv y0 z A
  | false => rfl

/-- The bit language with the advice bits as input. -/
def bitLB (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (bs : List Bool) (n i : Nat) : Bool :=
  anyL (fun z => chkLB F t q G K A bs z && bitAt z i) (cube n)

theorem bitLB_adv (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (y0 : List Bool) (n i : Nat) :
    bitLB F t q G K A (advB A y0) n i = bitLG F t q G K A y0 n i :=
  anyL_congr _ _ (cube n) (fun z => by rw [chkLB_adv])

/-- **The bit language with advice bits computes the witness.** -/
theorem bitLB_eq (t q n : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (K : Nat) (A : List Nat)
    (y0 : List Bool) (hy : y0.length = n)
    (hK : K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t y0) w)) (cube q))
    (hu : ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) →
      agreeOn A y0 z = true → z = y0) (i : Nat) :
    bitLB F t q G K A (advB A y0) n i = bitAt y0 i := by
  rw [bitLB_adv]
  exact bitLG_eq F t q n hq G K A y0 hy hK hu i

end

end LibAccLBitAdv

#print axioms LibAccLBitAdv.agreeB_adv
#print axioms LibAccLBitAdv.anyL_congr
#print axioms LibAccLBitAdv.chkLB_adv
#print axioms LibAccLBitAdv.bitLB_adv
#print axioms LibAccLBitAdv.bitLB_eq
