/-
  lib/acc/AccLBit.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the bit language of the advice
  checker. anyL p ws is the Boolean existential search over ws. bitLG F t q G K A y0 n i searches cube n for z with
  chkL F t q G K A y0 z = true and bit i of z set. Under the advice condition of AdvDetG and K ≤ agreement for y0,
  bitLG … i = bitAt y0 i for every i (bitLG_eq): the NP language "some accepted z has bit i" computes the bits of y0.
    anyL, anyL_true, anyL_false, andB_true, bitLG, bitLG_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpWit

namespace LibAccLBit
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccAdvice LibAccAmpLink LibAccAmpG LibAccLChk LibAccLDecode LibAccFieldTable LibKumTower

def anyL (p : List Bool → Bool) : List (List Bool) → Bool
  | [] => false
  | w :: ws => match p w with
    | true => true
    | false => anyL p ws

theorem anyL_true (p : List Bool → Bool) (y : List Bool) (hy : p y = true) :
    ∀ ws : List (List Bool), y ∈ ws → anyL p ws = true
  | [], h => nomatch h
  | w :: ws, h => by
    show (match p w with | true => true | false => anyL p ws) = true
    cases hp : p w with
    | true => rfl
    | false =>
      show anyL p ws = true
      cases h with
      | head => rw [hy] at hp; exact Bool.noConfusion hp
      | tail _ h' => exact anyL_true p y hy ws h'

theorem anyL_false (p : List Bool → Bool) : ∀ ws : List (List Bool), (∀ z, z ∈ ws → p z = false) → anyL p ws = false
  | [], _ => rfl
  | w :: ws, h => by
    show (match p w with | true => true | false => anyL p ws) = false
    rw [h w (List.Mem.head ws)]
    exact anyL_false p ws (fun z hz => h z (List.Mem.tail w hz))

theorem andB_true : ∀ (a b : Bool), (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

section
variable {R : Type} (F : FFData R)

/-- Bit i of the decoded witness as a Boolean existential search (the NP language of the checker). -/
def bitLG (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (y0 : List Bool) (n i : Nat) : Bool :=
  anyL (fun z => chkL F t q G K A y0 z && bitAt z i) (cube n)

/-- **The bit language computes the bits of the witness.** -/
theorem bitLG_eq (t q n : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (K : Nat) (A : List Nat)
    (y0 : List Bool) (hy : y0.length = n)
    (hK : K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t y0) w)) (cube q))
    (hu : ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) →
      agreeOn A y0 z = true → z = y0) (i : Nat) :
    bitLG F t q G K A y0 n i = bitAt y0 i := by
  have hc0 : chkL F t q G K A y0 y0 = true := chkL_complete F t q hq G K A y0 y0 hK (agreeOn_self y0 A)
  have hz : ∀ z, z ∈ cube n → chkL F t q G K A y0 z = true → z = y0 := fun z hz hc =>
    match chkL_sound F t q hq G K A y0 z hc with
    | ⟨h1, h2⟩ => hu z (mem_cube_len n z hz) h1 h2
  unfold bitLG
  cases hb : bitAt y0 i with
  | true =>
    exact anyL_true _ y0 (by rw [hc0, hb]; rfl) (cube n) (mem_cube_of_len n y0 hy)
  | false =>
    refine anyL_false _ (cube n) (fun z hzm => ?_)
    cases hcz : chkL F t q G K A y0 z with
    | false => rfl
    | true =>
      have e := hz z hzm hcz
      rw [e, hb]; rfl

end

end LibAccLBit

#print axioms LibAccLBit.anyL_true
#print axioms LibAccLBit.anyL_false
#print axioms LibAccLBit.andB_true
#print axioms LibAccLBit.bitLG_eq
