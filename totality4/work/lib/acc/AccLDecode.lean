/-
  lib/acc/AccLDecode.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: decoding the witness from
  the advice by search. findL p ws returns the first member of ws accepted by p. If y0 ∈ ws is accepted and every
  accepted member equals y0, findL p ws = some y0 (findL_unique). decG F t q G K A y0 n searches cube n with the
  checker chkL; when G agrees with the code of y0 in at least K places and the advice condition of AdvDetG holds for
  A, decG returns some y0 (decG_eq).
    findL, findL_unique, eqbB_self, agreeOn_self, decG, decG_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLChkCost

namespace LibAccLDecode
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccAdvice LibAccAmpLink LibAccAmpG LibAccLChk LibAccFieldTable LibKumTower

def findL (p : List Bool → Bool) : List (List Bool) → Option (List Bool)
  | [] => none
  | w :: ws => match p w with
    | true => some w
    | false => findL p ws

theorem findL_unique (p : List Bool → Bool) (y0 : List Bool) (hy : p y0 = true) :
    ∀ ws : List (List Bool), y0 ∈ ws → (∀ z, z ∈ ws → p z = true → z = y0) → findL p ws = some y0
  | [], h, _ => nomatch h
  | w :: ws, h, hu => by
    show (match p w with | true => some w | false => findL p ws) = some y0
    cases hp : p w with
    | true => exact congrArg some (hu w (List.Mem.head ws) hp)
    | false =>
      show findL p ws = some y0
      cases h with
      | head => rw [hy] at hp; exact Bool.noConfusion hp
      | tail _ h' => exact findL_unique p y0 hy ws h' (fun z hz => hu z (List.Mem.tail w hz))

theorem eqbB_self : ∀ b : Bool, eqbB b b = true
  | false => rfl
  | true => rfl

theorem agreeOn_self (y : List Bool) : ∀ A : List Nat, agreeOn A y y = true
  | [] => rfl
  | i :: A => by
    show (eqbB (bitAt y i) (bitAt y i) && allN (fun i => eqbB (bitAt y i) (bitAt y i)) A) = true
    rw [eqbB_self]
    exact agreeOn_self y A

section
variable {R : Type} (F : FFData R)

/-- Decode the witness from G and the advice (A with the bits of y0 on A) by searching cube n. -/
def decG (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (y0 : List Bool) (n : Nat) : Option (List Bool) :=
  findL (fun z => chkL F t q G K A y0 z) (cube n)

/-- **The search returns the witness.** -/
theorem decG_eq (t q n : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (K : Nat) (A : List Nat)
    (y0 : List Bool) (hy : y0.length = n)
    (hK : K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t y0) w)) (cube q))
    (hu : ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) →
      agreeOn A y0 z = true → z = y0) :
    decG F t q G K A y0 n = some y0 :=
  findL_unique _ y0 (chkL_complete F t q hq G K A y0 y0 hK (agreeOn_self y0 A)) (cube n)
    (mem_cube_of_len n y0 hy)
    (fun z hz hc => match chkL_sound F t q hq G K A y0 z hc with
      | ⟨h1, h2⟩ => hu z (mem_cube_len n z hz) h1 h2)

end

end LibAccLDecode

#print axioms LibAccLDecode.findL_unique
#print axioms LibAccLDecode.eqbB_self
#print axioms LibAccLDecode.agreeOn_self
#print axioms LibAccLDecode.decG_eq
