/-
  T330 piece 2405. found/Pnp2405 -- the universal verifier is an InNPs decider of degree k + 3 (cell 3, step (S0')).

  anyL g l: some member of l passes g. exLen B g: some word of length at most B passes g (all words of each length
  i <= B, Pnp8.allBits). exLen_iff: exLen B g = true <-> some w with |w| <= B has g w = true. uV k e: the verifier
  value uR k on the two parts of e (Pnp2376.splitE). uL k a c z: some certificate of length at most pw a c (k + 3) |z|
  is accepted. u_npS: InNPs (pw a c (k + 3)) (pw a c (k + 3)) (uL k a c) with a = (16k + 3790) 2^(k+3) and
  c = 16k + 3790: the program uP k (Pnp2400) is the decider, within the step bound of Pnp2403, inside its program
  (Pnp2404), and it outputs uV k (enc z w'). u_nts: NTs (k + 3) (uL k a c).
    * anyL, anyL_iff, exLen, exLen_iff, uV, uL, u_npS, u_nts.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2404
import lib.Semi

namespace Found.Pnp2405

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_complete allBits_len)
open Found.Pnp2337 (pw)
open Found.Pnp2372 (InNPs NTs)
open Found.Pnp2376 (splitE splitE_enc)
open Found.Pnp2400 (uP uR)

def anyL (g : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => false
  | w :: l => g w || anyL g l

theorem anyL_iff (g : List Bool -> Bool) : forall l : List (List Bool),
    anyL g l = true <-> Exists fun w => InL w l /\ g w = true
  | [] => Iff.intro (fun h => Bool.noConfusion h) (fun h => match h with | ⟨_, hf, _⟩ => False.elim hf)
  | w :: l => by
    constructor
    · intro h
      cases hg : g w with
      | true => exact ⟨w, Or.inl rfl, hg⟩
      | false =>
        have h' : anyL g l = true := by
          have e : anyL g (w :: l) = (g w || anyL g l) := rfl
          rw [e, hg] at h
          exact h
        obtain ⟨v, hv, gv⟩ := (anyL_iff g l).1 h'
        exact ⟨v, Or.inr hv, gv⟩
    · intro ⟨v, hv, gv⟩
      show (g w || anyL g l) = true
      cases hv with
      | inl he =>
        rw [← he, gv]
        rfl
      | inr hv' =>
        rw [(anyL_iff g l).2 ⟨v, hv', gv⟩]
        cases g w <;> rfl

def exLen (g : List Bool -> Bool) : Nat -> Bool
  | 0 => anyL g (allBits 0)
  | B + 1 => anyL g (allBits (B + 1)) || exLen g B

theorem exLen_iff (g : List Bool -> Bool) : forall B : Nat,
    exLen g B = true <-> Exists fun w : List Bool => w.length <= B /\ g w = true
  | 0 => by
    constructor
    · intro h
      obtain ⟨w, hw, gw⟩ := (anyL_iff g _).1 h
      exact ⟨w, Nat.le_of_eq (allBits_len 0 w hw), gw⟩
    · intro ⟨w, hw, gw⟩
      have e : w.length = 0 := Nat.le_antisymm hw (Nat.zero_le _)
      have hin := allBits_complete w
      rw [e] at hin
      exact (anyL_iff g _).2 ⟨w, hin, gw⟩
  | B + 1 => by
    constructor
    · intro h
      cases ha : anyL g (allBits (B + 1)) with
      | true =>
        obtain ⟨w, hw, gw⟩ := (anyL_iff g _).1 ha
        exact ⟨w, Nat.le_of_eq (allBits_len _ w hw), gw⟩
      | false =>
        have h' : exLen g B = true := by
          have e : exLen g (B + 1) = (anyL g (allBits (B + 1)) || exLen g B) := rfl
          rw [e, ha] at h
          exact h
        obtain ⟨w, hw, gw⟩ := (exLen_iff g B).1 h'
        exact ⟨w, Nat.le_succ_of_le hw, gw⟩
    · intro ⟨w, hw, gw⟩
      show (anyL g (allBits (B + 1)) || exLen g B) = true
      cases Nat.lt_or_ge w.length (B + 1) with
      | inl hl =>
        rw [(exLen_iff g B).2 ⟨w, Nat.le_of_lt_succ hl, gw⟩]
        cases anyL g (allBits (B + 1)) <;> rfl
      | inr hg =>
        have e : w.length = B + 1 := Nat.le_antisymm hw hg
        have hin := allBits_complete w
        rw [e] at hin
        rw [(anyL_iff g _).2 ⟨w, hin, gw⟩]
        rfl

def uV (k : Nat) (e : List Bool) : Bool := uR k (splitE e).1 (splitE e).2

def uL (k a c : Nat) (z : List Bool) : Bool := exLen (fun w => uV k (enc z w)) (pw a c (k + 3) z.length)

theorem u_npS (k : Nat) :
    InNPs (pw ((16 * k + 3790) * 2 ^ (k + 3)) (16 * k + 3790) (k + 3))
      (pw ((16 * k + 3790) * 2 ^ (k + 3)) (16 * k + 3790) (k + 3))
      (uL k ((16 * k + 3790) * 2 ^ (k + 3)) (16 * k + 3790)) := by
  refine ⟨uV k, uP k, ?_, ?_⟩
  · intro z w _
    obtain ⟨N, y, hr, ho, hN⟩ := Found.Pnp2402.u_run k z w
    obtain ⟨N', hN', hr', hin⟩ := Found.Pnp2404.u_inside k N _ y hr
    have hT : N <= (16 * k + 3790) * (z.length + 1) ^ (k + 3) := by
      cases hb : Nat.ble w.length (1 * z.length ^ (k + 1)) with
      | true =>
        rw [hb] at hN
        exact Nat.le_trans hN (Found.Pnp2403.time_true k z w hb)
      | false =>
        rw [hb] at hN
        exact Nat.le_trans hN (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (Found.Pnp2403.time_false k z.length))
    refine ⟨N', y, Nat.le_trans hN' (Nat.le_trans hT (Found.Pnp2403.time_pw k z.length)), hr', hin, ?_⟩
    show Found.Owf4.outBit (y 16) = uR k (splitE (enc z w)).1 (splitE (enc z w)).2
    rw [splitE_enc]
    exact ho
  · intro z
    exact exLen_iff _ _

theorem u_nts (k : Nat) : NTs (k + 3) (uL k ((16 * k + 3790) * 2 ^ (k + 3)) (16 * k + 3790)) :=
  ⟨_, _, u_npS k⟩

end Found.Pnp2405

#print axioms Found.Pnp2405.anyL_iff
#print axioms Found.Pnp2405.exLen_iff
#print axioms Found.Pnp2405.u_npS
#print axioms Found.Pnp2405.u_nts
