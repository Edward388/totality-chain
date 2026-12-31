/-
  T330 piece 3642. found/Pnp3642 -- H67 route (i): the uniform form UDecT with bound N (lg N + 1)^c is empty.
  UDecT Y No T (Pnp2941) asks for one program D that stops within T |x| steps on every input x. With
  T N = N (lg N + 1)^c the bound at the empty input is 0, so D stops at pc |D| after 0 steps, that is D = [] (nil_of_zero),
  and the empty program leaves register 16 empty on every input (run_nil), so it answers false everywhere. Hence UDecT
  fails as soon as Y has one instance (udecT_nil), NoNearLinU holds for every such Y (nnlu_of_yes), and LBgapU of
  Pnp2941 holds outright once the gap problem has a yes instance (lbgapU_of_yes): the uniform route of Pnp2941 is
  equivalent to O0 itself and adds nothing. The promise form (UDecP, LBgapP of Pnp3623) is not affected, since a
  truth table has length at least 2.
  The corrected uniform form uses the bound TB c N = (N + 2) (lg N + 2)^c, which is positive at every length: UDecT2,
  NoNearLinU2, LBgapU2, MagU2, o0_of_lbgapU2 (MagU2 and LBgapU2 give O0), UConv2 and magU2_of_magP (MagP and UConv2 give
  MagU2).
    * run_nil, nil_of_zero, udecT_nil, zero_mul0, nnlu_of_yes, lbgapU_of_yes, TB, NoNearLinU2, LBgapU2, MagU2,
      o0_of_lbgapU2, UConv2, magU2_of_magP.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3623

namespace Found.Pnp3642
set_option autoImplicit false
open Found.Pnp20 (Ins Cfg run)
open Found.Pnp21 (Runs)
open Found.Pnp59 (inpR)
open Found.Owf4 (outBit)
open Found.Pnp2514 (yesG)
open Found.Pnp2507 (lg)
open Found.Pnp2855 (NEx)
open Found.Pnp2941 (UDecT NoNearLinU LBgapU)
open Found.Pnp3623 (UDecP MagP)

theorem run_nil : forall (N : Nat) (c : Cfg), run [] N c = c
  | 0, _ => rfl
  | N + 1, c => run_nil N c

theorem nil_of_zero (D : List Ins) (x y : Nat -> List Bool) (h : Runs D 0 0 x D.length y) : D = [] :=
  match D, h with
  | [], _ => rfl
  | _ :: _, h => nomatch h.1

/-- **a program that stops after 0 steps on the empty input answers false everywhere.** -/
theorem udecT_nil (Y No : List Bool -> Prop) (T : Nat -> Nat) (hT : T 0 = 0) (h : UDecT Y No T)
    (x : List Bool) (hx : Y x) : False :=
  match h with
  | ⟨D, hD⟩ =>
    match hD [] with
    | ⟨N, y, hN, hR, _, _, _⟩ =>
      have hN0 : N = 0 := Nat.le_antisymm (Nat.le_trans hN (Nat.le_of_eq hT)) (Nat.zero_le N)
      have hR0 : Runs D 0 0 (inpR []) D.length y := hN0 ▸ hR
      have hD0 : D = [] := nil_of_zero D (inpR []) y hR0
      match hD x with
      | ⟨N', y', _, hR', _, hY, _⟩ =>
        have e : y' 16 = [] := by
          rw [← hR'.2 16, hD0, run_nil N' (Cfg.mk 0 (inpR x))]
          rfl
        nomatch ((congrArg outBit e).symm.trans (hY hx))

theorem zero_mul0 : forall k : Nat, 0 * k = 0
  | 0 => rfl
  | k + 1 => zero_mul0 k

theorem nnlu_of_yes (Y No : List Bool -> Prop) (hY : Exists fun x => Y x) : NoNearLinU Y No := fun c h =>
  match hY with
  | ⟨x, hx⟩ => udecT_nil Y No (fun N => N * (lg N + 1) ^ c) (zero_mul0 _) h x hx

/-- **LBgapU of Pnp2941 holds outright once the gap problem has a yes instance.** -/
theorem lbgapU_of_yes (k : Nat) (hY : Exists fun x => yesG (k + 1) x) : LBgapU k := fun K =>
  nnlu_of_yes (yesG (k + 1)) (NEx K) hY

/-- the corrected near-linear bound, positive at every length. -/
def TB (c N : Nat) : Nat := (N + 2) * (lg N + 2) ^ c

def NoNearLinU2 (Y No : List Bool -> Prop) : Prop := forall c : Nat, Not (UDecT Y No (TB c))

def LBgapU2 (k : Nat) : Prop := forall K : Nat, NoNearLinU2 (yesG (k + 1)) (NEx K)

def MagU2 (k K : Nat) : Prop :=
  (forall L, Found.Owf4.InNPrm L -> Found.Owf4.InPrm L) -> Exists fun c : Nat => UDecT (yesG (k + 1)) (NEx K) (TB c)

/-- **MagU2 and the corrected uniform gap lower bound give P != NP.** -/
theorem o0_of_lbgapU2 (k K : Nat) (hm : MagU2 k K) (h : LBgapU2 k) : Found.Pnp2329.O0 := fun hp =>
  match hm hp with
  | ⟨c, d⟩ => h K c d

/-- the corrected conversion from the promise form to every input. -/
def UConv2 (k K : Nat) : Prop :=
  forall c : Nat, UDecP (yesG (k + 1)) (NEx K) (fun N => N * (lg N + 1) ^ c) ->
    Exists fun c' : Nat => UDecT (yesG (k + 1)) (NEx K) (TB c')

theorem magU2_of_magP (k K : Nat) (hm : MagP k K) (hc : UConv2 k K) : MagU2 k K := fun hp =>
  match hm hp with
  | ⟨c, d⟩ => hc c d

end Found.Pnp3642

#print axioms Found.Pnp3642.run_nil
#print axioms Found.Pnp3642.nil_of_zero
#print axioms Found.Pnp3642.udecT_nil
#print axioms Found.Pnp3642.zero_mul0
#print axioms Found.Pnp3642.nnlu_of_yes
#print axioms Found.Pnp3642.lbgapU_of_yes
#print axioms Found.Pnp3642.o0_of_lbgapU2
#print axioms Found.Pnp3642.magU2_of_magP
