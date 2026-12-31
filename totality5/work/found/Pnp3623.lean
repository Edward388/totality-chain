/-
  T330 piece 3623. found/Pnp3623 -- H67 route (i), step 8f-8c (path P6, wrapping): the promise form of the uniform
  magnification step.
  The run theorems of the seedless decider cover inputs whose length is a power of two, at least 2 (tables srcF k f, k >= 1). UDecP asks a
  uniform decider to run within the time bound, stay inside its program and answer correctly only on such inputs;
  UDecT (Pnp2941) asks the run on every input, so UDecT gives UDecP (udecP_of_T). The promise gap lower bound LBgapP is
  therefore at least as strong as LBgapU (lbgapU_of_lbgapP), and MagP with LBgapP still gives O0 (o0_of_lbgapP). The
  remaining conversion from a promise decider to a decider on every input is the named statement UConv; MagP and UConv
  give MagU (magU_of_magP).
    * PowLen, UDecP, NoNearLinP, LBgapP, MagP, UConv, udecP_of_T, nnlp_of_P, lbgapU_of_lbgapP, o0_of_lbgapP, magU_of_magP.
  CIC dependence: none.
-/
import found.Pnp2941
namespace Found.Pnp3623
set_option autoImplicit false
open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp59 (inpR)
open Found.Owf4 (outBit)
open Found.Pnp2514 (yesG)
open Found.Pnp2507 (lg)
open Found.Pnp2855 (NEx)
open Found.Pnp2941 (UDecT NoNearLinU LBgapU MagU)

/-- inputs of power-of-two length at least 2 (truth tables of at least one variable). -/
def PowLen (x : List Bool) : Prop := x.length = 2 ^ lg x.length /\ 2 <= x.length

/-- a uniform decider that is fast, stays inside and is correct on truth tables. -/
def UDecP (Y No : List Bool -> Prop) (T : Nat -> Nat) : Prop :=
  Exists fun D : List Ins => forall x : List Bool, PowLen x -> Exists fun N : Nat => Exists fun y : Nat -> List Bool =>
    N <= T x.length /\ Runs D N 0 (inpR x) D.length y /\ Inside D N (Cfg.mk 0 (inpR x)) /\
    (Y x -> outBit (y 16) = true) /\ (No x -> outBit (y 16) = false)

def NoNearLinP (Y No : List Bool -> Prop) : Prop := forall c : Nat, Not (UDecP Y No (fun N => N * (lg N + 1) ^ c))

/-- the promise gap lower bound. -/
def LBgapP (k : Nat) : Prop := forall K : Nat, NoNearLinP (yesG (k + 1)) (NEx K)

/-- the promise magnification step. -/
def MagP (k K : Nat) : Prop :=
  (forall L, Found.Owf4.InNPrm L -> Found.Owf4.InPrm L) ->
    Exists fun c : Nat => UDecP (yesG (k + 1)) (NEx K) (fun N => N * (lg N + 1) ^ c)

/-- the remaining conversion: a near-linear promise decider extends to every input. -/
def UConv (k K : Nat) : Prop :=
  forall c : Nat, UDecP (yesG (k + 1)) (NEx K) (fun N => N * (lg N + 1) ^ c) ->
    Exists fun c' : Nat => UDecT (yesG (k + 1)) (NEx K) (fun N => N * (lg N + 1) ^ c')

theorem udecP_of_T (Y No : List Bool -> Prop) (T : Nat -> Nat) (h : UDecT Y No T) : UDecP Y No T :=
  match h with
  | ⟨D, hD⟩ => ⟨D, fun x _ => hD x⟩

theorem nnlp_of_P (Y No : List Bool -> Prop) (h : NoNearLinP Y No) : NoNearLinU Y No :=
  fun c d => h c (udecP_of_T _ _ _ d)

/-- **the promise lower bound is at least as strong.** -/
theorem lbgapU_of_lbgapP (k : Nat) (h : LBgapP k) : LBgapU k := fun K => nnlp_of_P _ _ (h K)

/-- **the promise route: MagP and LBgapP give P != NP.** -/
theorem o0_of_lbgapP (k K : Nat) (hm : MagP k K) (h : LBgapP k) : Found.Pnp2329.O0 := fun hp =>
  match hm hp with
  | ⟨c, d⟩ => h K c d

/-- **MagP and the conversion give MagU.** -/
theorem magU_of_magP (k K : Nat) (hm : MagP k K) (hc : UConv k K) : MagU k K := fun hp =>
  match hm hp with
  | ⟨c, d⟩ => hc c d

end Found.Pnp3623

#print axioms Found.Pnp3623.udecP_of_T
#print axioms Found.Pnp3623.nnlp_of_P
#print axioms Found.Pnp3623.lbgapU_of_lbgapP
#print axioms Found.Pnp3623.o0_of_lbgapP
#print axioms Found.Pnp3623.magU_of_magP
