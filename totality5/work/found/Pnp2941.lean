/-
  T330 piece 2941. found/Pnp2941 -- H67 path (i), route (G3): the uniform form of the gap magnification.
  UDecT Y No T: one register program (Pnp20) solves the promise problem (Y, No) in the DecRMT convention (Pnp2290:
  input on register 13, output outBit of register 16, run inside the program) within T |x| steps. NoNearLinU: no such
  program with T N = N (lg N + 1)^c, for any c. LBgapU k: this holds for the gap problem (yesG (k + 1), NEx K) of
  mag_e for every K. MagU k K is the uniform magnification step: if NP_RM is contained in P_RM, then the gap problem
  has a uniform near-linear decider (the algorithm of decide_allF with its three query languages answered by
  polynomial-time programs on queries of length polylog N). o0_of_lbgapU: MagU k K and LBgapU k give O0 directly,
  with no circuit lower bound and no uniform-to-nonuniform step. MagU is the next target of route (G3).
    * UDecT, NoNearLinU, LBgapU, MagU, o0_of_lbgapU, udec_mono.
  CIC dependence: none.
-/
import found.Pnp2864
import found.Pnp2290
namespace Found.Pnp2941
set_option autoImplicit false
open Found.Pnp20 (Ins Cfg)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp59 (inpR)
open Found.Owf4 (outBit)
open Found.Pnp2514 (yesG)
open Found.Pnp2507 (lg)
open Found.Pnp2855 (NEx)

/-- one register program solves the promise problem (Y, No) within T |x| steps. -/
def UDecT (Y No : List Bool -> Prop) (T : Nat -> Nat) : Prop :=
  Exists fun D : List Ins => forall x : List Bool, Exists fun N : Nat => Exists fun y : Nat -> List Bool =>
    N <= T x.length /\ Runs D N 0 (inpR x) D.length y /\ Inside D N (Cfg.mk 0 (inpR x)) /\
    (Y x -> outBit (y 16) = true) /\ (No x -> outBit (y 16) = false)

/-- no uniform near-linear decider. -/
def NoNearLinU (Y No : List Bool -> Prop) : Prop :=
  forall c : Nat, Not (UDecT Y No (fun N => N * (lg N + 1) ^ c))

/-- the uniform gap lower bound. -/
def LBgapU (k : Nat) : Prop := forall K : Nat, NoNearLinU (yesG (k + 1)) (NEx K)

/-- the uniform magnification step. -/
def MagU (k K : Nat) : Prop :=
  (forall L, Found.Owf4.InNPrm L -> Found.Owf4.InPrm L) ->
    Exists fun c : Nat => UDecT (yesG (k + 1)) (NEx K) (fun N => N * (lg N + 1) ^ c)

/-- **The uniform route: MagU and the uniform gap lower bound give P != NP.** -/
theorem o0_of_lbgapU (k K : Nat) (hm : MagU k K) (h : LBgapU k) : Found.Pnp2329.O0 := fun hp =>
  match hm hp with
  | ⟨c, d⟩ => h K c d

theorem udec_mono (Y No : List Bool -> Prop) (T T' : Nat -> Nat) (hT : forall n, T n <= T' n) (h : UDecT Y No T) :
    UDecT Y No T' :=
  match h with
  | ⟨D, hD⟩ => ⟨D, fun x => match hD x with
    | ⟨N, y, hN, r, i, a, b⟩ => ⟨N, y, Nat.le_trans hN (hT x.length), r, i, a, b⟩⟩

end Found.Pnp2941

#print axioms Found.Pnp2941.o0_of_lbgapU
#print axioms Found.Pnp2941.udec_mono
