/-
  T330 piece 3614. found/Pnp3614 -- H67 route (i), step 8f-7t (path P6): the seedless names in the shape of the seeded ones.
  The decider files Pnp3385 onward use the seeded count through a few names only: the answer ansP of Pnp3370, the level
  items itemM of Pnp3379, the candidate count cntC with its domain CandIn, program fact cf_cntC and value cntC_val of
  Pnp3382, and the counter fact ctrH_local of Pnp3372. This file gives seedless versions with the same arguments and the
  same statement shapes: ansP is the seedless test on the honest input of the pair list, itemM the level item iP of
  Pnp3612 (the seed list g is not used), cntC the candidate count cntPC of Pnp3612, and ctrH_local relates the seedless
  counter ctrHg of Pnp3613 to the same key keyP. So the decider files can be copied with these names in place of the
  seeded ones (gen_seedless.py), with no other change to their proofs.
    * ansP, itemM, CandIn, cntC, cf_cntC, cntC_val, keyP, ctrH_local.
  CIC dependence: none.
-/
import found.Pnp3612
import found.Pnp3613
namespace Found.Pnp3614
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Pnp9 (pow2)
open Found.Owf219 (CompF)
open Found.Pnp2646 (cntB)
open Found.Pnp3112 (seedL)
open Found.Pnp3035 (NPinP)
open Found.Pnp3605 (Phi)
open Found.Pnp3606 (hon)
open Found.Pnp3379 (cSP)
open Found.Pnp3612 (RnF iP cntP cntPC)

/-- the seedless answer at level m for the pair list P (the arguments hh and g are not used). -/
def ansP (n L l M _hh : Nat) (_g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (m : Nat) : Bool :=
  cond (Nat.ble (m + 1) M)
    (Phi (hon l L n m (enc (tr P.length) (Found.Pnp2629.pchain P)) (false :: Found.Pnp2654.zs (l * L))
      (enc (tr (RnF l L m)) (tr (RnF l L m))))) false

/-- the level item (the seed list g is not used). -/
def itemM (L l : Nat) (_g : Nat -> List (List Bool)) (m : Nat) : List Bool := iP L l m

/-- a candidate input. -/
def CandIn (e : List Bool) : Prop :=
  Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat => Exists fun hh : Nat => Exists fun M : Nat =>
  Exists fun g : Nat -> List (List Bool) => Exists fun P : List (Prod (List Bool) Bool) =>
  Exists fun y : List Bool => Exists fun b : Bool =>
    e = enc (cSP n L l hh P) (enc (enc y [b]) (enc (cList (fun x => x) (seedL (itemM L l g) M)) []))

/-- the seedless count of one candidate. -/
def cntC (e : List Bool) : List Bool := cntPC e

/-- **under NPinP, the seedless count of a candidate is one program.** -/
theorem cf_cntC (hp : NPinP) : CompF CandIn cntC :=
  Found.Owf219.cf_mono Found.Pnp3612.CandP CandIn cntPC (Found.Pnp3612.cf_cntPC hp) (fun _ he =>
    match he with
    | ⟨_, _, _, _, _, _, _, _, _, h⟩ => ⟨_, _, _, h⟩)

/-- **its value is the candidate's seedless count in unary.** -/
theorem cntC_val (n L l hh M : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (y : List Bool) (b : Bool) :
    cntC (enc (cSP n L l hh P) (enc (enc y [b]) (enc (cList (fun x => x) (seedL (itemM L l g) M)) []))) =
      tr (cntB (ansP n L l M hh g (P ++ [(y, b)])) M) := by
  show cntP (Found.Pnp3382.bldC (enc (cSP n L l hh P) (enc (enc y [b]) (enc (cList (fun x => x) (seedL (iP L l) M)) [])))) = _
  rw [Found.Pnp3382.bldC_val, Found.Pnp3381.addP_val, Found.Pnp3612.cnt_key]
  exact congrArg tr (Found.Pnp2685.cntB_congr _ _ M (fun m hm => by
    show _ = cond (Nat.ble (m + 1) M) _ false
    rw [Found.Owf49.ble_true_of_le (m + 1) M hm]
    rfl))

/-- the key of a pair list. -/
def keyP (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) : Nat :=
  pow2 (cntB (ansP n L l M hh g P) M) * pow2 c

/-- **the seedless counter is the key of the pair list with the candidate's pair.** -/
theorem ctrH_local (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (_hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (y : List Bool) :
    Found.Pnp3613.ctrHg n L l M c hh f g ps y = keyP n L l M c hh g (Found.Pnp2673.pairsOf f ps ++ [(y, f y)]) :=
  congrArg (fun t => pow2 t * pow2 c) (Found.Pnp2685.cntB_congr _ _ M (fun m hm => by
    show cond (Nat.ble (m + 1) M) _ false = cond (Nat.ble (m + 1) M) _ false
    rw [Found.Owf49.ble_true_of_le (m + 1) M hm]
    show Phi _ = Phi _
    rw [← Found.Pnp3370.pairs_snoc f y ps]
    rfl))

end Found.Pnp3614

#print axioms Found.Pnp3614.cf_cntC
#print axioms Found.Pnp3614.cntC_val
#print axioms Found.Pnp3614.ctrH_local
