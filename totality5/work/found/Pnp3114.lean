/-
  T330 piece 3114. found/Pnp3114 -- H67 route (i), MagU piece MU3c-27d: the loop's rounds are the decider's rounds.
  Take points to be bit strings (P = list bool, pnt the identity) and the seed list seedL xm M. If the query q, read
  through dropC, answers for seed m < M exactly the answer ans ps y' m of the decider (hq), then the loop's choice
  stepOf is the decider's choice amin of pow2 (cntB (ans ps .) M) * pow2 c (step_eq_dec: cntL_seed of Pnp3112,
  cntB_congr of Pnp2685, amin_pow of Pnp3113). So the loop from the empty point list computes the decider's rounds
  iterP (loop_dec_rounds, by iterP_ext), and with ans the threshold answers of Pnp2685 the rounds are those of ctrH
  (loop_ctrH).
    * iterP_ext, step_eq_dec, loop_dec_rounds, loop_ctrH.
  CIC dependence: none.
-/
import found.Pnp3113
import found.Pnp3111
import found.Pnp2685
namespace Found.Pnp3114
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp2646 (cntB)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3100 (cntOf)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3109 (stepOf amin_congr)
open Found.Pnp3111 (qfL dropC_val loop_rounds_L)
open Found.Pnp3112 (seedL cntL_seed)
open Found.Pnp3113 (amin_pow)

theorem iterP_ext {X : Type} (s1 s2 : List X -> X) (h : forall ps, s1 ps = s2 ps) : forall (j : Nat) (ps : List X),
    iterP s1 j ps = iterP s2 j ps
  | 0, _ => rfl
  | j + 1, ps => by
    show iterP s1 j (ps ++ [s1 ps]) = iterP s2 j (ps ++ [s2 ps])
    rw [h ps]
    exact iterP_ext s1 s2 h j _

/-- **the loop's choice is the decider's choice.** -/
theorem step_eq_dec (q : List Bool -> List Bool) (xm : Nat -> List Bool) (M c : Nat) (cR d : List Bool)
    (pts : List (List Bool)) (ans : List (List Bool) -> List Bool -> Nat -> Bool)
    (hq : forall (ps : List (List Bool)) (y' : List Bool) (m : Nat), m < M ->
      Found.Pnp2676.HitL (q (enc (enc (enc (cV (vc (.list (.list .bool)) (revL ps))) cR) y') (enc (xm m) []))) = ans ps y' m)
    (ps : List (List Bool)) :
    stepOf (P := .list .bool) (qfL q) (fun y => y) (seedL xm M) pts cR d ps =
      amin (fun y => pow2 (cntB (ans ps y) M) * pow2 c) d pts := by
  rw [amin_pow]
  exact amin_congr _ _ (fun y' => (cntL_seed _ xm M).trans
    (Found.Pnp2685.cntB_congr _ _ M (fun m hm => by
      exact (congrArg (fun w => Found.Pnp2676.HitL (q w))
        (dropC_val (P := .list .bool) (((0 : Nat), revL ps) : Ty.D (CT (.list (.list .bool)))) cR y' (xm m))).trans
        (hq ps y' m hm)))) d pts

/-- **from the empty point list the loop computes the decider's rounds.** -/
theorem loop_dec_rounds (q : List Bool -> List Bool) (xm : Nat -> List Bool) (M c : Nat) (cR d : List Bool)
    (pts : List (List Bool)) (hne : pts ≠ []) (ans : List (List Bool) -> List Bool -> Nat -> Bool)
    (hq : forall (ps : List (List Bool)) (y' : List Bool) (m : Nat), m < M ->
      Found.Pnp2676.HitL (q (enc (enc (enc (cV (vc (.list (.list .bool)) (revL ps))) cR) y') (enc (xm m) []))) = ans ps y' m)
    (j : Nat) :
    revL (decC (CT (.list (.list .bool))) (ptOf (iterL (stepR (Fr2 (qfL q) (ptL (P := .list .bool) (fun y => y)))) j
      (st (cList (fun x => x) (seedL xm M)) cR (enc (cList (fun x => x) pts) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))).2 =
      iterP (fun ps => amin (fun y => pow2 (cntB (ans ps y) M) * pow2 c) d pts) j [] :=
  (loop_rounds_L (P := .list .bool) q (fun y => y) (seedL xm M) pts cR d hne j (((0 : Nat), []) : Ty.D (CT (.list (.list .bool))))).trans
    (iterP_ext _ _ (step_eq_dec q xm M c cR d pts ans hq) j [])

/-- the threshold answers of the decider of Pnp2685. -/
def ansH (n L l M hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool)) (y : List Bool)
    (m : Nat) : Bool :=
  cond (Nat.ble (m + 1) M)
    (Nat.ble hh (Found.Pnp2591.wcnt (Found.Pnp2644.hitZ m (l * L + 1)
      (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g m))) false

theorem ctrH_eq (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (y : List Bool) : Found.Pnp2685.ctrH n L l M c hh f g ps y = pow2 (cntB (ansH n L l M hh f g ps y) M) * pow2 c := rfl

/-- **with the threshold answers the loop computes the hitZ rounds of Pnp2685.** -/
theorem loop_ctrH (q : List Bool -> List Bool) (xm : Nat -> List Bool) (n L l M c hh : Nat) (f : List Bool -> Bool)
    (g : Nat -> List (List Bool)) (cR d : List Bool) (pts : List (List Bool)) (hne : pts ≠ [])
    (hq : forall (ps : List (List Bool)) (y' : List Bool) (m : Nat), m < M ->
      Found.Pnp2676.HitL (q (enc (enc (enc (cV (vc (.list (.list .bool)) (revL ps))) cR) y') (enc (xm m) []))) =
        ansH n L l M hh f g ps y' m)
    (j : Nat) :
    revL (decC (CT (.list (.list .bool))) (ptOf (iterL (stepR (Fr2 (qfL q) (ptL (P := .list .bool) (fun y => y)))) j
      (st (cList (fun x => x) (seedL xm M)) cR (enc (cList (fun x => x) pts) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))).2 =
      iterP (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d pts) j [] :=
  (loop_dec_rounds q xm M c cR d pts hne (ansH n L l M hh f g) hq j).trans
    (iterP_ext _ _ (fun ps => amin_congr _ _ (fun y => (ctrH_eq n L l M c hh f g ps y).symm) d pts) j [])

end Found.Pnp3114

#print axioms Found.Pnp3114.iterP_ext
#print axioms Found.Pnp3114.step_eq_dec
#print axioms Found.Pnp3114.loop_dec_rounds
#print axioms Found.Pnp3114.ctrH_eq
#print axioms Found.Pnp3114.loop_ctrH
