/-
  T330 piece 3157. found/Pnp3157 -- H67 route (i), MagU piece MU3c-28b-6j: the loop rounds with query answers needed only
  at visited point lists. The least-value choice depends only on its values on the candidate list (amin_congrM). A point
  list allIn pts ps uses only candidates; it stays so when the chosen candidate is appended (allIn_snoc, amin_mem), so
  two step maps that agree on such lists give the same rounds from the empty list (iterP_extR). Hence the loop of
  Pnp3114 computes the hitZ rounds of Pnp2685 when the query's HitL answer equals the threshold answer only at point
  lists of candidates and at candidates y' (loop_ctrHR), which is where hq_round (Pnp3156) applies.
    * aminA_congrM, amin_congrM, iterP_extR, step_eq_decR, loop_ctrHR.
  CIC dependence: none.
-/
import found.Pnp3114
import found.Pnp2655
namespace Found.Pnp3157
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin aminA mem_skip amin_mem)
open Found.Pnp2638 (iterP)
open Found.Pnp2646 (cntB)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3109 (stepOf)
open Found.Pnp3111 (qfL dropC_val loop_rounds_L)
open Found.Pnp3112 (seedL cntL_seed)
open Found.Pnp3113 (amin_pow)
open Found.Pnp3114 (ansH ctrH_eq)
open Found.Pnp2655 (allIn allIn_snoc)

theorem aminA_congrM {X : Type} (A B : X -> Nat) : forall (ys : List X) (b : X),
    (forall z, List.Mem z (b :: ys) -> A z = B z) -> aminA A b ys = aminA B b ys
  | [], _, _ => rfl
  | y :: ys, b, h => by
    show aminA A (cond (Nat.ble (A b) (A y)) b y) ys = aminA B (cond (Nat.ble (B b) (B y)) b y) ys
    rw [h b (.head _), h y (.tail _ (.head _))]
    cases Nat.ble (B b) (B y) with
    | true => exact aminA_congrM A B ys b (fun z hz => h z (mem_skip b y ys z hz))
    | false => exact aminA_congrM A B ys y (fun z hz => h z (.tail _ hz))

theorem amin_congrM {X : Type} (A B : X -> Nat) (d : X) : forall ys : List X,
    (forall z, List.Mem z ys -> A z = B z) -> amin A d ys = amin B d ys
  | [], _ => rfl
  | y :: ys, h => aminA_congrM A B ys y h

theorem iterP_extR {X : Type} (pts : List X) (s1 s2 : List X -> X) (h : forall ps, allIn pts ps -> s1 ps = s2 ps)
    (hs : forall ps, allIn pts ps -> List.Mem (s2 ps) pts) : forall (j : Nat) (ps : List X), allIn pts ps ->
    iterP s1 j ps = iterP s2 j ps
  | 0, _, _ => rfl
  | j + 1, ps, hps => by
    show iterP s1 j (ps ++ [s1 ps]) = iterP s2 j (ps ++ [s2 ps])
    rw [h ps hps]
    exact iterP_extR pts s1 s2 h hs j _ (allIn_snoc pts ps _ hps (hs ps hps))

/-- **the loop's choice is the decider's choice at point lists of candidates.** -/
theorem step_eq_decR (q : List Bool -> List Bool) (xm : Nat -> List Bool) (M c : Nat) (cR d : List Bool)
    (pts : List (List Bool)) (ans : List (List Bool) -> List Bool -> Nat -> Bool) (ps : List (List Bool))
    (hq : forall (y' : List Bool), List.Mem y' pts -> forall (m : Nat), m < M ->
      Found.Pnp2676.HitL (q (enc (enc (enc (cV (vc (.list (.list .bool)) (revL ps))) cR) y') (enc (xm m) []))) = ans ps y' m) :
    stepOf (P := .list .bool) (qfL q) (fun y => y) (seedL xm M) pts cR d ps =
      amin (fun y => pow2 (cntB (ans ps y) M) * pow2 c) d pts := by
  rw [amin_pow]
  exact amin_congrM _ _ d pts (fun y' hy' => (cntL_seed _ xm M).trans
    (Found.Pnp2685.cntB_congr _ _ M (fun m hm =>
      (congrArg (fun w => Found.Pnp2676.HitL (q w))
        (dropC_val (P := .list .bool) (((0 : Nat), revL ps) : Ty.D (CT (.list (.list .bool)))) cR y' (xm m))).trans
        (hq y' hy' m hm))))

/-- **the loop computes the hitZ rounds when the query answers hold at visited point lists.** -/
theorem loop_ctrHR (q : List Bool -> List Bool) (xm : Nat -> List Bool) (n L l M c hh : Nat) (f : List Bool -> Bool)
    (g : Nat -> List (List Bool)) (cR d : List Bool) (pts : List (List Bool)) (hne : pts ≠ [])
    (hq : forall (ps : List (List Bool)), allIn pts ps -> forall (y' : List Bool), List.Mem y' pts -> forall (m : Nat), m < M ->
      Found.Pnp2676.HitL (q (enc (enc (enc (cV (vc (.list (.list .bool)) (revL ps))) cR) y') (enc (xm m) []))) =
        ansH n L l M hh f g ps y' m)
    (j : Nat) :
    revL (decC (CT (.list (.list .bool))) (ptOf (iterL (stepR (Fr2 (qfL q) (ptL (P := .list .bool) (fun y => y)))) j
      (st (cList (fun x => x) (seedL xm M)) cR (enc (cList (fun x => x) pts) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))).2 =
      iterP (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d pts) j [] :=
  (loop_rounds_L (P := .list .bool) q (fun y => y) (seedL xm M) pts cR d hne j (((0 : Nat), []) : Ty.D (CT (.list (.list .bool))))).trans
    ((iterP_extR pts _ _ (fun ps hps => (step_eq_decR q xm M c cR d pts (ansH n L l M hh f g) ps (hq ps hps)).trans
        (Found.Pnp3109.amin_congr _ _ (fun y => (ctrH_eq n L l M c hh f g ps y).symm) d pts))
      (fun _ _ => amin_mem _ d pts hne) j [] (fun _ h => nomatch h)))

end Found.Pnp3157

#print axioms Found.Pnp3157.aminA_congrM
#print axioms Found.Pnp3157.amin_congrM
#print axioms Found.Pnp3157.iterP_extR
#print axioms Found.Pnp3157.step_eq_decR
#print axioms Found.Pnp3157.loop_ctrHR
