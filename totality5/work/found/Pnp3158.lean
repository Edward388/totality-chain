/-
  T330 piece 3158. found/Pnp3158 -- H67 route (i), MagU piece MU3c-28b-6k: the loop with the round query computes the hitZ
  rounds. The table conditions LenT and InT hold for every point list of candidates when they hold for each candidate
  (lenT_of, inT_of). So with the round query qL of Pnp3156 in the loop of Pnp3114 and the loop context
  cR = enc T (enc (tr n) (enc (tr L) (enc (tr l) c''))), the loop rounds are the hitZ rounds of Pnp2685 with the table
  function f = nthD T o val (loop_qL), given: each candidate has length exponent T.length and value below T.length, and
  the seed reader gF and threshold reader hhF return g m and hh at the round inputs the loop visits.
    * lenT_of, inT_of, loop_qL.
  CIC dependence: none.
-/
import found.Pnp3157
import found.Pnp3156
namespace Found.Pnp3158
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3111 (qfL)
open Found.Pnp3112 (seedL)
open Found.Pnp3139 (stQ)
open Found.Pnp3157 (loop_ctrHR)
open Found.Pnp2655 (allIn allIn_snoc)
open Found.Pnp3156 (qL hq_round)

theorem lenT_of (k : Nat) : forall qs : List (List Bool), (forall y, List.Mem y qs -> pow2 y.length = k) ->
    Found.Pnp3129.LenT k qs
  | [], _ => True.intro
  | q :: qs, h => ⟨h q (.head _), lenT_of k qs (fun y hy => h y (.tail _ hy))⟩

theorem inT_of (T : List Bool) : forall qs : List (List Bool), (forall y, List.Mem y qs -> Found.Owf295.val y < T.length) ->
    Found.Pnp3127.InT T qs
  | [], _ => True.intro
  | q :: qs, h => ⟨h q (.head _), inT_of T qs (fun y hy => h y (.tail _ hy))⟩

/-- **the loop with the round query computes the hitZ rounds.** -/
theorem loop_qL (gF : List Bool -> List Bool) (hhF : List Bool -> Nat) (g : Nat -> List (List Bool))
    (n L l M c hh : Nat) (c'' T d : List Bool) (pts : List (List Bool)) (hne : pts ≠ [])
    (hlen : forall y, List.Mem y pts -> pow2 y.length = T.length)
    (hval : forall y, List.Mem y pts -> Found.Owf295.val y < T.length)
    (hgv : forall ps, allIn pts ps -> forall y', List.Mem y' pts -> forall m, m < M ->
      gF (enc (tr m) (stQ y' T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = cList (fun x => x) (g m))
    (hgl : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (hhv : forall ps, allIn pts ps -> forall y', List.Mem y' pts -> forall m, m < M ->
      hhF (enc (tr m) (stQ y' T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = hh)
    (j : Nat) :
    revL (decC (CT (.list (.list .bool))) (ptOf (iterL (stepR (Fr2 (qfL (qL gF hhF)) (ptL (P := .list .bool) (fun y => y)))) j
      (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) c'')))) (enc (cList (fun x => x) pts) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))).2 =
      iterP (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps) d pts) j [] :=
  loop_ctrHR (qL gF hhF) tr n L l M c hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g
    (enc T (enc (tr n) (enc (tr L) (enc (tr l) c'')))) d pts hne
    (fun ps hps y' hy m hm =>
      hq_round gF g hhF m n L l M hh c'' y' T ps
        (lenT_of _ _ (fun y h => hlen y (allIn_snoc pts ps y' hps hy y h)))
        (inT_of _ _ (fun y h => hval y (allIn_snoc pts ps y' hps hy y h)))
        (hgv ps hps y' hy m hm) hm (hgl m hm) (hhv ps hps y' hy m hm)) j

end Found.Pnp3158

#print axioms Found.Pnp3158.lenT_of
#print axioms Found.Pnp3158.inT_of
#print axioms Found.Pnp3158.loop_qL
