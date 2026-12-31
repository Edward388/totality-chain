/-
  T330 piece 3298. found/Pnp3298 -- H67 route (i), MagU piece U3c-5d-3: goodness of the loop's chosen points by one
  test on the final state. For the round loop of loop_qLG (Pnp3162) with candidate list pts = d :: _ whose points have
  the table's padded length and index inside the table, after j + 1 rounds: lastQ of the final state is a round query
  input (QIn), and the goodness test goodT o gInF on it is true exactly when the chosen list (iterP of the round
  choice) has Ec f (RW n L L) <= 1 (good_final). The proof joins loop_qLG, iterP_last and pts_ok (Pnp3296), lastQ_loop
  (Pnp3297) and goodR_iff (Pnp3291).
    * good_final.
  CIC dependence: none.
-/
import found.Pnp3162
import found.Pnp3291
import found.Pnp3296
import found.Pnp3297
namespace Found.Pnp3298
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn)
open Found.Pnp3160 (gR hR ctxG selS)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3111 (qfL)

/-- **the goodness of the chosen points is one test on the final loop state.** -/
theorem good_final (g : Nat -> List (List Bool)) (n L l M c hh : Nat) (gs : List (List Bool)) (rest T d : List Bool)
    (pts' : List (List Bool))
    (hlen : forall y, List.Mem y (d :: pts') -> pow2 y.length = T.length)
    (hval : forall y, List.Mem y (d :: pts') -> Found.Owf295.val y < T.length)
    (hMg : M <= gs.length) (hsel : forall m, m < M -> selS gs m = cList (fun x => x) (g m))
    (hgl : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (j : Nat) :
    QIn (Found.Pnp3294.lastQ (iterL (stepR (Fr2 (qfL (Found.Pnp3156.qL gR hR)) (ptL (P := .list .bool) (fun y => y)))) (j + 1)
      (st (cList (fun x => x) (Found.Pnp3112.seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
        (enc (cList (fun x => x) (d :: pts')) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool))))))))) /\
    (Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ (iterL (stepR (Fr2 (qfL (Found.Pnp3156.qL gR hR))
      (ptL (P := .list .bool) (fun y => y)))) (j + 1)
      (st (cList (fun x => x) (Found.Pnp3112.seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
        (enc (cList (fun x => x) (d :: pts')) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))) = true <->
      Found.Pnp2641.Ec (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) (Found.Pnp2665.RW n L L)
        (iterP (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps)
          d (d :: pts')) (j + 1) []) <= 1) := by
  have hq := Found.Pnp3162.loop_qLG g n L l M c hh gs rest T d (d :: pts') (fun h => nomatch h) hlen hval hMg hsel hgl (j + 1)
  have ⟨ps, y, hP⟩ := Found.Pnp3296.iterP_last
    (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps) d (d :: pts')) j
  have hok := Found.Pnp3296.pts_ok T (fun ps => Found.Pnp2685.ctrH n L l M c hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps) d
    ⟨hlen d (.head _), hval d (.head _)⟩ (d :: pts') (fun y hy => ⟨hlen y hy, hval y hy⟩) (j + 1)
  rw [hP] at hq hok
  have hl := Found.Pnp3297.lastQ_loop (qfL (Found.Pnp3156.qL gR hR)) (ptL (P := .list .bool) (fun y => y))
    (Found.Pnp3112.seedL tr M) (d :: pts') T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) (j + 1)
    (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))) ps y hq
  rw [hl, hP]
  exact ⟨⟨0, n, L, l, ctxG hh gs rest, y, T, ps, rfl, hok.1⟩,
    Found.Pnp3291.goodR_iff 0 n L l (ctxG hh gs rest) y T ps hok.1 hok.2⟩

end Found.Pnp3298

#print axioms Found.Pnp3298.good_final
