/-
  T330 piece 3299. found/Pnp3299 -- H67 route (i), MagU piece U3c-5e-1: the candidate list allBits m meets the
  length and index conditions of good_final (Pnp3298) when the table has length pow2 m. A word y read as a number
  is below pow2 |y| (val_lt2); every member of allBits m has length m (allBits_len); so every candidate has padded
  length pow2 m = |T| and index val y < |T| (cand_ok). The list is not empty (allBits_cons), so good_final applies
  with d the head (good_allBits).
    * val_lt2, cand_ok, good_allBits.
  CIC dependence: none.
-/
import found.Pnp3298
import found.Pnp2673
namespace Found.Pnp3299
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp3160 (gR hR ctxG selS)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL)
open Found.Pnp3111 (qfL)
open Found.Pnp8 (allBits)

/-- a word read as a number (Owf295.val) is below pow2 of its length. -/
theorem val_lt2 : forall l : List Bool, Found.Owf295.val l < pow2 l.length
  | [] => Nat.zero_lt_one
  | false :: q => Nat.add_lt_add (val_lt2 q) (val_lt2 q)
  | true :: q => by
    show Found.Owf295.val q + Found.Owf295.val q + 1 < pow2 q.length + pow2 q.length
    have h := val_lt2 q
    rw [Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_of_lt h) _) (Nat.add_lt_add_right h _)

/-- every member of allBits m has padded length |T| and index inside T when pow2 m = |T|. -/
theorem cand_ok (m : Nat) (T : List Bool) (hT : pow2 m = T.length) (y : List Bool) (hy : List.Mem y (allBits m)) :
    pow2 y.length = T.length /\ Found.Owf295.val y < T.length := by
  have hl : y.length = m := Found.Pnp8.allBits_len m y (Found.Pnp2673.mem_InL y (allBits m) hy)
  have e : pow2 y.length = T.length := hl ▸ hT
  exact ⟨e, e ▸ val_lt2 y⟩

/-- **good_final with the candidate list allBits m.** -/
theorem good_allBits (g : Nat -> List (List Bool)) (n L l M c hh : Nat) (gs : List (List Bool)) (rest T : List Bool)
    (m : Nat) (hT : pow2 m = T.length)
    (hMg : M <= gs.length) (hsel : forall i, i < M -> selS gs i = cList (fun x => x) (g i))
    (hgl : forall i, i < M -> forall z, List.Mem z (g i) -> i * (l * L + 1) <= z.length) (j : Nat) :
    Exists fun d => Exists fun pts' => allBits m = d :: pts' /\
    (Found.Pnp3147.QIn (Found.Pnp3294.lastQ (iterL (stepR (Fr2 (qfL (Found.Pnp3156.qL gR hR)) (ptL (P := .list .bool) (fun y => y)))) (j + 1)
      (st (cList (fun x => x) (Found.Pnp3112.seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
        (enc (cList (fun x => x) (allBits m)) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool))))))))) /\
    (Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ (iterL (stepR (Fr2 (qfL (Found.Pnp3156.qL gR hR))
      (ptL (P := .list .bool) (fun y => y)))) (j + 1)
      (st (cList (fun x => x) (Found.Pnp3112.seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
        (enc (cList (fun x => x) (allBits m)) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))) = true <->
      Found.Pnp2641.Ec (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) (Found.Pnp2665.RW n L L)
        (iterP (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps)
          d (allBits m)) (j + 1) []) <= 1)) := by
  have ⟨d, pts', e⟩ := Found.Owf8.allBits_cons m
  refine ⟨d, pts', e, ?_⟩
  rw [e]
  exact Found.Pnp3298.good_final g n L l M c hh gs rest T d pts'
    (fun y hy => (cand_ok m T hT y (e ▸ hy)).1) (fun y hy => (cand_ok m T hT y (e ▸ hy)).2) hMg hsel hgl j

end Found.Pnp3299

#print axioms Found.Pnp3299.val_lt2
#print axioms Found.Pnp3299.cand_ok
#print axioms Found.Pnp3299.good_allBits
