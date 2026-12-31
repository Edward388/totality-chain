/-
  T330 piece 3300. found/Pnp3300 -- H67 route (i), MagU piece U3c-5e-2: the round loop over the candidates allBits m
  always ends in a state whose last round query input is defined, for any query q (no seed or goodness condition).
  The loop computes iterP rounds of the choice stepOf (loop_rounds_L, Pnp3111); every choice is a member of allBits m
  or its head, so the chosen points have padded length |T| when pow2 m = |T| (pts_ok, cand_ok); after N > 0 rounds
  the chosen list is ps ++ [y] (iterP_last), so the final state is in LS and its lastQ lies in QIn (qin_loop).
    * qin_loop.
  CIC dependence: none.
-/
import found.Pnp3299
import found.Pnp3111
namespace Found.Pnp3300
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL)
open Found.Pnp3111 (qfL)
open Found.Pnp3192 (TP)
open Found.Pnp8 (allBits)

/-- **the loop over allBits m ends in LS with a defined last round query input.** -/
theorem qin_loop (q : List Bool -> List Bool) (xs : List (List Bool)) (m : Nat) (T : List Bool) (hT : pow2 m = T.length)
    (n L l : Nat) (c'' : List Bool) (N : Nat) (hN : 0 < N) :
    Found.Pnp3294.LS (iterL (stepR (Fr2 (qfL q) (ptL (P := .list .bool) (fun y => y)))) N
      (st (cList (fun x => x) xs) (enc T (enc (tr n) (enc (tr L) (enc (tr l) c''))))
        (enc (cList (fun x => x) (allBits m)) []) (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP)))))) /\
    Found.Pnp3147.QIn (Found.Pnp3294.lastQ (iterL (stepR (Fr2 (qfL q) (ptL (P := .list .bool) (fun y => y)))) N
      (st (cList (fun x => x) xs) (enc T (enc (tr n) (enc (tr L) (enc (tr l) c''))))
        (enc (cList (fun x => x) (allBits m)) []) (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP))))))) := by
  cases N with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ j =>
    have ⟨d, pts', e⟩ := Found.Owf8.allBits_cons m
    have hne : allBits m ≠ [] := by rw [e]; exact fun h => nomatch h
    have hr := Found.Pnp3111.loop_rounds_L (P := .list .bool) q (fun y => y) xs (allBits m)
      (enc T (enc (tr n) (enc (tr L) (enc (tr l) c'')))) d hne (j + 1) (((0 : Nat), []) : Ty.D (CT TP))
    have ⟨ps, y, hP⟩ := Found.Pnp3296.iterP_last
      (Found.Pnp3109.stepOf (P := .list .bool) (qfL q) (fun y => y) xs (allBits m) (enc T (enc (tr n) (enc (tr L) (enc (tr l) c'')))) d) j
    have hd : List.Mem d (allBits m) := by rw [e]; exact .head _
    have hok : Found.Pnp3129.LenT T.length
        (iterP (Found.Pnp3109.stepOf (P := .list .bool) (qfL q) (fun y => y) xs (allBits m) (enc T (enc (tr n) (enc (tr L) (enc (tr l) c'')))) d)
          (j + 1) []) :=
      (Found.Pnp3296.pts_ok T _ d (Found.Pnp3299.cand_ok m T hT d hd) (allBits m) (Found.Pnp3299.cand_ok m T hT) (j + 1)).1
    have hok2 : Found.Pnp3129.LenT T.length (ps ++ [y]) :=
      Eq.subst (motive := fun w : List (List Bool) => Found.Pnp3129.LenT T.length w) hP hok
    have h2 := hr.trans hP
    refine ⟨Found.Pnp3297.ls_loop (qfL q) (ptL (P := .list .bool) (fun y => y)) xs (allBits m) _ (j + 1) _ ps y h2, ?_⟩
    rw [Found.Pnp3297.lastQ_loop (qfL q) (ptL (P := .list .bool) (fun y => y)) xs (allBits m) T _ (j + 1) _ ps y h2]
    exact ⟨0, n, L, l, c'', y, T, ps, rfl, hok2⟩

end Found.Pnp3300

#print axioms Found.Pnp3300.qin_loop
