/-
  T330 piece 3187. found/Pnp3187 -- H67 route (i), MagU piece MU3c-28b-6r9: loop states have the shape LoopSh. A loop
  state st X cR Tl Y (Pnp3069) with the seed list X = cList (seedL tr M), the candidate tail Tl = enc (cList ys) [],
  the context cR = enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))) and the current point Y the code of
  a loop value yst is the round input inp (seedL tr M) ys (enc Y cR) (st_inp). So its decoders (Pnp3078) read back
  the seeds, the context and the candidates, and under the side conditions of Pnp3180 the state satisfies LoopSh and
  the shape equation hz of cf_loopG1 (loopSh_st, hz_st).
    * st_inp, loopSh_st, hz_st.
  CIC dependence: none.
-/
import found.Pnp3185
import found.Pnp3110
namespace Found.Pnp3187
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3069 (st)
open Found.Pnp3078 (inp xsS c0S ysS xsS_val c0S_val ysS_val)
open Found.Pnp3108 (revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3185 (LoopSh)

theorem st_inp (xs ys : List (List Bool)) (cR Y : List Bool) :
    st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) Y = inp xs ys (enc Y cR) := rfl

/-- **a loop state has the shape LoopSh.** -/
theorem loopSh_st (M : Nat) (yst : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (T : List Bool)
    (n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool) (ys : List (List Bool))
    (hy : yst.2 = revL ps) (hMg : M <= gs.length) (hg0 : 0 < gs.length)
    (hsel : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length)
    (hys : forall y, y ∈ ys -> y.length = 0 \/ pow2 y.length = T.length) :
    LoopSh M
      (c0S (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
        (enc (cList (fun x => x) ys) []) (cV (vc (CT (.list (.list .bool))) yst))))
      (xsS (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
        (enc (cList (fun x => x) ys) []) (cV (vc (CT (.list (.list .bool))) yst))))
      (ysS (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
        (enc (cList (fun x => x) ys) []) (cV (vc (CT (.list (.list .bool))) yst)))) := by
  rw [st_inp, xsS_val, c0S_val, ysS_val]
  exact ⟨yst, ps, T, n, L, l, hh, gs, rest, rfl, rfl, hy, hMg, hg0, hsel, hps, hys⟩

/-- **a loop state satisfies the shape equation of the loop.** -/
theorem hz_st (xs ys : List (List Bool)) (cR Y : List Bool) :
    st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) Y =
      enc (enc (cList (fun x => x) (xsS (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) Y)))
        (c0S (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) Y)))
        (enc (cList (fun x => x) (ysS (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) Y))) []) := by
  rw [st_inp, xsS_val, c0S_val, ysS_val]

end Found.Pnp3187

#print axioms Found.Pnp3187.st_inp
#print axioms Found.Pnp3187.loopSh_st
#print axioms Found.Pnp3187.hz_st
