/-
  T330 piece 3426. found/Pnp3426 -- chain 3, step 18t-11h-20x(c2): the value bounds of the branches of the dispatch term.
  For any operations o, at a step environment with stack acc and token tok: each branch c0, c1 op, c4, c5, c6 of the
  dispatch term chainT o (Pnp3025) has value bound W when its own value, the stack and the token code in at most W
  bits, the default value has value bound W, and the operation has value bound W at the stack entries it reads (the
  top, or the two top entries, with the default value for a missing entry) (vb_c0, vb_c1, vb_c4, vb_c5, vb_c6).
    * top_eq, vb_df, vb_arg, vb_c0, vb_c1, vb_c4, vb_c5, vb_c6.
  CIC dependence: none.
-/
import found.Pnp3425
import found.Pnp3165
import found.Pnp3404
namespace Found.Pnp3426
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 lift agree_lift)
open Found.Pnp2989 (hdT tlT)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3023 (topS restS)
open Found.Pnp3025 (TokT Ops cS chainT c0 c1 c4 c5 c6 accT argT tagT dfT W3 envS agW den_dfT den_top den_rest)
open Found.Pnp3155 (code_mem)
open Found.Pnp3165 (vb_hd vb_tl)

variable {G : List Ty} {V : Ty}

section
variable (W : Nat) (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (tok : Nat × Nat) (tl : List (Nat × Nat))

/-- the default value at the step environment. -/
theorem vb_df (hdf : VB W o.opDflt r) : VB W (dfT o) (envS r acc tok tl) := vb_ren W o.opDflt W3 r _ (agW r acc tok tl) hdf

/-- the argument of the token. -/
theorem vb_arg (htok : (cV (vc TokT tok)).length <= W) : VB W (argT (G := G) (V := V)) (envS r acc tok tl) :=
  ⟨Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .nat) tok) htok, htok⟩

/-- the head of an output list codes within the list. -/
theorem hd_code (x : Ty.D V) (l : List (Ty.D V)) (h : (cV (vc (.list V) (x :: l))).length <= W) : (cV (vc V x)).length <= W :=
  Nat.le_trans (code_mem V (List.Mem.head l)) h

/-- **the variable branch.** -/
theorem vb_c0 (hout : (cV (vc (.list V) (den (c0 o) (envS r acc tok tl)))).length <= W) (hacc : (cV (vc (.list V) acc)).length <= W)
    (htok : (cV (vc TokT tok)).length <= W) (hop : VB W o.opVar (Env.cons (t := .nat) tok.2 r)) : VB W (c0 o) (envS r acc tok tl) :=
  ⟨hout, ⟨hd_code W _ _ hout, vb_arg W r acc tok tl htok,
    vb_ren W o.opVar (lift .nat W3) (Env.cons (t := .nat) tok.2 r) _ (agree_lift .nat W3 r _ (agW r acc tok tl) tok.2) hop⟩, hacc⟩

/-- **the branch of a gate on the top entry.** -/
theorem vb_c1 (op : Tm (V :: G) V) (hout : (cV (vc (.list V) (den (c1 op o) (envS r acc tok tl)))).length <= W) (hacc : (cV (vc (.list V) acc)).length <= W)
    (hdf : VB W o.opDflt r) (hop : VB W op (Env.cons (topS (den o.opDflt r) acc) r)) : VB W (c1 op o) (envS r acc tok tl) := by
  have e1 : den (hdT (dfT o) accT) (envS r acc tok tl) = topS (den o.opDflt r) acc :=
    (den_top _ _ _).trans (congrArg (fun u => topS u acc) (den_dfT o r acc tok tl))
  refine ⟨hout, ⟨hd_code W _ _ hout, vb_hd W (dfT o) accT (envS r acc tok tl) (vb_df W o r acc tok tl hdf) hacc, ?_⟩,
    vb_tl W accT (envS r acc tok tl) hacc⟩
  refine vb_ren W op (lift V W3) (Env.cons (den (hdT (dfT o) accT) (envS r acc tok tl)) r) _
    (agree_lift V W3 r _ (agW r acc tok tl) _) ?_
  exact Eq.mpr (congrArg (fun u => VB W op (Env.cons u r)) e1) hop

/-- **the nil branch.** -/
theorem vb_c5 (hout : (cV (vc (.list V) (den (c5 o) (envS r acc tok tl)))).length <= W) (hacc : (cV (vc (.list V) acc)).length <= W)
    (hop : VB W o.opNil r) : VB W (c5 o) (envS r acc tok tl) :=
  ⟨hout, vb_ren W o.opNil W3 r _ (agW r acc tok tl) hop, hacc⟩

/-- **the MOD gate branch.** -/
theorem vb_c4 (hout : (cV (vc (.list V) (den (c4 o) (envS r acc tok tl)))).length <= W) (hacc : (cV (vc (.list V) acc)).length <= W)
    (htok : (cV (vc TokT tok)).length <= W) (hdf : VB W o.opDflt r)
    (hop : VB W o.opMod (Env.cons (topS (den o.opDflt r) acc) (Env.cons (t := .nat) tok.2 r))) : VB W (c4 o) (envS r acc tok tl) := by
  have e1 : den (hdT (ren (dfT o) (wk1 .nat)) (.var (.s .z))) (Env.cons (t := .nat) tok.2 (envS r acc tok tl)) =
      topS (den o.opDflt r) acc :=
    (den_top _ _ _).trans (congrArg (fun u => topS u acc)
      ((den_ren (dfT o) (wk1 .nat) (envS r acc tok tl) _ (fun _ _ => rfl)).trans (den_dfT o r acc tok tl)))
  have hh := hd_code W _ _ hout
  refine ⟨hout, ⟨hh, vb_arg W r acc tok tl htok, hh, vb_hd W (ren (dfT o) (wk1 .nat)) (.var (.s .z)) _
    (vb_ren W (dfT o) (wk1 .nat) (envS r acc tok tl) _ (agree_wk1 .nat _ tok.2) (vb_df W o r acc tok tl hdf)) hacc, ?_⟩,
    vb_tl W accT (envS r acc tok tl) hacc⟩
  refine vb_ren W o.opMod (lift V (lift .nat W3))
    (Env.cons (den (hdT (ren (dfT o) (wk1 .nat)) (.var (.s .z))) (Env.cons (t := .nat) tok.2 (envS r acc tok tl))) (Env.cons (t := .nat) tok.2 r)) _
    (agree_lift V _ _ _ (agree_lift .nat W3 r _ (agW r acc tok tl) tok.2) _) ?_
  exact Eq.mpr (congrArg (fun u => VB W o.opMod (Env.cons u (Env.cons (t := .nat) tok.2 r))) e1) hop

/-- **the cons branch.** -/
theorem vb_c6 (hout : (cV (vc (.list V) (den (c6 o) (envS r acc tok tl)))).length <= W) (hacc : (cV (vc (.list V) acc)).length <= W)
    (hdf : VB W o.opDflt r)
    (hop : VB W o.opCons (Env.cons (topS (den o.opDflt r) acc) (Env.cons (topS (den o.opDflt r) (restS acc)) r))) :
    VB W (c6 o) (envS r acc tok tl) := by
  have e1 : den (hdT (dfT o) (tlT accT)) (envS r acc tok tl) = topS (den o.opDflt r) (restS acc) :=
    (den_top _ _ _).trans (by rw [den_dfT, den_rest]; rfl)
  have e2 : forall u : Ty.D V, den (hdT (ren (dfT o) (wk1 V)) (.var (.s .z))) (Env.cons u (envS r acc tok tl)) =
      topS (den o.opDflt r) acc := fun u =>
    (den_top _ _ _).trans (congrArg (fun w => topS w acc)
      ((den_ren (dfT o) (wk1 V) (envS r acc tok tl) _ (fun _ _ => rfl)).trans (den_dfT o r acc tok tl)))
  have hh := hd_code W _ _ hout
  have ht1 := vb_tl W accT (envS r acc tok tl) hacc
  refine ⟨hout, ⟨hh, vb_hd W (dfT o) (tlT accT) (envS r acc tok tl) (vb_df W o r acc tok tl hdf) ht1, hh,
    vb_hd W (ren (dfT o) (wk1 V)) (.var (.s .z)) _
      (vb_ren W (dfT o) (wk1 V) (envS r acc tok tl) _ (agree_wk1 V _ _) (vb_df W o r acc tok tl hdf)) hacc, ?_⟩,
    vb_tl W (tlT accT) (envS r acc tok tl) ht1⟩
  refine vb_ren W o.opCons (lift V (lift V W3))
    (Env.cons (den (hdT (ren (dfT o) (wk1 V)) (.var (.s .z))) (Env.cons (den (hdT (dfT o) (tlT accT)) (envS r acc tok tl)) (envS r acc tok tl)))
      (Env.cons (den (hdT (dfT o) (tlT accT)) (envS r acc tok tl)) r)) _
    (agree_lift V _ _ _ (agree_lift V W3 r _ (agW r acc tok tl) _) _) ?_
  exact Eq.mpr (congrArg (fun u => VB W o.opCons (Env.cons u (Env.cons (den (hdT (dfT o) (tlT accT)) (envS r acc tok tl)) r))) (e2 _))
    (Eq.mpr (congrArg (fun u => VB W o.opCons (Env.cons (topS (den o.opDflt r) acc) (Env.cons u r))) e1) hop)

end

end Found.Pnp3426

#print axioms Found.Pnp3426.vb_df
#print axioms Found.Pnp3426.vb_arg
#print axioms Found.Pnp3426.hd_code
#print axioms Found.Pnp3426.vb_c0
#print axioms Found.Pnp3426.vb_c1
#print axioms Found.Pnp3426.vb_c5
#print axioms Found.Pnp3426.vb_c4
#print axioms Found.Pnp3426.vb_c6
