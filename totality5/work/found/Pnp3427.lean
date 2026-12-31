/-
  T330 piece 3427. found/Pnp3427 -- chain 3, step 18t-11h-20x(c3a): the constant operations and the capped stack.
  The variable, nil and default operations of the slot compiler are constant terms, so each has value bound W as soon
  as its value codes in at most W bits (vb_opVar, vb_opNil, vb_opDflt). On a stack whose entries are all within the
  caps CapV, the top entry (the default value when the stack is empty) is within the caps (top_cap), and so are the
  entries of the rest (rest_mem). A list of at most Ls entries of code length at most c under a new head of code length
  at most c codes in at most (Ls + 1)(2c + 2) + 2 bits (out_code). The variable and MOD branches of the dispatch term
  are evaluated at any token (den_c0g, den_c4g).
    * vb_opVar, vb_opNil, vb_opDflt, top_cap, rest_mem, out_code, den_c0g, den_c4g.
  CIC dependence: none.
-/
import found.Pnp3426
import found.Pnp3423
import found.Pnp3399
namespace Found.Pnp3427
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 lift agree_lift)
open Found.Pnp2989 (hdT tlT)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (topS restS)
open Found.Pnp3025 (TokT Ops cS c0 c4 accT argT dfT W3 envS agW den_dfT den_top den_rest alOf)
open Found.Pnp3332 (WR SR)
open Found.Pnp3334 (wrTy srTy)
open Found.Pnp3336 (crTy encC crOps)
open Found.Pnp3402 (CapV)
open Found.Pnp3404 (cl cr memc)

variable {G : List Ty}

section
variable (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)

/-- **the variable operation is a constant term.** -/
theorem vb_opVar (W : Nat) (i : Ty.D .nat)
    (hout : (cV (vc crTy (den (crOps R psL tab).opVar (Env.cons (t := .nat) i r)))).length <= W) :
    VB W (crOps R psL tab).opVar (Env.cons (t := .nat) i r) := by
  have hA := Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (crOps R psL tab).opVar (Env.cons (t := .nat) i r))) hout
  have hB := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (crOps R psL tab).opVar (Env.cons (t := .nat) i r))) hout
  have hC := Nat.le_trans (cl (a := .list wrTy) (b := .nat) (den (crOps R psL tab).opVar (Env.cons (t := .nat) i r)).2) hB
  have hz := Nat.le_trans (cr (a := .list wrTy) (b := .nat) (den (crOps R psL tab).opVar (Env.cons (t := .nat) i r)).2) hB
  have hP : (cV (vc wrTy ((i, false), false))).length <= W :=
    Nat.le_trans (memc (t := wrTy) ((i, false), false) [((i, false), false)] (List.Mem.head _)) hC
  have hI := Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) ((i, false), false)) hP
  have hf2 := Nat.le_trans (cr (a := .prod .nat .bool) (b := .bool) ((i, false), false)) hP
  have hi := Nat.le_trans (cl (a := .nat) (b := .bool) (i, false)) hI
  have hf1 := Nat.le_trans (cr (a := .nat) (b := .bool) (i, false)) hI
  have hn : (cV (vc (.list wrTy) ([] : List WR))).length <= W :=
    Nat.le_trans (Found.Pnp3154.code_tail wrTy ((i, false), false) []) hC
  exact ⟨hout, hA, hB, ⟨hC, ⟨hP, ⟨hI, hi, hf1⟩, hf2⟩, hn⟩, hz⟩

/-- **the nil operation is a constant term.** -/
theorem vb_opNil (W : Nat) (hout : (cV (vc crTy (den (crOps R psL tab).opNil r))).length <= W) : VB W (crOps R psL tab).opNil r := by
  have hB := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (crOps R psL tab).opNil r)) hout
  exact ⟨hout, Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (crOps R psL tab).opNil r)) hout, hB,
    Nat.le_trans (cl (a := .list wrTy) (b := .nat) (den (crOps R psL tab).opNil r).2) hB,
    Nat.le_trans (cr (a := .list wrTy) (b := .nat) (den (crOps R psL tab).opNil r).2) hB⟩

/-- **the default value is a constant term.** -/
theorem vb_opDflt (W : Nat) (hout : (cV (vc crTy (den (crOps R psL tab).opDflt r))).length <= W) : VB W (crOps R psL tab).opDflt r := by
  have hB := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (crOps R psL tab).opDflt r)) hout
  exact ⟨hout, Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) (den (crOps R psL tab).opDflt r)) hout, hB,
    Nat.le_trans (cl (a := .list wrTy) (b := .nat) (den (crOps R psL tab).opDflt r).2) hB,
    Nat.le_trans (cr (a := .list wrTy) (b := .nat) (den (crOps R psL tab).opDflt r).2) hB⟩

/-- **the top of a capped stack is within the caps.** -/
theorem top_cap (T G1 B K Sc Kw D : Nat) : forall acc : List (Ty.D crTy),
    (forall v, List.Mem v acc -> CapV T G1 B K Sc Kw D v) -> CapV T G1 B K Sc Kw D (topS (den (crOps R psL tab).opDflt r) acc)
  | [], _ => Found.Pnp3423.dflt_cap T G1 B K Sc Kw D R psL tab r
  | v :: _, h => h v (List.Mem.head _)

end

/-- an entry of the rest is an entry of the stack. -/
theorem rest_mem {A : Type} (v : A) : forall acc : List A, List.Mem v (restS acc) -> List.Mem v acc
  | [], h => h
  | _ :: _, h => List.Mem.tail _ h

theorem rest_len {A : Type} : forall acc : List A, (restS acc).length <= acc.length
  | [] => Nat.le_refl _
  | _ :: l => Nat.le_succ l.length

/-- **the code of a new head over a list of bounded entries.** -/
theorem out_code (t : Ty) (c Ls : Nat) (x : Ty.D t) (l : List (Ty.D t)) (hx : (cV (vc t x)).length <= c)
    (hl : forall a, List.Mem a l -> (cV (vc t a)).length <= c) (hlen : l.length <= Ls) :
    (cV (vc (.list t) (x :: l))).length <= (Ls + 1) * (2 * c + 2) + 2 := by
  show (cV (vcL (vc t) (x :: l))).length <= _
  refine Nat.le_trans (Found.Pnp3090.vcL_le (vc t) c (x :: l) (fun a ha => ?_))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hlen)) 2)
  cases ha with
  | head => exact hx
  | tail _ h' => exact hl a h'

variable {V : Type} {Vt : Ty}

/-- the variable branch at any token. -/
theorem den_c0g (o : Ops G Vt) (r : Env G) (acc : List (Ty.D Vt)) (tok : Nat × Nat) (tl : List (Nat × Nat)) :
    den (c0 o) (envS r acc tok tl) = den o.opVar (Env.cons (t := .nat) tok.2 r) :: acc := by
  show den (ren o.opVar (lift .nat W3)) (.cons tok.2 (envS r acc tok tl)) :: acc = den o.opVar (.cons tok.2 r) :: acc
  rw [den_ren o.opVar (lift .nat W3) (.cons tok.2 r) _ (agree_lift .nat W3 r _ (agW r acc tok tl) tok.2)]

/-- the MOD branch at any token. -/
theorem den_c4g (o : Ops G Vt) (r : Env G) (acc : List (Ty.D Vt)) (tok : Nat × Nat) (tl : List (Nat × Nat)) :
    den (c4 o) (envS r acc tok tl) =
      den o.opMod (Env.cons (topS (den o.opDflt r) acc) (Env.cons (t := .nat) tok.2 r)) :: restS acc := by
  have e1 : den (hdT (ren (dfT o) (wk1 .nat)) (.var (.s .z))) (.cons tok.2 (envS r acc tok tl)) =
      topS (den o.opDflt r) acc :=
    (den_top _ _ _).trans (congrArg (fun u => topS u acc)
      ((den_ren (dfT o) (wk1 .nat) (envS r acc tok tl) _ (fun _ _ => rfl)).trans (den_dfT o r acc tok tl)))
  show den (ren o.opMod (lift Vt (lift .nat W3)))
      (.cons (den (hdT (ren (dfT o) (wk1 .nat)) (.var (.s .z))) (.cons tok.2 (envS r acc tok tl)))
        (.cons tok.2 (envS r acc tok tl))) :: den (tlT accT) (envS r acc tok tl) = _
  rw [e1, den_rest, den_ren o.opMod (lift Vt (lift .nat W3)) (.cons (topS (den o.opDflt r) acc) (.cons tok.2 r)) _
    (agree_lift Vt _ _ _ (agree_lift .nat W3 r _ (agW r acc tok tl) tok.2) _)]
  rfl

end Found.Pnp3427

#print axioms Found.Pnp3427.vb_opVar
#print axioms Found.Pnp3427.vb_opNil
#print axioms Found.Pnp3427.vb_opDflt
#print axioms Found.Pnp3427.top_cap
#print axioms Found.Pnp3427.rest_mem
#print axioms Found.Pnp3427.rest_len
#print axioms Found.Pnp3427.out_code
#print axioms Found.Pnp3427.den_c0g
#print axioms Found.Pnp3427.den_c4g
