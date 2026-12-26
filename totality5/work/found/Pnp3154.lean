/-
  T330 piece 3154. found/Pnp3154 -- chain 3, step C3-7 s4 (TLA9f-16o, route R2): value bounds for the list tools.
  The code of a list's tail is at most the code of the list (code_tail), so a suffix of a list never codes longer
  (code_app_r). If the list term and every body instance stay below W (VB, Pnp3001) and the code of the whole result is
  at most W, then mapGT and bindGT (Pnp3150) stay below W (vb_mapGT, vb_bindGT): every intermediate accumulator of the
  list recursion is a suffix of the result.
    * code_tail, code_app_r, lrecM, lrecB, lrec_vbM, vb_mapGT, lrec_vbB, vb_bindGT.
  CIC dependence: none.
-/
import found.Pnp3150
import found.Pnp3011
import found.Pnp3003
namespace Found.Pnp3154
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp2987 (Agree ren lrec_congr den_ren)
open Found.Pnp2989 (appT den_app)
open Found.Pnp3001 (VB)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3003 (vb_app)
open Found.Pnp3150 (rh agree_rh mapGT den_mapGT bindGT den_bindGT)
open LibAccFqRounds (mapL bindL)

variable {G : List Ty}

theorem code_tail (t : Ty) (x : Ty.D t) (l : List (Ty.D t)) :
    (cV (vc (.list t) l)).length <= (cV (vc (.list t) (x :: l))).length :=
  Found.Pnp242.len_enc (cV (vc t x)) (cV (vcL (vc t) l))

theorem code_app_r (t : Ty) (l2 : List (Ty.D t)) : forall l1 : List (Ty.D t),
    (cV (vc (.list t) l2)).length <= (cV (vc (.list t) (List.append l1 l2))).length
  | [] => Nat.le_refl _
  | x :: l1 => Nat.le_trans (code_app_r t l2 l1) (code_tail t x (List.append l1 l2))

section
variable {a b : Ty} (W : Nat) (f : Tm (a :: G) b) (r : Env G)

theorem lrecM : forall tl : List (Ty.D a),
    lrec ([] : Ty.D (.list b)) (fun x tl acc => den (ren f rh)
      (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r))) :: acc) tl =
      mapL (fun x => den f (Env.cons x r)) tl := fun tl =>
  (lrec_congr (A := List (Ty.D b)) (B := Ty.D a) [] _ (fun x _ acc => den f (Env.cons x r) :: acc)
    (fun x tl acc => congrArg (fun s => s :: acc) (den_ren f rh _ _ (agree_rh (b := .list b) r x acc tl))) tl).trans
    (Found.Pnp3150.lrec_map _ tl)

theorem lrec_vbM : forall L : List (Ty.D a), (forall x, List.Mem x L -> VB W f (Env.cons x r)) ->
    (cV (vc (.list b) (mapL (fun x => den f (Env.cons x r)) L))).length <= W ->
    lrec True (fun x tl q => q /\ VB W (Tm.cons (ren f rh) (.var .z))
      (Env.cons (t := .list b) (lrec ([] : Ty.D (.list b)) (fun x tl acc => den (ren f rh)
        (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r))) :: acc) tl)
        (Env.cons (t := a) x (Env.cons (t := .list a) tl r)))) L
  | [], _, _ => True.intro
  | x :: L, hf, hc => by
    have hc' : (cV (vc (.list b) (mapL (fun x => den f (Env.cons x r)) L))).length <= W :=
      Nat.le_trans (code_tail b _ _) hc
    refine ⟨lrec_vbM L (fun y hy => hf y (List.Mem.tail x hy)) hc', ?_, ?_, ?_⟩
    · show (cV (vc (.list b) (den (ren f rh) _ :: lrec ([] : Ty.D (.list b)) _ L))).length <= W
      exact Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (Ty.D b) => (cV (vc (.list b) s)).length)
        (congr (congrArg List.cons (den_ren f rh _ _ (agree_rh (b := .list b) r x _ L))) (lrecM f r L)))) hc
    · exact vb_ren W f rh _ _ (agree_rh (b := .list b) r x _ L) (hf x (List.Mem.head L))
    · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (Ty.D b) => (cV (vc (.list b) s)).length)
        (lrecM f r L))) hc'

/-- **value bound of the map term.** -/
theorem vb_mapGT (l : Tm G (.list a)) (hl : VB W l r) (hn : (cV (vc (.list b) ([] : Ty.D (.list b)))).length <= W)
    (hf : forall x, List.Mem x (den l r) -> VB W f (Env.cons x r))
    (hc : (cV (vc (.list b) (mapL (fun x => den f (Env.cons x r)) (den l r)))).length <= W) :
    VB W (mapGT f l) r := by
  refine ⟨?_, hl, hn, lrec_vbM W f r (den l r) hf hc⟩
  show (cV (vc (.list b) (den (mapGT f l) r))).length <= W
  rw [den_mapGT]
  exact hc

end

section
variable {a b : Ty} (W : Nat) (f : Tm (a :: G) (.list b)) (r : Env G)

theorem lrecB : forall tl : List (Ty.D a),
    lrec ([] : Ty.D (.list b)) (fun x tl acc => den (appT (ren f rh) (.var .z))
      (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r)))) tl =
      bindL (fun x => den f (Env.cons x r)) tl := fun tl =>
  (lrec_congr (A := List (Ty.D b)) (B := Ty.D a) [] _ (fun x _ acc => List.append (den f (Env.cons x r)) acc)
    (fun x tl acc => (den_app _ _ _).trans (congrArg (fun s => List.append s acc) (den_ren f rh _ _ (agree_rh (b := .list b) r x acc tl)))) tl).trans
    (Found.Pnp3150.lrec_bind _ tl)

theorem lrec_vbB : forall L : List (Ty.D a), (forall x, List.Mem x L -> VB W f (Env.cons x r)) ->
    (cV (vc (.list b) (bindL (fun x => den f (Env.cons x r)) L))).length <= W ->
    lrec True (fun x tl q => q /\ VB W (appT (ren f rh) (.var .z))
      (Env.cons (t := .list b) (lrec ([] : Ty.D (.list b)) (fun x tl acc => den (appT (ren f rh) (.var .z))
        (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r)))) tl)
        (Env.cons (t := a) x (Env.cons (t := .list a) tl r)))) L
  | [], _, _ => True.intro
  | x :: L, hf, hc => by
    have hc' : (cV (vc (.list b) (bindL (fun x => den f (Env.cons x r)) L))).length <= W :=
      Nat.le_trans (code_app_r b _ _) hc
    refine ⟨lrec_vbB L (fun y hy => hf y (List.Mem.tail x hy)) hc', ?_⟩
    have hv : (cV (vc (.list b) (lrec ([] : Ty.D (.list b)) (fun x tl acc => den (appT (ren f rh) (.var .z))
        (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r)))) L))).length <= W :=
      Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (Ty.D b) => (cV (vc (.list b) s)).length) (lrecB f r L))) hc'
    refine vb_app W _ _ _ (vb_ren W f rh _ _ (agree_rh (b := .list b) r x _ L) (hf x (List.Mem.head L))) hv ?_
    exact Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (Ty.D b) => (cV (vc (.list b) s)).length)
      (congr (congrArg List.append (den_ren f rh _ _ (agree_rh (b := .list b) r x _ L))) (lrecB f r L)))) hc

/-- **value bound of the bind term.** -/
theorem vb_bindGT (l : Tm G (.list a)) (hl : VB W l r) (hn : (cV (vc (.list b) ([] : Ty.D (.list b)))).length <= W)
    (hf : forall x, List.Mem x (den l r) -> VB W f (Env.cons x r))
    (hc : (cV (vc (.list b) (bindL (fun x => den f (Env.cons x r)) (den l r)))).length <= W) :
    VB W (bindGT f l) r := by
  refine ⟨?_, hl, hn, lrec_vbB W f r (den l r) hf hc⟩
  show (cV (vc (.list b) (den (bindGT f l) r))).length <= W
  rw [den_bindGT]
  exact hc

end

end Found.Pnp3154

#print axioms Found.Pnp3154.code_tail
#print axioms Found.Pnp3154.code_app_r
#print axioms Found.Pnp3154.lrecM
#print axioms Found.Pnp3154.lrec_vbM
#print axioms Found.Pnp3154.vb_mapGT
#print axioms Found.Pnp3154.lrecB
#print axioms Found.Pnp3154.lrec_vbB
#print axioms Found.Pnp3154.vb_bindGT
