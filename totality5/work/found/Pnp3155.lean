/-
  T330 piece 3155. found/Pnp3155 -- chain 3, step C3-7 s4 (TLA9f-16p, route R2): value bounds for the pair and tuple
  terms. The empty list has the shortest code (code_nil_le), a prefix never codes longer (code_app_l), an entry never
  codes longer than its list (code_mem), and a row of a bind codes no longer than the bind (code_bind_mem). So prodGT
  stays below W when its two lists do and the code of all pairs is at most W (vb_prodGT), and tupGT stays below W when
  its list and its length do and the tuple lists up to that length code at most W (vb_tupGT).
    * mem_app_l, mem_app_r, mem_bind, mem_map, code_nil_le, code_app_l, code_mem, code_bind_mem, vb_prodGT, vb_tupGT.
  CIC dependence: none.
-/
import found.Pnp3154
import found.Pnp3131
namespace Found.Pnp3155
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV NIL)
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2987 (ren wk1 agree_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3150 (mapGT bindGT prodGT tupGT tupB wN den_bindGT nrec_tup)
open Found.Pnp3154 (code_tail code_app_r vb_mapGT vb_bindGT)
open LibAccFqRounds (mapL bindL tupL prodL)

theorem mem_app_l {A : Type} {x : A} (l2 : List A) : forall {l1 : List A}, List.Mem x l1 -> List.Mem x (List.append l1 l2)
  | _ :: _, .head _ => .head _
  | y :: _, .tail _ h => .tail y (mem_app_l l2 h)

theorem mem_app_r {A : Type} {x : A} (l2 : List A) (h : List.Mem x l2) : forall l1 : List A, List.Mem x (List.append l1 l2)
  | [] => h
  | y :: l1 => .tail y (mem_app_r l2 h l1)

theorem mem_bind {A B : Type} (f : A -> List B) {y : B} {x : A} (hy : List.Mem y (f x)) :
    forall {l : List A}, List.Mem x l -> List.Mem y (bindL f l)
  | _ :: l, .head _ => mem_app_l (bindL f l) hy
  | z :: _, .tail _ h => mem_app_r _ (mem_bind f hy h) (f z)

theorem mem_map {A B : Type} (f : A -> B) {x : A} : forall {l : List A}, List.Mem x l -> List.Mem (f x) (mapL f l)
  | _ :: _, .head _ => .head _
  | y :: _, .tail _ h => .tail (f y) (mem_map f h)

theorem code_nil_le (t : Ty) : forall l : List (Ty.D t), (cV (vc (.list t) ([] : List (Ty.D t)))).length <= (cV (vc (.list t) l)).length
  | [] => Nat.le_refl _
  | x :: l => by
    show (enc [] []).length <= (enc (cV (vc t x)) (cV (vcL (vc t) l))).length
    rw [enc_len, enc_len]
    exact Nat.le_trans (Nat.le_add_right 2 _) (Nat.add_le_add_right (Nat.le_add_left 2 _) _)

theorem code_app_l (t : Ty) (l2 : List (Ty.D t)) : forall l1 : List (Ty.D t),
    (cV (vc (.list t) l1)).length <= (cV (vc (.list t) (List.append l1 l2))).length
  | [] => code_nil_le t l2
  | x :: l1 => by
    show (enc (cV (vc t x)) (cV (vcL (vc t) l1))).length <= (enc (cV (vc t x)) (cV (vcL (vc t) (List.append l1 l2)))).length
    rw [enc_len, enc_len]
    exact Nat.add_le_add_left (code_app_l t l2 l1) _

theorem code_mem (t : Ty) {x : Ty.D t} : forall {l : List (Ty.D t)}, List.Mem x l ->
    (cV (vc t x)).length <= (cV (vc (.list t) l)).length
  | _ :: l, .head _ => Found.Pnp3131.le_enc (cV (vc t x)) (cV (vcL (vc t) l))
  | y :: _, .tail _ h => Nat.le_trans (code_mem t h) (code_tail t y _)

theorem code_bind_mem {A : Type} (t : Ty) (f : A -> List (Ty.D t)) {x : A} : forall {l : List A}, List.Mem x l ->
    (cV (vc (.list t) (f x))).length <= (cV (vc (.list t) (bindL f l))).length
  | _ :: l, .head _ => code_app_l t (bindL f l) (f x)
  | y :: _, .tail _ h => Nat.le_trans (code_bind_mem t f h) (code_app_r t _ (f y))

variable {G : List Ty}

/-- **value bound of the pair term.** -/
theorem vb_prodGT {a b : Ty} (W : Nat) (xs : Tm G (.list a)) (ys : Tm G (.list b)) (r : Env G)
    (hx : VB W xs r) (hy : VB W ys r) (hP : (cV (vc (.list (.prod a b)) (prodL (den xs r) (den ys r)))).length <= W) :
    VB W (prodGT xs ys) r := by
  have hn : (cV (vc (.list (.prod a b)) ([] : List (Ty.D (.prod a b))))).length <= W :=
    Nat.le_trans (code_nil_le _ _) hP
  have hpair : forall x y, List.Mem x (den xs r) -> List.Mem y (den ys r) ->
      (cV (vc (.prod a b) (show Ty.D (.prod a b) from (x, y)))).length <= W := fun x y hx' hy' =>
    Nat.le_trans (code_mem _ (mem_bind (fun x => mapL (fun y => (x, y)) (den ys r)) (mem_map (fun y => (x, y)) hy') hx')) hP
  refine vb_bindGT W _ r xs hx hn (fun x hx' => ?_) ?_
  · refine vb_mapGT W _ (Env.cons x r) _ (vb_ren W ys (wk1 a) r _ (agree_wk1 a r x) hy) hn (fun y hy' => ?_) ?_
    · have hy2 : List.Mem y (den ys r) := (Found.Pnp2987.den_wk1 a ys r x) ▸ hy'
      have e := hpair x y hx' hy2
      refine ⟨e, ?_, ?_⟩
      · exact Nat.le_trans (Found.Pnp3131.le_enc (cV (vc a x)) (cV (vc b y))) e
      · exact Nat.le_trans (Found.Pnp242.len_enc (cV (vc a x)) (cV (vc b y))) e
    · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (Ty.D b) =>
          (cV (vc (.list (.prod a b)) (mapL (fun y => (show Ty.D (.prod a b) from (x, y))) s))).length) (Found.Pnp2987.den_wk1 a ys r x)))
        (Nat.le_trans (code_bind_mem _ (fun x => mapL (fun y => (show Ty.D (.prod a b) from (x, y))) (den ys r)) hx') hP)
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (Ty.D (.prod a b)) => (cV (vc (.list (.prod a b)) s)).length)
      ((den_bindGT _ _ _).symm.trans (Found.Pnp3150.den_prodGT xs ys r)))) hP

/-- **value bound of the tuple term.** -/
theorem vb_tupGT {t : Ty} (W : Nat) (L : Tm G (.list t)) (n : Tm G .nat) (r : Env G) (hL : VB W L r) (hn : VB W n r)
    (hT : forall j : Nat, Nat.le j (den n r) -> (cV (vc (.list (.list t)) (tupL (den L r) j))).length <= W) :
    VB W (tupGT L n) r := by
  have h0 := hT 0 (Nat.zero_le _)
  refine ⟨Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (List (Ty.D t)) => (cV (vc (.list (.list t)) s)).length)
    (Found.Pnp3150.den_tupGT L n r))) (hT (den n r) (Nat.le_refl _)), hn, ⟨h0, Nat.le_trans (code_mem _ (List.Mem.head [])) h0, Nat.le_trans (code_nil_le _ _) h0⟩,
    fun j hj => ?_⟩
  have hj1 : j + 1 <= den n r := hj
  have hTj : (cV (vc (.list (.list t)) (tupL (den L r) j))).length <= W := hT j (Nat.le_trans (Nat.le_succ j) hj1)
  have hT1 := hT (j + 1) hj1
  have eacc := nrec_tup L r j
  have hacc : (cV (vc (.list (.list t)) (nrec ([[]] : Ty.D (.list (.list t)))
      (fun i acc => den (tupB L) (Env.cons (t := .list (.list t)) acc (Env.cons (t := .nat) i r))) j))).length <= W :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (List (Ty.D t)) => (cV (vc (.list (.list t)) s)).length) eacc)) hTj
  have hmem : forall x τ, List.Mem x (den L r) -> List.Mem τ (tupL (den L r) j) ->
      (cV (vc (.list t) (x :: τ))).length <= W := fun x τ hx hτ =>
    Nat.le_trans (code_mem _ (mem_bind (fun a => mapL (fun τ => a :: τ) (tupL (den L r) j)) (mem_map (fun τ => x :: τ) hτ) hx)) hT1
  refine vb_bindGT W _ _ (wN L) ?_ (Nat.le_trans (code_nil_le _ _) hT1) (fun x hx => ?_) ?_
  · exact vb_ren W _ (wk1 (.list (.list t))) _ _ (agree_wk1 _ _ _) (vb_ren W L (wk1 .nat) r _ (agree_wk1 .nat r j) hL)
  · have hx2 : List.Mem x (den L r) := (Found.Pnp3150.den_wN (a := .list (.list t)) L r j _) ▸ hx
    refine vb_mapGT W _ _ (.var (.s .z)) hacc (Nat.le_trans (code_nil_le _ _) hT1) (fun τ hτ => ?_) ?_
    · have hτ2 : List.Mem τ (tupL (den L r) j) := eacc ▸ hτ
      have e := hmem x τ hx2 hτ2
      exact ⟨e, Nat.le_trans (Found.Pnp3131.le_enc (cV (vc t x)) (cV (vcL (vc t) τ))) e, Nat.le_trans (code_tail t x τ) e⟩
    · refine Nat.le_trans (Nat.le_of_eq (congrArg (fun s : Ty.D (.list (.list t)) =>
        (cV (vc (.list (.list t)) (mapL (fun τ : Ty.D (.list t) => (show Ty.D (.list t) from x :: τ)) s))).length) eacc)) ?_
      exact Nat.le_trans (code_bind_mem (.list t) (fun a : Ty.D t => mapL (fun τ : List (Ty.D t) => (show Ty.D (.list t) from a :: τ))
        (tupL (den L r) j)) hx2) hT1
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun s : List (List (Ty.D t)) => (cV (vc (.list (.list t)) s)).length)
      ((den_bindGT _ _ _).symm.trans (nrec_tup L r (j + 1))))) hT1

end Found.Pnp3155

#print axioms Found.Pnp3155.mem_app_l
#print axioms Found.Pnp3155.mem_app_r
#print axioms Found.Pnp3155.mem_bind
#print axioms Found.Pnp3155.mem_map
#print axioms Found.Pnp3155.code_nil_le
#print axioms Found.Pnp3155.code_app_l
#print axioms Found.Pnp3155.code_mem
#print axioms Found.Pnp3155.code_bind_mem
#print axioms Found.Pnp3155.vb_prodGT
#print axioms Found.Pnp3155.vb_tupGT
