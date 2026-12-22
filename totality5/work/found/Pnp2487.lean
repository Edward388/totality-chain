/-
  T330 piece 2487. found/Pnp2487 -- W37 tool (z), step 6: bottom AND / OR gates of literals under a pair restriction.
  Walls avoided: W46 (exact), bottom layer of W43 (fan-in of the gate is arbitrary).
  A literal (s, j, e) reads bit e of pair j (variable vr j e = 2j + e) and is true when that bit equals s. For a list of
  literals, Tl reads the pairs, and Aand / Aor say which fixings of a pair kill no literal (AND) or make no literal
  true (OR). Then for a restriction rs, with x = tv y o tau rs:
    * every read pair allows at most 2 of its 4 fixings (cnt_and, cnt_or4);
    * the restricted gate depends only on the new variables Vl of the alive pairs it reads, |Vl| = 2 * atN (dep_and,
      dep_or, len_Vl);
    * if the gate is dead (nd = false) it is constant: AND false, OR true (dead_and, dead_or).
    * Lt, vr, lv, andL, orL, allP, anyP, Tl, fx, Aand, Aor, atR, alB, Vl, vr_succ, tau_some, tau_none, mem_app_l,
      mem_app_r, mem_map, mem_Vl, len_Vl, nd_false, lv_some, lv_none, lv_dep, any_mem, tl_mem, dep_and, dep_or, all_false,
      and_false_of, or_true_of, dead_and, dead_or, cnt4_mono, any_ex, all_mem, cnt_and, cnt_or4.
  CIC dependence: none.
-/
import found.Pnp2486
import found.Pnp2484
import lib.Semi
namespace Found.Pnp2487
set_option autoImplicit false
open Found.Pnp2475 (dbl)
open Found.Pnp2478 (tv)
open Found.Pnp2482 (tau sh2 tv_sh2)
open Found.Pnp2483 (RR)
open Found.Pnp2485 (cnt4 shT shA nd atN)
open Found.Pnp2468 (shx)
open LibAccMcsp (Mem mapB)

abbrev Lt := Prod Bool (Prod Nat Bool)

def vr (j : Nat) (e : Bool) : Nat := dbl j + cond e 1 0

def lv (x : Nat -> Bool) (l : Lt) : Bool := cond l.1 (x (vr l.2.1 l.2.2)) (!(x (vr l.2.1 l.2.2)))

def andL (x : Nat -> Bool) : List Lt -> Bool
  | [] => true
  | l :: L => lv x l && andL x L

def orL (x : Nat -> Bool) : List Lt -> Bool
  | [] => false
  | l :: L => lv x l || orL x L

def allP (f : Lt -> Bool) : List Lt -> Bool
  | [] => true
  | l :: L => f l && allP f L

def anyP (f : Lt -> Bool) : List Lt -> Bool
  | [] => false
  | l :: L => f l || anyP f L

def Tl (L : List Lt) (j : Nat) : Bool := anyP (fun l => Nat.beq l.2.1 j) L

def fx (p : Prod Bool Bool) (e : Bool) : Bool := cond e p.2 p.1

def Aand (L : List Lt) (j : Nat) (p : Prod Bool Bool) : Bool :=
  allP (fun l => !(Nat.beq l.2.1 j) || (fx p l.2.2 == l.1)) L

def Aor (L : List Lt) (j : Nat) (p : Prod Bool Bool) : Bool :=
  allP (fun l => !(Nat.beq l.2.1 j) || !(fx p l.2.2 == l.1)) L

def atR : RR -> Nat -> Option (Prod Bool Bool)
  | [], _ => some (false, false)
  | o :: _, 0 => o
  | _ :: rs, j + 1 => atR rs j

def alB : RR -> Nat -> Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | none :: rs, j + 1 => alB rs j + 1
  | some _ :: rs, j + 1 => alB rs j

def Vl : (Nat -> Bool) -> RR -> List Nat
  | _, [] => []
  | T, none :: rs => cond (T 0) [0, 1] [] ++ mapB (fun k => k + 2) (Vl (shT T) rs)
  | T, some _ :: rs => Vl (shT T) rs

theorem vr_succ (j : Nat) (e : Bool) : vr (j + 1) e = vr j e + 2 := by cases e <;> rfl

theorem tau_some : forall (rs : RR) (j : Nat) (e : Bool) (p : Prod Bool Bool), atR rs j = some p ->
    tau rs (vr j e) = Sum.inl (fx p e)
  | [], _, e, p, h => by
    have hp : p = (false, false) := (Option.some.inj h).symm
    rw [hp]; cases e <;> rfl
  | none :: _, 0, _, _, h => by cases h
  | none :: rs, j + 1, e, p, h => by
    rw [vr_succ]
    show sh2 (tau rs (vr j e)) = _
    rw [tau_some rs j e p h]; rfl
  | some q :: _, 0, e, p, h => by
    have hp : q = p := Option.some.inj h
    rw [← hp]; cases e <;> rfl
  | some _ :: rs, j + 1, e, p, h => by
    rw [vr_succ]
    exact tau_some rs j e p h

theorem tau_none : forall (rs : RR) (j : Nat) (e : Bool), atR rs j = none ->
    tau rs (vr j e) = Sum.inr (vr (alB rs j) e)
  | [], _, _, h => by cases h
  | none :: _, 0, e, _ => by cases e <;> rfl
  | none :: rs, j + 1, e, h => by
    rw [vr_succ]
    show sh2 (tau rs (vr j e)) = Sum.inr (vr (alB rs j + 1) e)
    rw [tau_none rs j e h, vr_succ]; rfl
  | some _ :: _, 0, _, h => by cases h
  | some _ :: rs, j + 1, e, h => by
    rw [vr_succ]
    exact tau_none rs j e h

theorem mem_app_l {α : Type} (x : α) : forall a b : List α, Mem x a -> Mem x (a ++ b)
  | [], _, h => nomatch h
  | _ :: a, b, h => match h with
    | Or.inl e => Or.inl e
    | Or.inr h' => Or.inr (mem_app_l x a b h')

theorem mem_app_r {α : Type} (x : α) : forall a b : List α, Mem x b -> Mem x (a ++ b)
  | [], _, h => h
  | _ :: a, b, h => Or.inr (mem_app_r x a b h)

theorem mem_map {α β : Type} (g : α -> β) (x : α) : forall L : List α, Mem x L -> Mem (g x) (mapB g L)
  | [], h => nomatch h
  | _ :: L, h => match h with
    | Or.inl e => Or.inl (by rw [e])
    | Or.inr h' => Or.inr (mem_map g x L h')

theorem mem_Vl : forall (rs : RR) (T : Nat -> Bool) (j : Nat) (e : Bool), atR rs j = none -> T j = true ->
    Mem (vr (alB rs j) e) (Vl T rs)
  | [], _, _, _, h, _ => by cases h
  | none :: rs, T, 0, e, _, hT => by
    show Mem (vr 0 e) (cond (T 0) [0, 1] [] ++ mapB (fun k => k + 2) (Vl (shT T) rs))
    rw [hT]
    apply mem_app_l
    cases e
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | none :: rs, T, j + 1, e, h, hT => by
    show Mem (vr (alB rs j + 1) e) (cond (T 0) [0, 1] [] ++ mapB (fun k => k + 2) (Vl (shT T) rs))
    rw [vr_succ]
    exact mem_app_r _ _ _ (mem_map (fun k => k + 2) _ _ (mem_Vl rs (shT T) j e h hT))
  | some _ :: _, _, 0, _, h, _ => by cases h
  | some _ :: rs, T, j + 1, e, h, hT => mem_Vl rs (shT T) j e h hT

theorem len_Vl : forall (rs : RR) (T : Nat -> Bool), (Vl T rs).length = atN T rs + atN T rs
  | [], _ => rfl
  | none :: rs, T => by
    show (cond (T 0) [0, 1] [] ++ mapB (fun k => k + 2) (Vl (shT T) rs)).length =
      cond (T 0) 1 0 + atN (shT T) rs + (cond (T 0) 1 0 + atN (shT T) rs)
    rw [Found.Pnp2467.len_app, LibAccNechCount.len_map, len_Vl rs (shT T)]
    cases T 0
    · show 0 + _ = 0 + _ + (0 + _); generalize atN (shT T) rs = a; lib_nat
    · show 2 + _ = 1 + _ + (1 + _); generalize atN (shT T) rs = a; lib_nat
  | some _ :: rs, T => len_Vl rs (shT T)

theorem nd_false : forall (rs : RR) (A : Nat -> Prod Bool Bool -> Bool), nd A rs = false ->
    Exists fun j => Exists fun p => atR rs j = some p /\ A j p = false
  | [], _, h => Bool.noConfusion h
  | none :: rs, A, h => match nd_false rs (shA A) h with
    | ⟨j, p, h1, h2⟩ => ⟨j + 1, p, h1, h2⟩
  | some p :: rs, A, h => by
    have h' : (A 0 p && nd (shA A) rs) = false := h
    cases e : A 0 p with
    | false => exact ⟨0, p, rfl, e⟩
    | true =>
      rw [e] at h'
      match nd_false rs (shA A) h' with
      | ⟨j, q, h1, h2⟩ => exact ⟨j + 1, q, h1, h2⟩

/-- The restricted literal. -/
theorem lv_some (rs : RR) (y : Nat -> Bool) (l : Lt) (p : Prod Bool Bool) (h : atR rs l.2.1 = some p) :
    lv (fun i => tv y (tau rs i)) l = cond l.1 (fx p l.2.2) (!(fx p l.2.2)) := by
  show cond l.1 (tv y (tau rs (vr l.2.1 l.2.2))) (!(tv y (tau rs (vr l.2.1 l.2.2)))) = _
  rw [tau_some rs l.2.1 l.2.2 p h]; rfl

theorem lv_none (rs : RR) (y : Nat -> Bool) (l : Lt) (h : atR rs l.2.1 = none) :
    lv (fun i => tv y (tau rs i)) l = cond l.1 (y (vr (alB rs l.2.1) l.2.2)) (!(y (vr (alB rs l.2.1) l.2.2))) := by
  show cond l.1 (tv y (tau rs (vr l.2.1 l.2.2))) (!(tv y (tau rs (vr l.2.1 l.2.2)))) = _
  rw [tau_none rs l.2.1 l.2.2 h]; rfl

/-- **The restricted literal depends only on Vl.** -/
theorem lv_dep (rs : RR) (T : Nat -> Bool) (y y' : Nat -> Bool) (hy : forall k, Mem k (Vl T rs) -> y k = y' k)
    (l : Lt) (hT : T l.2.1 = true) : lv (fun i => tv y (tau rs i)) l = lv (fun i => tv y' (tau rs i)) l := by
  cases e : atR rs l.2.1 with
  | none => rw [lv_none rs y l e, lv_none rs y' l e, hy _ (mem_Vl rs T l.2.1 l.2.2 e hT)]
  | some p => rw [lv_some rs y l p e, lv_some rs y' l p e]

theorem any_mem (f : Lt -> Bool) (l : Lt) : forall L : List Lt, Mem l L -> f l = true -> anyP f L = true
  | [], h, _ => nomatch h
  | x :: L, h, hf => match h with
    | Or.inl e => by show (f x || anyP f L) = true; rw [← e, hf]; rfl
    | Or.inr h' => by show (f x || anyP f L) = true; rw [any_mem f l L h' hf]; cases f x <;> rfl

theorem beq_self' : forall a : Nat, Nat.beq a a = true := Found.Pnp2484.beq_self

theorem tl_mem (L : List Lt) (l : Lt) (h : Mem l L) : Tl L l.2.1 = true :=
  any_mem _ l L h (beq_self' l.2.1)

theorem dep_and (rs : RR) (L0 : List Lt) (y y' : Nat -> Bool) (hy : forall k, Mem k (Vl (Tl L0) rs) -> y k = y' k) :
    forall L : List Lt, (forall l, Mem l L -> Mem l L0) ->
      andL (fun i => tv y (tau rs i)) L = andL (fun i => tv y' (tau rs i)) L
  | [], _ => rfl
  | l :: L, h => by
    show (lv _ l && andL _ L) = (lv _ l && andL _ L)
    rw [lv_dep rs (Tl L0) y y' hy l (tl_mem L0 l (h l (Or.inl rfl))),
      dep_and rs L0 y y' hy L (fun l' hl => h l' (Or.inr hl))]

theorem dep_or (rs : RR) (L0 : List Lt) (y y' : Nat -> Bool) (hy : forall k, Mem k (Vl (Tl L0) rs) -> y k = y' k) :
    forall L : List Lt, (forall l, Mem l L -> Mem l L0) ->
      orL (fun i => tv y (tau rs i)) L = orL (fun i => tv y' (tau rs i)) L
  | [], _ => rfl
  | l :: L, h => by
    show (lv _ l || orL _ L) = (lv _ l || orL _ L)
    rw [lv_dep rs (Tl L0) y y' hy l (tl_mem L0 l (h l (Or.inl rfl))),
      dep_or rs L0 y y' hy L (fun l' hl => h l' (Or.inr hl))]

theorem all_false (f : Lt -> Bool) : forall L : List Lt, allP f L = false -> Exists fun l => Mem l L /\ f l = false
  | [], h => Bool.noConfusion h
  | x :: L, h => by
    cases e : f x with
    | false => exact ⟨x, Or.inl rfl, e⟩
    | true =>
      have h' : (f x && allP f L) = false := h
      rw [e] at h'
      match all_false f L h' with
      | ⟨l, hl, el⟩ => exact ⟨l, Or.inr hl, el⟩

theorem beq_eq' (a b : Nat) (h : Nat.beq a b = true) : a = b := Found.Pnp2484.beq_eq a b h

theorem and_false_of (x : Nat -> Bool) (l : Lt) (hl : lv x l = false) : forall L : List Lt, Mem l L -> andL x L = false
  | [], h => nomatch h
  | z :: L, h => match h with
    | Or.inl e => by show (lv x z && andL x L) = false; rw [← e, hl]; rfl
    | Or.inr h' => by show (lv x z && andL x L) = false; rw [and_false_of x l hl L h']; cases lv x z <;> rfl

theorem or_true_of (x : Nat -> Bool) (l : Lt) (hl : lv x l = true) : forall L : List Lt, Mem l L -> orL x L = true
  | [], h => nomatch h
  | z :: L, h => match h with
    | Or.inl e => by show (lv x z || orL x L) = true; rw [← e, hl]; rfl
    | Or.inr h' => by show (lv x z || orL x L) = true; rw [or_true_of x l hl L h']; cases lv x z <;> rfl

/-- **A dead AND gate is constant false.** -/
theorem dead_and (rs : RR) (L : List Lt) (h : nd (Aand L) rs = false) (y : Nat -> Bool) :
    andL (fun i => tv y (tau rs i)) L = false :=
  match nd_false rs (Aand L) h with
  | ⟨j, p, hj, hA⟩ => match all_false _ L hA with
    | ⟨l, hl, el⟩ => by
      have h1 : Nat.beq l.2.1 j = true := by
        cases e : Nat.beq l.2.1 j with
        | true => rfl
        | false => rw [e] at el; exact Bool.noConfusion el
      have h2 : (fx p l.2.2 == l.1) = false := by rw [h1] at el; exact el
      have hj' : atR rs l.2.1 = some p := by rw [beq_eq' _ _ h1]; exact hj
      apply and_false_of _ l _ L hl
      rw [lv_some rs y l p hj']
      revert h2; cases fx p l.2.2 <;> cases l.1 <;> intro h2 <;> first | rfl | exact Bool.noConfusion h2

/-- **A dead OR gate is constant true.** -/
theorem dead_or (rs : RR) (L : List Lt) (h : nd (Aor L) rs = false) (y : Nat -> Bool) :
    orL (fun i => tv y (tau rs i)) L = true :=
  match nd_false rs (Aor L) h with
  | ⟨j, p, hj, hA⟩ => match all_false _ L hA with
    | ⟨l, hl, el⟩ => by
      have h1 : Nat.beq l.2.1 j = true := by
        cases e : Nat.beq l.2.1 j with
        | true => rfl
        | false => rw [e] at el; exact Bool.noConfusion el
      have h2 : (!(fx p l.2.2 == l.1)) = false := by rw [h1] at el; exact el
      have hj' : atR rs l.2.1 = some p := by rw [beq_eq' _ _ h1]; exact hj
      apply or_true_of _ l _ L hl
      rw [lv_some rs y l p hj']
      revert h2; cases fx p l.2.2 <;> cases l.1 <;> intro h2 <;> first | rfl | exact Bool.noConfusion h2

theorem cnt4_mono (a b : Prod Bool Bool -> Bool) (h : forall p, a p = true -> b p = true) : cnt4 a <= cnt4 b := by
  have c : forall p, cond (a p) 1 0 <= cond (b p) 1 0 := by
    intro p
    cases ea : a p with
    | false => exact Nat.zero_le _
    | true => rw [h p ea]; exact Nat.le_refl 1
  exact Nat.add_le_add (c _) (Nat.add_le_add (c _) (Nat.add_le_add (c _) (Nat.add_le_add (c _) (Nat.le_refl 0))))

theorem any_ex (f : Lt -> Bool) : forall L : List Lt, anyP f L = true -> Exists fun l => Mem l L /\ f l = true
  | [], h => Bool.noConfusion h
  | x :: L, h => by
    cases e : f x with
    | true => exact ⟨x, Or.inl rfl, e⟩
    | false =>
      have h' : (f x || anyP f L) = true := h
      rw [e] at h'
      match any_ex f L h' with
      | ⟨l, hl, el⟩ => exact ⟨l, Or.inr hl, el⟩

theorem all_mem (f : Lt -> Bool) (l : Lt) : forall L : List Lt, allP f L = true -> Mem l L -> f l = true
  | [], _, h => nomatch h
  | x :: L, h, hm => by
    have h' : (f x && allP f L) = true := h
    cases ex : f x with
    | false => rw [ex] at h'; exact Bool.noConfusion h'
    | true =>
      rw [ex] at h'
      match hm with
      | Or.inl e => rw [e]; exact ex
      | Or.inr hm' => exact all_mem f l L h' hm'

/-- **A read pair allows at most 2 fixings (AND).** -/
theorem cnt_and (L : List Lt) (j : Nat) (hT : Tl L j = true) : cnt4 (Aand L j) <= 2 :=
  match any_ex _ L hT with
  | ⟨l, hl, el⟩ => by
    have hb : cnt4 (Aand L j) <= cnt4 (fun p => fx p l.2.2 == l.1) := cnt4_mono _ _ (fun p hp => by
      have q := all_mem _ l L hp hl
      rw [el] at q; exact q)
    apply Nat.le_trans hb
    unfold cnt4 fx
    cases l.2.2 <;> cases l.1 <;> exact Nat.le_refl 2

/-- **A read pair allows at most 2 fixings (OR).** -/
theorem cnt_or4 (L : List Lt) (j : Nat) (hT : Tl L j = true) : cnt4 (Aor L j) <= 2 :=
  match any_ex _ L hT with
  | ⟨l, hl, el⟩ => by
    have hb : cnt4 (Aor L j) <= cnt4 (fun p => !(fx p l.2.2 == l.1)) := cnt4_mono _ _ (fun p hp => by
      have q := all_mem _ l L hp hl
      rw [el] at q; exact q)
    apply Nat.le_trans hb
    unfold cnt4 fx
    cases l.2.2 <;> cases l.1 <;> exact Nat.le_refl 2

end Found.Pnp2487

#print axioms Found.Pnp2487.vr_succ
#print axioms Found.Pnp2487.tau_some
#print axioms Found.Pnp2487.tau_none
#print axioms Found.Pnp2487.mem_app_l
#print axioms Found.Pnp2487.mem_app_r
#print axioms Found.Pnp2487.mem_map
#print axioms Found.Pnp2487.mem_Vl
#print axioms Found.Pnp2487.len_Vl
#print axioms Found.Pnp2487.nd_false
#print axioms Found.Pnp2487.lv_some
#print axioms Found.Pnp2487.lv_none
#print axioms Found.Pnp2487.lv_dep
#print axioms Found.Pnp2487.any_mem
#print axioms Found.Pnp2487.beq_self'
#print axioms Found.Pnp2487.tl_mem
#print axioms Found.Pnp2487.dep_and
#print axioms Found.Pnp2487.dep_or
#print axioms Found.Pnp2487.all_false
#print axioms Found.Pnp2487.beq_eq'
#print axioms Found.Pnp2487.and_false_of
#print axioms Found.Pnp2487.or_true_of
#print axioms Found.Pnp2487.dead_and
#print axioms Found.Pnp2487.dead_or
#print axioms Found.Pnp2487.cnt4_mono
#print axioms Found.Pnp2487.any_ex
#print axioms Found.Pnp2487.all_mem
#print axioms Found.Pnp2487.cnt_and
#print axioms Found.Pnp2487.cnt_or4
