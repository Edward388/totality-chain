/-
  T330 piece 1476. found/Pnp1476 -- witness values agree with the recursive values up to padding
  (route (a)-2, PNP_MAP note 91 progress 107): let vW i be the value of item i as written in the
  witness. If every witness value is, up to padding of its output cells, the F2 value of the witness
  values of its predecessors (read through J, g and the whole witness list wOf blk vW n), the block
  numbers increase and every predecessor is below its block, then every witness value agrees up to
  padding with the recursive value vR i of Pnp1472 (pad_ind). The induction runs over the items in
  order: the predecessor values of item i are read on both sides from items before i (lkw_pre,
  lk_rel), so they agree up to padding by the induction hypothesis (look_pad), and F2 does not see
  the padding (Pnp1475.F2_pad).

  orO, padV_refl, lk_snoc, lkw_pre, lk_rel, vw_pad, look_pad, pad_ind.
    * lk_rel, look_pad, pad_ind.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1475

namespace Found.Pnp1476

open Found.Pnp774 (IIns)
open Found.Pnp20 (Cfg)
open Found.Pnp690 (look)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (lk vw)
open Found.Pnp1305 (nb_gt)
open Found.Pnp1466 (wOf)
open Found.Pnp1472 (wRec vR wrec_wOf lk_app_ne inc_ge)
open Found.Pnp1475 (PadV PadVs pad_refl F2_pad)

/-- The first of two options that is present. -/
def orO {α : Type} : Option α -> Option α -> Option α
  | some x, _ => some x
  | none, o => o

theorem padV_refl (v : Val) : PadV v v := ⟨rfl, fun _ => ⟨0, (Found.Pnp1475.pad_refl.app_nil _).symm⟩⟩

theorem lk_snoc {α : Type} (u : Nat) (e : Prod Nat α) :
    forall l : List (Prod Nat α), lk (l ++ [e]) u = orO (lk l u) (lk [e] u)
  | [] => rfl
  | f :: l => by
    show (match Nat.beq f.1 u with | true => some f.2 | false => lk (l ++ [e]) u) =
      orO (match Nat.beq f.1 u with | true => some f.2 | false => lk l u) (lk [e] u)
    cases Nat.beq f.1 u with
    | true => rfl
    | false => exact lk_snoc u e l

theorem lkw_pre {α : Type} (blk : Nat -> Nat) (b : Nat -> α) (n i u : Nat)
    (hinc : forall t, t + 1 < n -> blk t < blk (t + 1)) (hu : u < blk i) :
    forall e, i + e <= n -> lk (wOf blk b (i + e)) u = lk (wOf blk b i) u
  | 0, _ => rfl
  | e + 1, h => by
    show lk (wOf blk b (i + e) ++ [(blk (i + e), b (i + e))]) u = _
    have ge : blk i <= blk (i + e) := inc_ge blk n i hinc e h
    rw [lk_app_ne u _ (nb_gt _ _ (Nat.lt_of_lt_of_le hu ge))]
    exact lkw_pre blk b n i u hinc hu e (Nat.le_of_succ_le h)

/-- Two item lists with the same block numbers and related values give related look-ups. -/
theorem lk_rel {α β : Type} (R : α -> β -> Prop) (blk : Nat -> Nat) (a : Nat -> α) (b : Nat -> β) (u : Nat) :
    forall i, (forall t, t < i -> R (a t) (b t)) ->
      (lk (wOf blk a i) u = none /\ lk (wOf blk b i) u = none) \/
        Exists fun x => Exists fun y => lk (wOf blk a i) u = some x /\ lk (wOf blk b i) u = some y /\ R x y
  | 0, _ => Or.inl ⟨rfl, rfl⟩
  | i + 1, h => by
    show (lk (wOf blk a i ++ [(blk i, a i)]) u = none /\ lk (wOf blk b i ++ [(blk i, b i)]) u = none) \/
      Exists fun x => Exists fun y => lk (wOf blk a i ++ [(blk i, a i)]) u = some x /\
        lk (wOf blk b i ++ [(blk i, b i)]) u = some y /\ R x y
    rw [lk_snoc u _ (wOf blk a i), lk_snoc u _ (wOf blk b i)]
    cases lk_rel R blk a b u i (fun t ht => h t (Nat.lt_succ_of_lt ht)) with
    | inl hn =>
      rw [hn.1, hn.2]
      show ((match Nat.beq (blk i) u with | true => some (a i) | false => lk [] u) = none /\
          (match Nat.beq (blk i) u with | true => some (b i) | false => lk [] u) = none) \/
        Exists fun x => Exists fun y => (match Nat.beq (blk i) u with | true => some (a i) | false => lk [] u) = some x /\
          (match Nat.beq (blk i) u with | true => some (b i) | false => lk [] u) = some y /\ R x y
      cases Nat.beq (blk i) u with
      | true => exact Or.inr ⟨a i, b i, rfl, rfl, h i (Nat.lt_succ_self i)⟩
      | false => exact Or.inl ⟨rfl, rfl⟩
    | inr hs =>
      obtain ⟨x, y, hx, hy, r⟩ := hs
      rw [hx, hy]
      exact Or.inr ⟨x, y, rfl, rfl, r⟩

theorem vw_pad (d : V2) (J : Nat -> Bool) (g : Nat -> V2) (wa wb : List (Prod Nat V2)) (u : Nat)
    (h : (lk wa u = none /\ lk wb u = none) \/
      Exists fun x => Exists fun y => lk wa u = some x /\ lk wb u = some y /\ PadV x.1 y.1) :
    PadV (vw d J g wa u).1 (vw d J g wb u).1 := by
  unfold vw
  cases J u with
  | true => exact padV_refl _
  | false =>
    cases h with
    | inl hn => rw [hn.1, hn.2]; exact padV_refl _
    | inr hs =>
      obtain ⟨x, y, hx, hy, r⟩ := hs
      rw [hx, hy]
      exact r

theorem look_pad (fa fb : Nat -> V2) :
    forall l : List Nat, (forall u, u ∈ l -> PadV (fa u).1 (fb u).1) -> PadVs (mapFst (look fa l)) (mapFst (look fb l))
  | [], _ => fun _ => padV_refl _
  | u :: l, h => fun i => by
    cases i with
    | zero => exact h u (List.Mem.head _)
    | succ i => exact look_pad fa fb l (fun v hv => h v (List.Mem.tail _ hv)) i

/-- Witness values that follow F2 up to padding agree with the recursive values up to padding. -/
theorem pad_ind (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (d : V2) (pr : Nat -> List Nat) (J : Nat -> Bool) (g : Nat -> V2)
    (blk : Nat -> Nat) (n : Nat) (vW : Nat -> V2)
    (hinc : forall t, t + 1 < n -> blk t < blk (t + 1))
    (hlt : forall i, i < n -> forall u, u ∈ pr (blk i) -> u < blk i)
    (hW : forall i, i < n ->
      PadV (F2 mw xw p bb sz c k H (blk i) (look (vw d J g (wOf blk vW n)) (pr (blk i)))).1 (vW i).1) :
    forall i, i < n -> PadV (vR d pr (F2 mw xw p bb sz c k H) J g blk i).1 (vW i).1 := by
  have aux : forall m i, i < m -> i < n -> PadV (vR d pr (F2 mw xw p bb sz c k H) J g blk i).1 (vW i).1 := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ m ih =>
      intro i hi hn
      cases Nat.lt_or_ge i m with
      | inl lt => exact ih i lt hn
      | inr ge =>
        have im : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
        obtain ⟨e, he⟩ := Found.Pnp1466.ex_add i n hn
        have eq : n = i + (e + 1) := by rw [he, Nat.add_assoc, Nat.add_comm 1 e]
        have pv : PadVs (mapFst (look (vw d J g (wRec d pr (F2 mw xw p bb sz c k H) J g blk i)) (pr (blk i))))
            (mapFst (look (vw d J g (wOf blk vW n)) (pr (blk i)))) := by
          refine look_pad _ _ (pr (blk i)) (fun u hu => vw_pad d J g _ _ u ?_)
          have hu' : u < blk i := hlt i hn u hu
          rw [wrec_wOf d pr (F2 mw xw p bb sz c k H) J g blk i]
          have pre : lk (wOf blk vW n) u = lk (wOf blk vW i) u := by
            rw [eq]; exact lkw_pre blk vW n i u hinc hu' (e + 1) (by rw [← eq]; exact Nat.le_refl n)
          rw [pre]
          exact lk_rel (fun x y : V2 => PadV x.1 y.1) blk _ vW u i
            (fun t ht => ih t (by rw [← im]; exact ht) (Nat.lt_trans ht hn))
        have q := hW i hn
        show PadV (F2 mw xw p bb sz c k H (blk i)
          (look (vw d J g (wRec d pr (F2 mw xw p bb sz c k H) J g blk i)) (pr (blk i)))).1 (vW i).1
        rw [F2_pad mw xw p bb sz c k H (blk i) _ _ pv]
        exact q
  exact fun i hi => aux (i + 1) i (Nat.lt_succ_self i) hi

end Found.Pnp1476

#print axioms Found.Pnp1476.padV_refl
#print axioms Found.Pnp1476.lk_snoc
#print axioms Found.Pnp1476.lkw_pre
#print axioms Found.Pnp1476.lk_rel
#print axioms Found.Pnp1476.vw_pad
#print axioms Found.Pnp1476.look_pad
#print axioms Found.Pnp1476.pad_ind
