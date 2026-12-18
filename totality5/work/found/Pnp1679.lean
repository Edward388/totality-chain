/-
  T330 piece 1679. found/Pnp1679 -- pointer cells of many nodes (route (a)-2, PNP_MAP note 91
  progress 328, completeness step H6k): a pointer built from slot bits ps of length L and node bits of
  value w sits at val ps + 2^L w (cPos, Pnp1415). With M = 2^L, the cells of node w are the slot cells
  (a + M w, f w) for the slots (a, f) of a layout Sl; they lie in [M w, M (w + 1)) when a + |f w| <= M.
  nodeC M Sl w lists them, allC M Sl Vs those of all nodes of Vs. Cells of different nodes never meet
  (node_disj); when the slot cells of each node are pairwise disjoint and the nodes are distinct, all
  cells are pairwise disjoint (allC_pd). A slot of the layout and a node of the list give a cell
  (allC_elem); a position at or above M (w + 1) for every node is outside all cells (allC_out).

  Lay, nodeC, allC, Fit, MemN, NotIn, DistN, Cross, ElemD, lo_hi, node_disj, alld_app, pd_app, elem_app_l,
  elem_app_r, elem_app, node_cell, node_alld, far_alld, allC_pd, node_elem, allC_elem, allC_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1678

namespace Found.Pnp1679

set_option autoImplicit false

open Found.Pnp1294 (rA)
open Found.Pnp1653 (len_rA0)
open Found.Pnp1654 (Disj AllD PD ElemC AllOut)

/-- A slot layout: offset and value of each slot as a function of the node. -/
abbrev Lay := List (Prod Nat (Nat -> List Bool))

def nodeC (M : Nat) : Lay -> Nat -> List (Prod Nat (List Bool))
  | [], _ => []
  | d :: Sl, w => (d.1 + M * w, rA (d.2 w) []) :: nodeC M Sl w

def allC (M : Nat) (Sl : Lay) : List Nat -> List (Prod Nat (List Bool))
  | [] => []
  | w :: Vs => nodeC M Sl w ++ allC M Sl Vs

/-- Every slot of node w fits below M. -/
def Fit (M w : Nat) : Lay -> Prop
  | [] => True
  | d :: Sl => d.1 + (d.2 w).length <= M /\ Fit M w Sl

def MemN (w : Nat) : List Nat -> Prop
  | [] => False
  | v :: Vs => v = w \/ MemN w Vs

def NotIn (w : Nat) : List Nat -> Prop
  | [] => True
  | v :: Vs => Not (w = v) /\ NotIn w Vs

def DistN : List Nat -> Prop
  | [] => True
  | v :: Vs => NotIn v Vs /\ DistN Vs

/-- One cell of node w against one of node w', w < w'. -/
theorem lo_hi (M a a' w w' : Nat) (l : List Bool) (ha : a + l.length <= M) (h : w < w') :
    a + M * w + l.length <= a' + M * w' := by
  have e : a + M * w + l.length = a + l.length + M * w := by
    rw [Nat.add_assoc, Nat.add_comm (M * w), <- Nat.add_assoc]
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right ha _)
    (Nat.le_trans (by rw [Nat.add_comm]; exact Nat.mul_le_mul_left M (Nat.succ_le_of_lt h)) (Nat.le_add_left _ _))

theorem node_disj (M a a' w w' : Nat) (l l' : List Bool) (ha : a + l.length <= M) (ha' : a' + l'.length <= M)
    (hne : Not (w = w')) : Disj (a + M * w, rA l []) (a' + M * w', rA l' []) := by
  show a + M * w + (rA l []).length <= a' + M * w' \/ a' + M * w' + (rA l' []).length <= a + M * w
  rw [len_rA0, len_rA0]
  cases Nat.lt_or_ge w w' with
  | inl lt => exact Or.inl (lo_hi M a a' w w' l ha lt)
  | inr ge =>
    cases Nat.eq_or_lt_of_le ge with
    | inl e => exact absurd e.symm hne
    | inr lt => exact Or.inr (lo_hi M a' a w' w l' ha' lt)

theorem alld_app (c : Prod Nat (List Bool)) : forall (A B : List (Prod Nat (List Bool))), AllD c A -> AllD c B -> AllD c (A ++ B)
  | [], _, _, hb => hb
  | _ :: A, B, ha, hb => ⟨ha.1, alld_app c A B ha.2 hb⟩

/-- All cells of A meet none of B. -/
def Cross (A B : List (Prod Nat (List Bool))) : Prop :=
  forall c, ElemC c A -> AllD c B

theorem pd_app : forall (A B : List (Prod Nat (List Bool))), PD A -> PD B -> Cross A B -> PD (A ++ B)
  | [], _, _, hb, _ => hb
  | c :: A, B, ha, hb, hx => ⟨alld_app c A B ha.1 (hx c (Or.inl rfl)), pd_app A B ha.2 hb (fun d hd => hx d (Or.inr hd))⟩

theorem elem_app_l (c : Prod Nat (List Bool)) : forall (A B : List (Prod Nat (List Bool))), ElemC c A -> ElemC c (A ++ B)
  | [], _, h => nomatch h
  | _ :: A, B, h => match h with
    | Or.inl e => Or.inl e
    | Or.inr h' => Or.inr (elem_app_l c A B h')

theorem elem_app_r (c : Prod Nat (List Bool)) : forall (A B : List (Prod Nat (List Bool))), ElemC c B -> ElemC c (A ++ B)
  | [], _, h => h
  | _ :: A, B, h => Or.inr (elem_app_r c A B h)

theorem elem_app (c : Prod Nat (List Bool)) : forall (A B : List (Prod Nat (List Bool))), ElemC c (A ++ B) -> ElemC c A \/ ElemC c B
  | [], _, h => Or.inr h
  | _ :: A, B, h => match h with
    | Or.inl e => Or.inl (Or.inl e)
    | Or.inr h' => match elem_app c A B h' with
      | Or.inl a => Or.inl (Or.inr a)
      | Or.inr b => Or.inr b

/-- A cell of node w is (a + M w, rA l []) for a slot fitting below M. -/
theorem node_cell (M w : Nat) (c : Prod Nat (List Bool)) : forall Sl, Fit M w Sl -> ElemC c (nodeC M Sl w) ->
    Exists fun a : Nat => Exists fun l : List Bool => c = (a + M * w, rA l []) /\ a + l.length <= M
  | [], _, h => nomatch h
  | d :: Sl, hf, h => match h with
    | Or.inl e => ⟨d.1, d.2 w, e.symm, hf.1⟩
    | Or.inr h' => node_cell M w c Sl hf.2 h'

theorem node_alld (M w : Nat) (a : Nat) (l : List Bool) (w' : Nat) (ha : a + l.length <= M) (hne : Not (w' = w)) :
    forall Sl, Fit M w Sl -> AllD (a + M * w', rA l []) (nodeC M Sl w)
  | [], _ => trivial
  | d :: Sl, hf => ⟨node_disj M a d.1 w' w l (d.2 w) ha hf.1 hne, node_alld M w a l w' ha hne Sl hf.2⟩

theorem far_alld (M : Nat) (Sl : Lay) (a : Nat) (l : List Bool) (w' : Nat) (ha : a + l.length <= M) :
    forall Vs, NotIn w' Vs -> (forall w, MemN w Vs -> Fit M w Sl) -> AllD (a + M * w', rA l []) (allC M Sl Vs)
  | [], _, _ => trivial
  | w :: Vs, hn, hf => alld_app _ _ _ (node_alld M w a l w' ha hn.1 Sl (hf w (Or.inl rfl)))
      (far_alld M Sl a l w' ha Vs hn.2 (fun v hv => hf v (Or.inr hv)))

/-- All pointer cells of distinct nodes are pairwise disjoint. -/
theorem allC_pd (M : Nat) (Sl : Lay) : forall Vs, DistN Vs -> (forall w, MemN w Vs -> Fit M w Sl) ->
    (forall w, MemN w Vs -> PD (nodeC M Sl w)) -> PD (allC M Sl Vs)
  | [], _, _, _ => trivial
  | w :: Vs, hd, hf, hp => by
    apply pd_app _ _ (hp w (Or.inl rfl)) (allC_pd M Sl Vs hd.2 (fun v hv => hf v (Or.inr hv)) (fun v hv => hp v (Or.inr hv)))
    intro c hc
    obtain ⟨a, l, e, ha⟩ := node_cell M w c Sl (hf w (Or.inl rfl)) hc
    rw [e]
    exact far_alld M Sl a l w ha Vs hd.1 (fun v hv => hf v (Or.inr hv))

def ElemD (d : Prod Nat (Nat -> List Bool)) : Lay -> Prop
  | [] => False
  | d' :: Sl => d' = d \/ ElemD d Sl

theorem node_elem (M w : Nat) (a : Nat) (f : Nat -> List Bool) : forall Sl : Lay,
    ElemD (a, f) Sl -> ElemC (a + M * w, rA (f w) []) (nodeC M Sl w)
  | [], h => nomatch h
  | d :: Sl, h => by
    cases h with
    | inl e => rw [e]; exact Or.inl rfl
    | inr h' => exact Or.inr (node_elem M w a f Sl h')

theorem allC_elem (M : Nat) (Sl : Lay) (c : Prod Nat (List Bool)) (w : Nat) :
    forall Vs, MemN w Vs -> ElemC c (nodeC M Sl w) -> ElemC c (allC M Sl Vs)
  | [], h, _ => nomatch h
  | v :: Vs, h, hc => match h with
    | Or.inl e => by rw [<- e] at hc; exact elem_app_l c _ _ hc
    | Or.inr h' => elem_app_r c _ _ (allC_elem M Sl c w Vs h' hc)

theorem allC_out (M p q : Nat) (Sl : Lay) (hq : p <= q) : forall Vs, (forall w, MemN w Vs -> Fit M w Sl) ->
    (forall w, MemN w Vs -> M * (w + 1) <= p) -> AllOut q (allC M Sl Vs)
  | [], _, _ => trivial
  | w :: Vs, hf, hp => by
    have rest := allC_out M p q Sl hq Vs (fun v hv => hf v (Or.inr hv)) (fun v hv => hp v (Or.inr hv))
    have node : forall Sl', Fit M w Sl' -> AllOut q (nodeC M Sl' w ++ allC M Sl Vs) := by
      intro Sl'
      induction Sl' with
      | nil => intro _; exact rest
      | cons d Sl' ih =>
        intro hf'
        refine ⟨Or.inr ?_, ih hf'.2⟩
        show d.1 + M * w + (rA (d.2 w) []).length <= q
        rw [len_rA0]
        have e : d.1 + M * w + (d.2 w).length = d.1 + (d.2 w).length + M * w := by
          rw [Nat.add_assoc, Nat.add_comm (M * w), <- Nat.add_assoc]
        rw [e]
        refine Nat.le_trans (Nat.add_le_add_right hf'.1 _) (Nat.le_trans ?_ hq)
        rw [Nat.add_comm]; exact hp w (Or.inl rfl)
    exact node Sl (hf w (Or.inl rfl))

end Found.Pnp1679

#print axioms Found.Pnp1679.lo_hi
#print axioms Found.Pnp1679.node_disj
#print axioms Found.Pnp1679.alld_app
#print axioms Found.Pnp1679.pd_app
#print axioms Found.Pnp1679.elem_app_l
#print axioms Found.Pnp1679.elem_app_r
#print axioms Found.Pnp1679.elem_app
#print axioms Found.Pnp1679.node_cell
#print axioms Found.Pnp1679.node_alld
#print axioms Found.Pnp1679.far_alld
#print axioms Found.Pnp1679.allC_pd
#print axioms Found.Pnp1679.node_elem
#print axioms Found.Pnp1679.allC_elem
#print axioms Found.Pnp1679.allC_out
