/-
  T330 piece 656. found/Pnp656 -- grafting trees (route W, algorithmic side: the leaves of one
  tree replaced by the roots of a second tree, for the merged tree of (iv)).

  For trees (lf, kids) on α and (lf2, kids2) on β and a root map r, the merged tree on α ⊕ β makes
  every node inl x inner, with children the inl of the children of x, or the single child inr (r x)
  when x is a leaf; the nodes inr y follow the second tree (lfM, vM, kidsM). On inr the merged
  value and node count are those of the second tree (tvM_inr, ndM_inr). On a set P of nodes closed under
  children of inner nodes, if the first tree ends within m from x and the second tree has stable values from fuel M at the roots of the leaves,
  the merged value from inl x with fuel m + M is the first tree's value with those leaf values
  (graft_tv); the merged node count is the first tree's count with leaf weight 1 plus the second
  tree's count (graft_nd).
    * lfM, vM, kidL, kidsM, ndW;
    * tvL_map, allL_all, tvM_inr, ndM_inr, le_addL, allL_and, graft_tv, graft_nd.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp636

namespace Found.Pnp656

open Found.Pnp635 (tvL tv nd)
open Found.Pnp636 (AllL FinT e1 allL_mono tvL_congr)

section
variable {α β : Type} (lf : α -> Bool) (kids : α -> List α) (lf2 : β -> Bool) (v2 : β -> Nat)
  (kids2 : β -> List β) (r : α -> β)

def lfM : Sum α β -> Bool
  | .inl _ => false
  | .inr y => lf2 y

def vM : Sum α β -> Nat
  | .inl _ => 0
  | .inr y => v2 y

def kidL (x : α) : Bool -> List (Sum α β)
  | true => [.inr (r x)]
  | false => (kids x).map Sum.inl

def kidsM : Sum α β -> List (Sum α β)
  | .inl x => kidL kids r x (lf x)
  | .inr y => (kids2 y).map Sum.inr

/-- The node count with leaf weight w. -/
def ndW (w : α -> Nat) : Nat -> α -> Nat
  | 0, _ => 1
  | m + 1, x => match lf x with
    | true => w x
    | false => 1 + tvL (ndW w m) (kids x)
end

theorem tvL_map {α β : Type} (c : β -> Nat) (g : α -> β) : forall l : List α, tvL c (l.map g) = tvL (fun y => c (g y)) l
  | [] => rfl
  | y :: ys => by
    show c (g y) + tvL c (ys.map g) = c (g y) + tvL (fun y => c (g y)) ys
    rw [tvL_map c g ys]

theorem allL_all {α : Type} (P : α -> Prop) (h : forall z, P z) : forall l : List α, AllL P l
  | [] => True.intro
  | z :: zs => ⟨h z, allL_all P h zs⟩

theorem tvM_inr {α β : Type} (lf : α -> Bool) (kids : α -> List α) (lf2 : β -> Bool) (v2 : β -> Nat)
    (kids2 : β -> List β) (r : α -> β) : forall (j : Nat) (y : β),
    tv (lfM lf2) (vM v2) (kidsM lf kids kids2 r) j (Sum.inr y) = tv lf2 v2 kids2 j y
  | 0, _ => rfl
  | j + 1, y => by
    show (match lf2 y with
      | true => v2 y
      | false => tvL (tv (lfM lf2) (vM v2) (kidsM lf kids kids2 r) j) ((kids2 y).map Sum.inr)) =
      (match lf2 y with | true => v2 y | false => tvL (tv lf2 v2 kids2 j) (kids2 y))
    cases lf2 y with
    | true => rfl
    | false =>
      show tvL (tv (lfM lf2) (vM v2) (kidsM lf kids kids2 r) j) ((kids2 y).map Sum.inr) = tvL (tv lf2 v2 kids2 j) (kids2 y)
      rw [tvL_map]
      exact tvL_congr _ _ (kids2 y) (allL_all _ (fun z => tvM_inr lf kids lf2 v2 kids2 r j z) (kids2 y))

theorem ndM_inr {α β : Type} (lf : α -> Bool) (kids : α -> List α) (lf2 : β -> Bool)
    (kids2 : β -> List β) (r : α -> β) : forall (j : Nat) (y : β),
    nd (lfM lf2) (kidsM lf kids kids2 r) j (Sum.inr y) = nd lf2 kids2 j y
  | 0, _ => rfl
  | j + 1, y => by
    show (match lf2 y with
      | true => 1
      | false => 1 + tvL (nd (lfM lf2) (kidsM lf kids kids2 r) j) ((kids2 y).map Sum.inr)) =
      (match lf2 y with | true => 1 | false => 1 + tvL (nd lf2 kids2 j) (kids2 y))
    cases lf2 y with
    | true => rfl
    | false =>
      show 1 + tvL (nd (lfM lf2) (kidsM lf kids kids2 r) j) ((kids2 y).map Sum.inr) = 1 + tvL (nd lf2 kids2 j) (kids2 y)
      rw [tvL_map, tvL_congr _ _ (kids2 y) (allL_all _ (fun z => ndM_inr lf kids lf2 kids2 r j z) (kids2 y))]

theorem le_addL (m M : Nat) : M <= m + M := Nat.le_add_left M m

theorem allL_and {α : Type} (P Q : α -> Prop) : forall l : List α, AllL P l -> AllL Q l -> AllL (fun y => P y /\ Q y) l
  | [], _, _ => True.intro
  | _ :: ys, hp, hq => ⟨⟨hp.1, hq.1⟩, allL_and P Q ys hp.2 hq.2⟩

/-- The merged value is the first tree's value with the second tree's values at the leaves. -/
theorem graft_tv {α β : Type} (lf : α -> Bool) (kids : α -> List α) (lf2 : β -> Bool) (v2 : β -> Nat)
    (kids2 : β -> List β) (r : α -> β) (base : α -> Nat) (M : Nat)
    (P : α -> Prop) (hP : forall x, P x -> lf x = false -> AllL P (kids x))
    (H : forall y, P y -> lf y = true -> forall j, M <= j -> tv lf2 v2 kids2 j (r y) = base y) :
    forall (m : Nat) (x : α), P x -> FinT lf kids m x ->
      tv (lfM lf2) (vM v2) (kidsM lf kids kids2 r) (m + M) (Sum.inl x) = tv lf base kids m x
  | 0, _, _, h => nomatch h
  | m + 1, x, px, h => by
    rw [e1]
    have h' : (match lf x with | true => True | false => AllL (fun y => FinT lf kids m y) (kids x)) := h
    show tvL (tv (lfM lf2) (vM v2) (kidsM lf kids kids2 r) (m + M)) (kidL kids r x (lf x)) =
      (match lf x with | true => base x | false => tvL (tv lf base kids m) (kids x))
    cases e : lf x with
    | true =>
      show tv (lfM lf2) (vM v2) (kidsM lf kids kids2 r) (m + M) (Sum.inr (r x)) + 0 = base x
      rw [tvM_inr]
      exact H x px e (m + M) (le_addL m M)
    | false =>
      rw [e] at h'
      show tvL (tv (lfM lf2) (vM v2) (kidsM lf kids kids2 r) (m + M)) ((kids x).map Sum.inl) = tvL (tv lf base kids m) (kids x)
      rw [tvL_map]
      exact tvL_congr _ _ (kids x) (allL_mono _ _ (fun y hy => graft_tv lf kids lf2 v2 kids2 r base M P hP H m y hy.1 hy.2) (kids x)
        (allL_and _ _ (kids x) (hP x px e) h'))

/-- The merged node count: the first tree's count with leaf weight 1 + the second tree's count. -/
theorem graft_nd {α β : Type} (lf : α -> Bool) (kids : α -> List α) (lf2 : β -> Bool)
    (kids2 : β -> List β) (r : α -> β) (c : α -> Nat) (M : Nat)
    (P : α -> Prop) (hP : forall x, P x -> lf x = false -> AllL P (kids x))
    (H : forall y, P y -> lf y = true -> forall j, M <= j -> nd lf2 kids2 j (r y) = c y) :
    forall (m : Nat) (x : α), P x -> FinT lf kids m x ->
      nd (lfM lf2) (kidsM lf kids kids2 r) (m + M) (Sum.inl x) = ndW lf kids (fun y => 1 + c y) m x
  | 0, _, _, h => nomatch h
  | m + 1, x, px, h => by
    rw [e1]
    have h' : (match lf x with | true => True | false => AllL (fun y => FinT lf kids m y) (kids x)) := h
    show 1 + tvL (nd (lfM lf2) (kidsM lf kids kids2 r) (m + M)) (kidL kids r x (lf x)) =
      (match lf x with | true => 1 + c x | false => 1 + tvL (ndW lf kids (fun y => 1 + c y) m) (kids x))
    cases e : lf x with
    | true =>
      show 1 + (nd (lfM lf2) (kidsM lf kids kids2 r) (m + M) (Sum.inr (r x)) + 0) = 1 + c x
      rw [ndM_inr]
      rw [H x px e (m + M) (le_addL m M)]
      rfl
    | false =>
      rw [e] at h'
      show 1 + tvL (nd (lfM lf2) (kidsM lf kids kids2 r) (m + M)) ((kids x).map Sum.inl) =
        1 + tvL (ndW lf kids (fun y => 1 + c y) m) (kids x)
      rw [tvL_map, tvL_congr _ _ (kids x) (allL_mono _ _ (fun y hy => graft_nd lf kids lf2 kids2 r c M P hP H m y hy.1 hy.2) (kids x)
        (allL_and _ _ (kids x) (hP x px e) h'))]

end Found.Pnp656

#print axioms Found.Pnp656.tvL_map
#print axioms Found.Pnp656.allL_all
#print axioms Found.Pnp656.tvM_inr
#print axioms Found.Pnp656.ndM_inr
#print axioms Found.Pnp656.le_addL
#print axioms Found.Pnp656.allL_and
#print axioms Found.Pnp656.graft_tv
#print axioms Found.Pnp656.graft_nd
