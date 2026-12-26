/-
  T330 piece 2640. found/Pnp2640 -- H67 path (i), piece K6c: listing and completing (Lemmas 21 and 22 of OPS).
  After the rounds, few circuits stay consistent with the point list ps. Lemma 22 (original checked): for a circuit V
  that does not compute f, a finite search over all points finds the first point y with votes y V != f y (firstD,
  firstD_ok). Lemma 21: a list lst that contains every well-formed circuit of size s consistent with f on ps. Adding the
  first disagreeing point of every listed circuit gives a good point set (complete_good): every well-formed circuit of
  size s is wrong on f at some point of ps ++ fill, provided f has no such circuit on all points.
    * firstD, bne_of, firstD_ok, fill, fill_mem, mem_app_l, mem_app_r, agree_or, complete_good.
  CIC dependence: none.
-/
import found.Pnp2638
namespace Found.Pnp2640
set_option autoImplicit false
open Found.Pnp2512 (NG)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)

/-- The first point of pts where V and f differ (the first point if none). -/
def firstD (f : List Bool -> Bool) (V : Prod (List NG) Nat) (d : List Bool) : List (List Bool) -> List Bool
  | [] => d
  | y :: ys => cond (Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0)) (firstD f V d ys) y

theorem bne_of (a b : Bool) (h : Nat.beq (cond a 1 0) (cond b 1 0) = false) : a ≠ b := by
  intro e; rw [e] at h; cases b <;> cases h

/-- **Lemma 22: the search finds a disagreeing point when there is one.** -/
theorem firstD_ok (f : List Bool -> Bool) (V : Prod (List NG) Nat) (d : List Bool) : forall pts : List (List Bool),
    (Exists fun y => List.Mem y pts /\ votes y V ≠ f y) ->
    List.Mem (firstD f V d pts) pts /\ votes (firstD f V d pts) V ≠ f (firstD f V d pts)
  | [], ⟨_, hy, _⟩ => nomatch hy
  | y :: ys, ⟨z, hz, hne⟩ => by
    show List.Mem (cond (Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0)) (firstD f V d ys) y) (y :: ys) /\
      votes (cond (Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0)) (firstD f V d ys) y) V ≠
        f (cond (Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0)) (firstD f V d ys) y)
    cases e : Nat.beq (cond (votes y V) 1 0) (cond (f y) 1 0) with
    | false => exact ⟨.head _, bne_of _ _ e⟩
    | true =>
      have hyy : votes y V = f y := by
        have h := LibMod.beq_true e
        revert h; cases votes y V <;> cases f y <;> intro h <;> first | rfl | cases h
      cases hz with
      | head => exact absurd hyy hne
      | tail _ hz' =>
        have ih := firstD_ok f V d ys ⟨z, hz', hne⟩
        exact ⟨.tail _ ih.1, ih.2⟩

/-- The completing points, one per listed circuit. -/
def fill (f : List Bool -> Bool) (d : List Bool) (pts : List (List Bool)) : List (Prod (List NG) Nat) -> List (List Bool)
  | [] => []
  | V :: Vs => firstD f V d pts :: fill f d pts Vs

theorem fill_mem (f : List Bool -> Bool) (d : List Bool) (pts : List (List Bool)) : forall (Vs : List (Prod (List NG) Nat))
    (V : Prod (List NG) Nat), List.Mem V Vs -> List.Mem (firstD f V d pts) (fill f d pts Vs)
  | _ :: _, _, .head _ => .head _
  | _ :: Vs, V, .tail _ h => .tail _ (fill_mem f d pts Vs V h)

theorem mem_app_l {X : Type} (x : X) : forall (l r : List X), List.Mem x l -> List.Mem x (l ++ r)
  | _ :: _, _, .head _ => .head _
  | _ :: l, r, .tail _ h => .tail _ (mem_app_l x l r h)

theorem mem_app_r {X : Type} (x : X) : forall (l r : List X), List.Mem x r -> List.Mem x (l ++ r)
  | [], _, h => h
  | _ :: l, r, h => .tail _ (mem_app_r x l r h)

/-- **Lemmas 21 + 22: the listed circuits completed by their first disagreeing points give a good point set.** -/
theorem agree_or (f : List Bool -> Bool) (V : Prod (List NG) Nat) : forall ps : List (List Bool),
    (forall y, List.Mem y ps -> votes y V = f y) \/ (Exists fun y => List.Mem y ps /\ votes y V ≠ f y)
  | [] => Or.inl (fun _ h => nomatch h)
  | y :: ps => by
    cases agree_or f V ps with
    | inr h =>
      obtain ⟨z, hz, hne⟩ := h
      exact Or.inr ⟨z, .tail _ hz, hne⟩
    | inl h =>
      cases ev : votes y V <;> cases ef : f y
      · exact Or.inl (fun z hz => by cases hz with | head => rw [ev, ef] | tail _ hz => exact h z hz)
      · exact Or.inr ⟨y, .head _, by rw [ev, ef]; intro e; cases e⟩
      · exact Or.inr ⟨y, .head _, by rw [ev, ef]; intro e; cases e⟩
      · exact Or.inl (fun z hz => by cases hz with | head => rw [ev, ef] | tail _ hz => exact h z hz)

/-- **Lemmas 21 + 22: the listed circuits completed by their first disagreeing points give a good point set.** -/
theorem complete_good (n s : Nat) (f : List Bool -> Bool) (d : List Bool) (pts ps : List (List Bool))
    (lst : List (Prod (List NG) Nat))
    (hlist : forall V, GoodR (n + 1) s V -> (forall y, List.Mem y ps -> votes y V = f y) -> List.Mem V lst)
    (hno : forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y pts /\ votes y V ≠ f y) :
    forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y (ps ++ fill f d pts lst) /\ votes y V ≠ f y := by
  intro V hV
  cases agree_or f V ps with
  | inr h =>
    obtain ⟨y, hy, hne⟩ := h
    exact ⟨y, mem_app_l y ps _ hy, hne⟩
  | inl h =>
    have hok := firstD_ok f V d pts (hno V hV)
    exact ⟨_, mem_app_r _ ps _ (fill_mem f d pts lst V (hlist V hV h)), hok.2⟩

end Found.Pnp2640

#print axioms Found.Pnp2640.bne_of
#print axioms Found.Pnp2640.firstD_ok
#print axioms Found.Pnp2640.fill_mem
#print axioms Found.Pnp2640.mem_app_l
#print axioms Found.Pnp2640.mem_app_r
#print axioms Found.Pnp2640.agree_or
#print axioms Found.Pnp2640.complete_good
