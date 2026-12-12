/-
  T330 piece 759. found/Pnp759 -- the cone of a block outside the segregator as a closed list
  (route (a)-2, step (vi): which blocks the universal player recomputes).

  Mark block j, then walk the blocks from j down to 0: a marked block outside J marks its
  predecessors (proc; each step only changes blocks below it, since predecessors are earlier).
  The marked blocks are j, its predecessors through blocks outside J, and the blocks of J where this
  stops: the cone of j in the graph with the edges into J cut. Listed in increasing order
  (listFrom) they form a closed list (cone_closed), so the table walk of Pnp758 over them
  recomputes j (cone_memo), with one local rule per marked block.
    * setAll, stepx, proc, listFrom, coneM; setAll_mono, setAll_mem, beq_false_of_lt, setAll_low, stepx_high, stepx_mono,
      proc_high, proc_mono, proc_closed, listFrom_closed, listFrom_mem, cone_top, cone_memo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp758

namespace Found.Pnp759

open Found.Pnp755 (uJ)
open Found.Pnp758 (updA updA_same updA_other eq_of_beq' memo Closed memo_ok)

/-- Set the marks of the list l. -/
def setAll (m : Nat -> Bool) : List Nat -> Nat -> Bool
  | [] => m
  | i :: l => updA (setAll m l) i true

theorem setAll_mono (m : Nat -> Bool) (i : Nat) (h : m i = true) : forall l, setAll m l i = true
  | [] => h
  | a :: l => by
    show updA (setAll m l) a true i = true
    cases e : Nat.beq i a with
    | true => rw [eq_of_beq' i a e, updA_same]
    | false => rw [updA_other _ a true i e]; exact setAll_mono m i h l

theorem setAll_mem (m : Nat -> Bool) (i : Nat) : forall l, i ∈ l -> setAll m l i = true
  | [], h => nomatch h
  | a :: l, h => by
    show updA (setAll m l) a true i = true
    cases e : Nat.beq i a with
    | true => rw [eq_of_beq' i a e, updA_same]
    | false =>
      rw [updA_other _ a true i e]
      cases h with
      | head => rw [Found.Pnp10.beq_refl] at e; exact Bool.noConfusion e
      | tail _ h' => exact setAll_mem m i l h'

theorem beq_false_of_lt : forall a b : Nat, a < b -> Nat.beq b a = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => beq_false_of_lt a b (Nat.lt_of_succ_lt_succ h)

theorem setAll_low (m : Nat -> Bool) (x : Nat) : forall l, (forall i, i ∈ l -> i < x) ->
    forall y, x <= y -> setAll m l y = m y
  | [], _, _, _ => rfl
  | a :: l, h, y, hy => by
    show updA (setAll m l) a true y = m y
    rw [updA_other _ a true y (beq_false_of_lt a y (Nat.lt_of_lt_of_le (h a (List.Mem.head l)) hy))]
    exact setAll_low m x l (fun i hi => h i (List.Mem.tail a hi)) y hy

section
variable (pr : Nat -> List Nat) (J : Nat -> Bool)

/-- Process block x: if it is marked and outside J, mark its predecessors. -/
def stepx (x : Nat) (m : Nat -> Bool) : Nat -> Bool :=
  match m x, J x with
  | true, false => setAll m (pr x)
  | true, true => m
  | false, true => m
  | false, false => m

/-- Process the blocks n - 1 down to 0. -/
def proc : Nat -> (Nat -> Bool) -> Nat -> Bool
  | 0, m => m
  | n + 1, m => proc n (stepx pr J n m)

theorem stepx_high (hpr : forall j i, i ∈ pr j -> i < j) (x : Nat) (m : Nat -> Bool) (y : Nat) (hy : x <= y) :
    stepx pr J x m y = m y := by
  unfold stepx
  cases m x with
  | true =>
    cases J x with
    | true => rfl
    | false => exact setAll_low m x (pr x) (hpr x) y hy
  | false =>
    cases J x with
    | true => rfl
    | false => rfl

theorem stepx_mono (x : Nat) (m : Nat -> Bool) (i : Nat) (h : m i = true) : stepx pr J x m i = true := by
  unfold stepx
  cases m x with
  | true =>
    cases J x with
    | true => exact h
    | false => exact setAll_mono m i h (pr x)
  | false =>
    cases J x with
    | true => exact h
    | false => exact h

theorem proc_high (hpr : forall j i, i ∈ pr j -> i < j) : forall n (m : Nat -> Bool) y, n <= y -> proc pr J n m y = m y
  | 0, _, _, _ => rfl
  | n + 1, m, y, hy => by
    show proc pr J n (stepx pr J n m) y = m y
    rw [proc_high hpr n _ y (Nat.le_of_succ_le hy)]
    exact stepx_high pr J hpr n m y (Nat.le_of_succ_le hy)

theorem proc_mono : forall n (m : Nat -> Bool) i, m i = true -> proc pr J n m i = true
  | 0, _, _, h => h
  | n + 1, m, i, h => proc_mono n _ i (stepx_mono pr J n m i h)

theorem proc_closed (hpr : forall j i, i ∈ pr j -> i < j) : forall n (m : Nat -> Bool) x, x < n ->
    proc pr J n m x = true -> J x = false -> forall i, i ∈ pr x -> proc pr J n m i = true
  | 0, _, x, h, _, _, _, _ => absurd h (Nat.not_lt_zero x)
  | n + 1, m, x, hx, hm, hj, i, hi => by
    cases Found.Pnp737.lt_succ_cases' x n hx with
    | inl hl => exact proc_closed hpr n _ x hl hm hj i hi
    | inr he =>
      subst he
      have h1 : proc pr J x (stepx pr J x m) x = stepx pr J x m x := proc_high pr J hpr x _ x (Nat.le_refl x)
      have h2 : stepx pr J x m x = m x := stepx_high pr J hpr x m x (Nat.le_refl x)
      have hmx : m x = true := h2 ▸ h1 ▸ hm
      have h3 : stepx pr J x m = setAll m (pr x) := by
        unfold stepx
        rw [hmx, hj]
      show proc pr J x (stepx pr J x m) i = true
      rw [h3]
      exact proc_mono pr J x _ i (setAll_mem m i (pr x) hi)

/-- The marked blocks in [a, a + n), in increasing order. -/
def listFrom (M : Nat -> Bool) : Nat -> Nat -> List Nat
  | _, 0 => []
  | a, n + 1 => match M a with
    | true => a :: listFrom M (a + 1) n
    | false => listFrom M (a + 1) n

theorem listFrom_closed (hpr : forall j i, i ∈ pr j -> i < j) (M : Nat -> Bool)
    (hM : forall x, M x = true -> J x = false -> forall i, i ∈ pr x -> M i = true) :
    forall n a (done : List Nat), (forall i, i < a -> M i = true -> i ∈ done) -> Closed pr J done (listFrom M a n)
  | 0, _, _, _ => True.intro
  | n + 1, a, done, hd => by
    unfold listFrom
    cases e : M a with
    | true =>
      refine And.intro (fun hj i hi => hd i (hpr a i hi) (hM a e hj i hi)) ?_
      refine listFrom_closed hpr M hM n (a + 1) (a :: done) (fun i hi hmi => ?_)
      cases Found.Pnp737.lt_succ_cases' i a hi with
      | inl hl => exact List.Mem.tail a (hd i hl hmi)
      | inr he => rw [he]; exact List.Mem.head done
    | false =>
      refine listFrom_closed hpr M hM n (a + 1) done (fun i hi hmi => ?_)
      cases Found.Pnp737.lt_succ_cases' i a hi with
      | inl hl => exact hd i hl hmi
      | inr he => rw [he, e] at hmi; exact Bool.noConfusion hmi

theorem listFrom_mem (M : Nat -> Bool) (j : Nat) (hj : M j = true) : forall n a, a <= j -> j < a + n -> j ∈ listFrom M a n
  | 0, a, ha, hn => absurd (Nat.lt_of_lt_of_le hn (Nat.le_of_eq (Nat.add_zero a))) (Nat.not_lt_of_le ha)
  | n + 1, a, ha, hn => by
    unfold listFrom
    cases Nat.eq_or_lt_of_le ha with
    | inl he =>
      subst he
      rw [hj]
      exact List.Mem.head _
    | inr hl =>
      have hn' : j < a + 1 + n := by rw [Nat.add_right_comm]; exact hn
      cases M a with
      | true => exact List.Mem.tail a (listFrom_mem M j hj n (a + 1) hl hn')
      | false => exact listFrom_mem M j hj n (a + 1) hl hn'

/-- The marks of the cone of j. -/
def coneM (j : Nat) : Nat -> Bool := proc pr J (j + 1) (updA (fun _ => false) j true)

theorem cone_top (hpr : forall j i, i ∈ pr j -> i < j) (j : Nat) : coneM pr J j j = true := by
  show proc pr J j (stepx pr J j (updA (fun _ => false) j true)) j = true
  rw [proc_high pr J hpr j _ j (Nat.le_refl j), stepx_high pr J hpr j _ j (Nat.le_refl j)]
  exact updA_same _ j true

theorem cone_closed (hpr : forall j i, i ∈ pr j -> i < j) (j x : Nat) (hm : coneM pr J j x = true)
    (hj : J x = false) (i : Nat) (hi : i ∈ pr x) : coneM pr J j i = true := by
  cases Nat.lt_or_ge x (j + 1) with
  | inl hl => exact proc_closed pr J hpr (j + 1) _ x hl hm hj i hi
  | inr hg =>
    have h1 : coneM pr J j x = updA (fun _ => false) j true x := proc_high pr J hpr (j + 1) _ x hg
    rw [h1, updA_other _ j true x (beq_false_of_lt j x hg)] at hm
    exact Bool.noConfusion hm

/-- Walking the cone of j in increasing order recomputes j. -/
theorem cone_memo {α : Type} (d : α) (F : Nat -> List α -> α) (g : Nat -> α) (hpr : forall j i, i ∈ pr j -> i < j)
    (j : Nat) (t : Nat -> α) :
    memo pr F J g (listFrom (coneM pr J j) 0 (j + 1)) t j = uJ d pr F J g j :=
  memo_ok d pr F J g hpr _ [] t
    (listFrom_closed pr J hpr (coneM pr J j) (cone_closed pr J hpr j) (j + 1) 0 [] (fun i hi => absurd hi (Nat.not_lt_zero i)))
    (fun i h => nomatch h) j
    (Or.inr (listFrom_mem (coneM pr J j) j (cone_top pr J hpr j) (j + 1) 0 (Nat.zero_le j)
      (by rw [Nat.zero_add]; exact Nat.lt_succ_self j)))

end

end Found.Pnp759

#print axioms Found.Pnp759.setAll_mono
#print axioms Found.Pnp759.setAll_mem
#print axioms Found.Pnp759.beq_false_of_lt
#print axioms Found.Pnp759.setAll_low
#print axioms Found.Pnp759.stepx_high
#print axioms Found.Pnp759.stepx_mono
#print axioms Found.Pnp759.proc_high
#print axioms Found.Pnp759.proc_mono
#print axioms Found.Pnp759.proc_closed
#print axioms Found.Pnp759.listFrom_closed
#print axioms Found.Pnp759.listFrom_mem
#print axioms Found.Pnp759.cone_top
#print axioms Found.Pnp759.cone_closed
#print axioms Found.Pnp759.cone_memo
