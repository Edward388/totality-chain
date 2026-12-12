/-
  T330 piece 444. found/Pnp444 -- short and long paths of a decision tree (route W, algorithmic
  side: the regions of the switching algorithm of Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  For a decision tree T and k, longT k T lists the paths of T truncated after k queries that do not
  end at a leaf (each as a term of exactly k literals, long_len), and shortT c k T the paths of
  length at most k that end at a c-leaf (short_len). An assignment satisfying no long term lies in
  the region of the short paths, where T is computed by the width-k DNF shortT true k T
  (short_eval; IMP's S(phi,k) in the region T(phi,k) = not longT). An assignment satisfying a long
  term follows that path for k steps, so at most one long term holds (long_excl).
    * longA, longT, shortA, shortT, long_len, short_len, short_evalC, short_eval, and_false', lit_cons, long_excl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp443
import found.Pnp375

namespace Found.Pnp444

open Found.RootComp (Lit evalLit)
open Found.Pnp337 (Term DNF evalTerm evalDNF)
open Found.Pnp339 (DT evalDT)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp375 (eqBo leafD evalDNF_app evalDNF_cons paths_eval)
open Found.Pnp115 (mem_cons_cases)

/-- Paths truncated after k queries that do not end at a leaf (recursion on the tree first). -/
def longA : DT -> Nat -> DNF
  | .leaf _, _ => []
  | .node _ _ _, 0 => [[]]
  | .node v l r, k + 1 => (longA l k).map (List.cons (false, v)) ++ (longA r k).map (List.cons (true, v))

def longT (k : Nat) (T : DT) : DNF := longA T k

/-- Paths of length at most k ending at a c-leaf (recursion on the tree first). -/
def shortA (c : Bool) : DT -> Nat -> DNF
  | .leaf b, _ => leafD b c
  | .node _ _ _, 0 => []
  | .node v l r, k + 1 => (shortA c l k).map (List.cons (false, v)) ++ (shortA c r k).map (List.cons (true, v))

def shortT (c : Bool) (k : Nat) (T : DT) : DNF := shortA c T k

theorem long_len : forall (k : Nat) (T : DT) (t : Term), t ∈ longT k T -> t.length = k
  | _, .leaf _, _, h => nomatch h
  | 0, .node _ _ _, t, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; rfl
    | inr h' => exact nomatch h'
  | k + 1, .node v l r, t, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h1
      rw [e]; exact congrArg Nat.succ (long_len k l t' ht')
    | inr h2 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h2
      rw [e]; exact congrArg Nat.succ (long_len k r t' ht')

theorem leaf_len (b c : Bool) (t : Term) (k : Nat) (h : t ∈ leafD b c) : t.length <= k := by
  cases b <;> cases c
  · cases mem_cons_cases h with
    | inl e => rw [e]; exact Nat.zero_le k
    | inr h' => exact nomatch h'
  · exact nomatch h
  · exact nomatch h
  · cases mem_cons_cases h with
    | inl e => rw [e]; exact Nat.zero_le k
    | inr h' => exact nomatch h'

theorem short_len (c : Bool) : forall (k : Nat) (T : DT) (t : Term), t ∈ shortT c k T -> t.length <= k
  | k, .leaf b, t, h => leaf_len b c t k h
  | 0, .node _ _ _, _, h => nomatch h
  | k + 1, .node v l r, t, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h1
      rw [e]; exact Nat.succ_le_succ (short_len c k l t' ht')
    | inr h2 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h2
      rw [e]; exact Nat.succ_le_succ (short_len c k r t' ht')

/-- Outside the long paths, the short c-paths decide whether T takes the value c. -/
theorem short_evalC (a : Nat -> Bool) (c : Bool) : forall (k : Nat) (T : DT),
    evalDNF a (longT k T) = false -> evalDNF a (shortT c k T) = eqBo (evalDT a T) c
  | _, .leaf b, _ => by
    show evalDNF a (leafD b c) = eqBo b c
    exact paths_eval a c (.leaf b)
  | 0, .node _ _ _, h => by
    have h' : (evalTerm a [] || evalDNF a []) = false := h
    cases h'
  | k + 1, .node v l r, h => by
    have h' : evalDNF a ((longT k l).map (List.cons (false, v)) ++ (longT k r).map (List.cons (true, v))) = false := h
    rw [evalDNF_app, evalDNF_cons, evalDNF_cons] at h'
    show evalDNF a ((shortT c k l).map (List.cons (false, v)) ++ (shortT c k r).map (List.cons (true, v)))
      = eqBo (match a v with
        | true => evalDT a r
        | false => evalDT a l) c
    rw [evalDNF_app, evalDNF_cons, evalDNF_cons]
    have h2 : ((!(a v)) && evalDNF a (longT k l) || (a v && evalDNF a (longT k r))) = false := h'
    show ((!(a v)) && evalDNF a (shortT c k l) || (a v && evalDNF a (shortT c k r))) = _
    cases e : a v with
    | true =>
      rw [e] at h2
      have hr : evalDNF a (longT k r) = false := h2
      show evalDNF a (shortT c k r) = eqBo (evalDT a r) c
      exact short_evalC a c k r hr
    | false =>
      rw [e] at h2
      have hl : evalDNF a (longT k l) = false := by
        cases e2 : evalDNF a (longT k l) with
        | false => rfl
        | true => rw [e2] at h2; cases h2
      show (evalDNF a (shortT c k l) || false) = eqBo (evalDT a l) c
      rw [short_evalC a c k l hl]
      cases eqBo (evalDT a l) c <;> rfl

/-- In the region of the short paths, T is the width-k DNF of its short 1-paths. -/
theorem short_eval (a : Nat -> Bool) (k : Nat) (T : DT) (h : evalDNF a (longT k T) = false) :
    evalDNF a (shortT true k T) = evalDT a T := by
  rw [short_evalC a true k T h]
  cases evalDT a T <;> rfl

theorem and_false' : forall b : Bool, (b && false) = false
  | true => rfl
  | false => rfl

theorem lit_cons (a : Nat -> Bool) (l : Lit) (t : Term) : evalTerm a (l :: t) = (evalLit a l && evalTerm a t) := rfl

/-- Two satisfied long terms of T are equal. -/
theorem long_excl (a : Nat -> Bool) : forall (k : Nat) (T : DT) (t1 t2 : Term), t1 ∈ longT k T -> t2 ∈ longT k T ->
    evalTerm a t1 = true -> evalTerm a t2 = true -> t1 = t2
  | _, .leaf _, _, _, h1, _, _, _ => nomatch h1
  | 0, .node _ _ _, t1, t2, h1, h2, _, _ => by
    cases mem_cons_cases h1 with
    | inl e1 =>
      cases mem_cons_cases h2 with
      | inl e2 => rw [e1, e2]
      | inr h' => exact nomatch h'
    | inr h' => exact nomatch h'
  | k + 1, .node v l r, t1, t2, h1, h2, s1, s2 => by
    cases mem_app_inv _ _ h1 with
    | inl m1 =>
      obtain ⟨u1, hu1, e1⟩ := mem_map_inv _ _ t1 m1
      rw [e1, lit_cons] at s1
      cases mem_app_inv _ _ h2 with
      | inl m2 =>
        obtain ⟨u2, hu2, e2⟩ := mem_map_inv _ _ t2 m2
        rw [e2, lit_cons] at s2
        have a1 : evalTerm a u1 = true := by
          cases e : evalTerm a u1 with
          | true => rfl
          | false => rw [e, and_false'] at s1; cases s1
        have a2 : evalTerm a u2 = true := by
          cases e : evalTerm a u2 with
          | true => rfl
          | false => rw [e, and_false'] at s2; cases s2
        rw [e1, e2, long_excl a k l u1 u2 hu1 hu2 a1 a2]
      | inr m2 =>
        obtain ⟨u2, _, e2⟩ := mem_map_inv _ _ t2 m2
        rw [e2, lit_cons] at s2
        have q1 : (!(a v)) = true := by
          cases e : (!(a v)) with
          | true => rfl
          | false =>
            have s1' : ((!(a v)) && evalTerm a u1) = true := s1
            rw [e] at s1'; cases s1'
        have q2 : a v = true := by
          cases e : a v with
          | true => rfl
          | false =>
            have s2' : (a v && evalTerm a u2) = true := s2
            rw [e] at s2'; cases s2'
        rw [q2] at q1; cases q1
    | inr m1 =>
      obtain ⟨u1, hu1, e1⟩ := mem_map_inv _ _ t1 m1
      rw [e1, lit_cons] at s1
      cases mem_app_inv _ _ h2 with
      | inl m2 =>
        obtain ⟨u2, _, e2⟩ := mem_map_inv _ _ t2 m2
        rw [e2, lit_cons] at s2
        have q1 : a v = true := by
          cases e : a v with
          | true => rfl
          | false =>
            have s1' : (a v && evalTerm a u1) = true := s1
            rw [e] at s1'; cases s1'
        have q2 : (!(a v)) = true := by
          cases e : (!(a v)) with
          | true => rfl
          | false =>
            have s2' : ((!(a v)) && evalTerm a u2) = true := s2
            rw [e] at s2'; cases s2'
        rw [q1] at q2; cases q2
      | inr m2 =>
        obtain ⟨u2, hu2, e2⟩ := mem_map_inv _ _ t2 m2
        rw [e2, lit_cons] at s2
        have a1 : evalTerm a u1 = true := by
          cases e : evalTerm a u1 with
          | true => rfl
          | false => rw [e, and_false'] at s1; cases s1
        have a2 : evalTerm a u2 = true := by
          cases e : evalTerm a u2 with
          | true => rfl
          | false => rw [e, and_false'] at s2; cases s2
        rw [e1, e2, long_excl a k r u1 u2 hu1 hu2 a1 a2]

end Found.Pnp444

#print axioms Found.Pnp444.long_len
#print axioms Found.Pnp444.leaf_len
#print axioms Found.Pnp444.short_len
#print axioms Found.Pnp444.short_evalC
#print axioms Found.Pnp444.short_eval
#print axioms Found.Pnp444.and_false'
#print axioms Found.Pnp444.lit_cons
#print axioms Found.Pnp444.long_excl
