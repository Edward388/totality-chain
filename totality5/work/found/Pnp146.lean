/-
  T330 piece 146. found/Pnp146 -- the restricted DNF and the decoder of the matching switching
  lemma (proof complexity ladder, step 3: bounded-depth Frege).

  rmap r F keeps the terms of F consistent with the restriction r (as a pair list) and removes
  from them the pairs of r. The decoder dec reads a code (one mask per processed term, the
  answer indices, a budget of answers) and a hybrid matching H: the processed term is the first
  term of F contained in H (firstSub), its mask marks each pair as in r (0), in the path (1) or
  new (2); the new pairs are removed from H, and the queries of the restricted term are replayed
  (rp): a vertex already matched in the path is skipped, otherwise the next answer index picks
  the other end from the candidate list (vertices of the new pairs, then the list FV). At the
  end the output is H without the path. Proved here: firstSub_eq (the first contained term),
  mem_diffP, diffP_mem, selMask lemmas, rmap membership.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp145

namespace Found.Pnp146

open Found.Pnp115 (anyL mem_cons_cases beq_eq)
open Found.Pnp116 (mem_app mem_app_l mem_app_r)
open Found.Pnp133 (Cons)
open Found.Pnp139 (bsel usedP usedH)
open Found.Pnp141 (vtx memP subB consB allP)
open Found.Pnp142 (memP_mem memP_false subB_mem)

/-- Pairs of a not in b. -/
def diffP (a b : List (Nat × Nat)) : List (Nat × Nat) :=
  match a with
  | [] => []
  | x :: a' => bsel (memP x b) (diffP a' b) (x :: diffP a' b)

theorem mem_diffP (b : List (Nat × Nat)) (x : Nat × Nat) : forall a : List (Nat × Nat), x ∈ diffP a b -> x ∈ a /\ Not (x ∈ b)
  | [], h => nomatch h
  | y :: a, h => by
    have h' : x ∈ bsel (memP y b) (diffP a b) (y :: diffP a b) := h
    cases e : memP y b with
    | true =>
      rw [e] at h'
      have r := mem_diffP b x a h'
      exact And.intro (List.Mem.tail y r.1) r.2
    | false =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl q => rw [q]; exact And.intro (List.Mem.head a) (memP_false y b e)
      | inr h2 =>
        have r := mem_diffP b x a h2
        exact And.intro (List.Mem.tail y r.1) r.2

theorem diffP_mem (b : List (Nat × Nat)) (x : Nat × Nat) (hx : Not (x ∈ b)) : forall a : List (Nat × Nat), x ∈ a -> x ∈ diffP a b
  | [], h => nomatch h
  | y :: a, h => by
    show x ∈ bsel (memP y b) (diffP a b) (y :: diffP a b)
    cases mem_cons_cases h with
    | inl q =>
      rw [<- q]
      cases e : memP x b with
      | true => exact absurd (memP_mem x b e) hx
      | false => exact List.Mem.head _
    | inr h2 =>
      cases memP y b with
      | true => exact diffP_mem b x hx a h2
      | false => exact List.Mem.tail y (diffP_mem b x hx a h2)

/-- The restricted DNF. -/
def rmap (r : List (Nat × Nat)) : List (List (Nat × Nat)) -> List (List (Nat × Nat))
  | [] => []
  | t :: F => bsel (consB r t) (diffP t r :: rmap r F) (rmap r F)

/-- The pairs of t marked k. -/
def selMask (k : Nat) : List (Nat × Nat) -> List Nat -> List (Nat × Nat)
  | [], _ => []
  | _ :: _, [] => []
  | x :: t, b :: m => bsel (Nat.beq b k) (x :: selMask k t m) (selMask k t m)

theorem mem_selMask (k : Nat) (x : Nat × Nat) : forall (t : List (Nat × Nat)) (m : List Nat), x ∈ selMask k t m -> x ∈ t
  | [], _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | y :: t, b :: m, h => by
    have h' : x ∈ bsel (Nat.beq b k) (y :: selMask k t m) (selMask k t m) := h
    cases e : Nat.beq b k with
    | true =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl q => rw [q]; exact List.Mem.head t
      | inr h2 => exact List.Mem.tail y (mem_selMask k x t m h2)
    | false =>
      rw [e] at h'
      exact List.Mem.tail y (mem_selMask k x t m h')

/-- The first term of F contained in H. -/
def firstSub (H : List (Nat × Nat)) : List (List (Nat × Nat)) -> Option (List (Nat × Nat))
  | [] => none
  | t :: F => bsel (subB t H) (some t) (firstSub H F)

theorem firstSub_eq (H : List (Nat × Nat)) (t : List (Nat × Nat)) (ht : subB t H = true) (F2 : List (List (Nat × Nat))) :
    forall F1 : List (List (Nat × Nat)), (forall u, u ∈ F1 -> subB u H = false) -> firstSub H (F1 ++ t :: F2) = some t
  | [], _ => by
    show bsel (subB t H) (some t) (firstSub H F2) = some t
    rw [ht]
    rfl
  | u :: F1, h => by
    show bsel (subB u H) (some u) (firstSub H (F1 ++ t :: F2)) = some t
    rw [h u (List.Mem.head F1)]
    exact firstSub_eq H t ht F2 F1 (fun v hv => h v (List.Mem.tail u hv))

/-- Get by index with a default. -/
def getD {α : Type} (d : α) : List α -> Nat -> α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => getD d l n

/-- The pair formed by a queried vertex v and the answer u (pigeon first). -/
def mkPair (v u : Bool × Nat) : Nat × Nat := bsel v.1 (v.2, u.2) (u.2, v.2)

/-- Vertex v is matched in the path p. -/
def matchedB (v : Bool × Nat) (p : List (Nat × Nat)) : Bool := bsel v.1 (usedP p v.2) (usedH p v.2)

/-- Replay of the queries of a term: returns the new pairs (latest first), the unused answers
    and the remaining budget. -/
def rp (C : List (Bool × Nat)) : List (Bool × Nat) -> List (Nat × Nat) -> List (Nat × Nat) -> List Nat -> Nat ->
    List (Nat × Nat) × List Nat × Nat
  | [], _, nw, ans, b => (nw, ans, b)
  | _ :: _, _, nw, ans, 0 => (nw, ans, 0)
  | _ :: _, _, nw, [], b + 1 => (nw, [], b + 1)
  | v :: vs, p, nw, a :: ans, b + 1 =>
      bsel (matchedB v (nw ++ p)) (rp C vs p nw (a :: ans) (b + 1))
        (rp C vs p (mkPair v (getD (true, 0) C a) :: nw) ans b)

/-- The decoder. -/
def dec (F : List (List (Nat × Nat))) (FV : List (Bool × Nat)) :
    List (List Nat) -> List (Nat × Nat) -> List (Nat × Nat) -> List Nat -> Nat -> List (Nat × Nat)
  | [], H, p, _, _ => diffP H p
  | mk :: masks, H, p, ans, b =>
    match firstSub H F with
    | none => []
    | some t0 =>
      let sg := selMask 2 t0 mk
      let tau := diffP t0 (selMask 0 t0 mk)
      let res := rp (vtx sg ++ FV) (vtx tau) p [] ans b
      dec F FV masks (res.1 ++ diffP H sg) (res.1 ++ p) res.2.1 res.2.2

end Found.Pnp146

#print axioms Found.Pnp146.mem_diffP
#print axioms Found.Pnp146.diffP_mem
#print axioms Found.Pnp146.mem_selMask
#print axioms Found.Pnp146.firstSub_eq
