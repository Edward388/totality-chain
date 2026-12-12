/-
  lib/ListFilter.lean — T46 shared library: List.filter lemmas proved by hand (found twice outside lib/ in the
  2026-12-10 overlap survey: totality2 hodge/AlgSplit2·GcdHand, totality3 stmt/clay/IdAlg). The core simp lemmas
  for List.filter may use propext; these are axiom-free.
    filter_cons_t, filter_cons_f   one step of the filter
    filter_app       (a ++ b).filter p = a.filter p ++ b.filter p
    filter_all       q ⇒ p pointwise gives (l.filter q).all p = true
    filter_self      p true on l ⇒ l.filter p = l
    filter_none      p false on l ⇒ l.filter p = []
    filter_filter    (l.filter q).filter p = l.filter (fun x => q x && p x)
    filter_len       (l.filter p).length ≤ l.length
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibListFilter

variable {α : Type}

theorem filter_cons_t (p : α → Bool) (x : α) (l : List α) (h : p x = true) : (x :: l).filter p = x :: l.filter p := by
  show (match p x with | true => x :: l.filter p | false => l.filter p) = x :: l.filter p
  rw [h]

theorem filter_cons_f (p : α → Bool) (x : α) (l : List α) (h : p x = false) : (x :: l).filter p = l.filter p := by
  show (match p x with | true => x :: l.filter p | false => l.filter p) = l.filter p
  rw [h]

theorem filter_app (p : α → Bool) : ∀ (a b : List α), (a ++ b).filter p = a.filter p ++ b.filter p
  | [], _ => rfl
  | x :: a, b => by
    cases hp : p x with
    | true =>
      show (x :: (a ++ b)).filter p = _
      rw [filter_cons_t p x _ hp, filter_cons_t p x _ hp, filter_app p a b]; rfl
    | false =>
      show (x :: (a ++ b)).filter p = _
      rw [filter_cons_f p x _ hp, filter_cons_f p x _ hp, filter_app p a b]

theorem filter_all (q p : α → Bool) (hqp : ∀ x, q x = true → p x = true) :
    ∀ l : List α, (l.filter q).all p = true
  | [] => rfl
  | x :: l => by
    cases hq : q x with
    | true =>
      rw [filter_cons_t q x l hq]
      show (p x && (l.filter q).all p) = true
      rw [hqp x hq, filter_all q p hqp l]; rfl
    | false => rw [filter_cons_f q x l hq]; exact filter_all q p hqp l

theorem filter_self (p : α → Bool) : ∀ l : List α, (∀ x, List.Mem x l → p x = true) → l.filter p = l
  | [], _ => rfl
  | x :: l, h => by
    rw [filter_cons_t p x l (h x (List.Mem.head l)), filter_self p l (fun y hy => h y (List.Mem.tail x hy))]

theorem filter_none (p : α → Bool) : ∀ l : List α, (∀ x, List.Mem x l → p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: l, h => by
    rw [filter_cons_f p x l (h x (List.Mem.head l))]
    exact filter_none p l (fun y hy => h y (List.Mem.tail x hy))

theorem filter_filter (q p : α → Bool) : ∀ l : List α, (l.filter q).filter p = l.filter (fun x => q x && p x)
  | [] => rfl
  | x :: l => by
    cases hq : q x with
    | true =>
      rw [filter_cons_t q x l hq]
      cases hp : p x with
      | true =>
        rw [filter_cons_t p x _ hp, filter_cons_t (fun x => q x && p x) x l (by show (q x && p x) = true; rw [hq, hp]; rfl),
          filter_filter q p l]
      | false =>
        rw [filter_cons_f p x _ hp, filter_cons_f (fun x => q x && p x) x l (by show (q x && p x) = false; rw [hq, hp]; rfl),
          filter_filter q p l]
    | false =>
      rw [filter_cons_f q x l hq, filter_cons_f (fun x => q x && p x) x l (by show (q x && p x) = false; rw [hq]; rfl),
        filter_filter q p l]

theorem filter_len (p : α → Bool) : ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: l => by
    cases hp : p x with
    | true => rw [filter_cons_t p x l hp]; exact Nat.succ_le_succ (filter_len p l)
    | false => rw [filter_cons_f p x l hp]; exact Nat.le_succ_of_le (filter_len p l)

end LibListFilter

#print axioms LibListFilter.filter_cons_t
#print axioms LibListFilter.filter_cons_f
#print axioms LibListFilter.filter_app
#print axioms LibListFilter.filter_all
#print axioms LibListFilter.filter_self
#print axioms LibListFilter.filter_none
#print axioms LibListFilter.filter_filter
#print axioms LibListFilter.filter_len
