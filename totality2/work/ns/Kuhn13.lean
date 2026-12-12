/-
  ns/Kuhn13.lean — T37 goal NS-CN1c-3 (counting by injections): an injective map from a duplicate-free list into a
  list gives |l1| ≤ |l2|; maps both ways give |l1| = |l2|. The number of fixed points of τ in l (InvPar.fixC) is the
  length of the list of fixed points. Used to identify the boundary doors of the Kuhn triangulation of {0, …, M}ⁿ
  with the fully labelled simplices of the face x_{n−1} = M.
    len_le_inj, len_eq_inj, fixB, fixC_filter
  Lean 4 core plus ns/Kuhn10. Proofs by hand.
-/
import ns.Kuhn10

namespace Kuhn13
open Kuhn10 InvPar

section
variable {A B : Type}

/-- **Injective maps do not shrink.** -/
theorem len_le_inj (dec : DecidableEq B) (f : A → B) : ∀ (l1 : List A) (l2 : List B), ND l1 →
    (∀ x, x ∈ l1 → f x ∈ l2) → (∀ x y, x ∈ l1 → y ∈ l1 → f x = f y → x = y) → l1.length ≤ l2.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l1, l2, nd, hm, hi => by
    have ha : f a ∈ l2 := hm a (List.Mem.head _)
    have hlen := len_erase dec (f a) l2 ha
    have hm' : ∀ x, x ∈ l1 → f x ∈ erase1 dec (f a) l2 := fun x hx => by
      apply mem_erase_of dec (f a) (f x) l2 (hm x (List.Mem.tail _ hx))
      intro e
      have exa : x = a := hi x a (List.Mem.tail _ hx) (List.Mem.head _) e
      rw [exa] at hx
      exact nd.1 hx
    have hi' : ∀ x y, x ∈ l1 → y ∈ l1 → f x = f y → x = y := fun x y hx hy e =>
      hi x y (List.Mem.tail _ hx) (List.Mem.tail _ hy) e
    have ih := len_le_inj dec f l1 (erase1 dec (f a) l2) nd.2 hm' hi'
    rw [← hlen]
    exact Nat.succ_le_succ ih

/-- **Maps both ways give equal lengths.** -/
theorem len_eq_inj (decA : DecidableEq A) (decB : DecidableEq B) (f : A → B) (g : B → A) (l1 : List A)
    (l2 : List B) (n1 : ND l1) (n2 : ND l2)
    (hf : ∀ x, x ∈ l1 → f x ∈ l2) (hfi : ∀ x y, x ∈ l1 → y ∈ l1 → f x = f y → x = y)
    (hg : ∀ x, x ∈ l2 → g x ∈ l1) (hgi : ∀ x y, x ∈ l2 → y ∈ l2 → g x = g y → x = y) :
    l1.length = l2.length :=
  Nat.le_antisymm (len_le_inj decB f l1 l2 n1 hf hfi) (len_le_inj decA g l2 l1 n2 hg hgi)

/-- true when τ fixes x. -/
def fixB (dec : DecidableEq A) (τ : A → A) (x : A) : Bool :=
  match dec (τ x) x with
  | isTrue _ => true
  | isFalse _ => false

/-- **fixC is the number of fixed points.** -/
theorem fixC_filter (dec : DecidableEq A) (τ : A → A) : ∀ l : List A,
    fixC dec τ l = (filterL (fixB dec τ) l).length
  | [] => rfl
  | a :: l => by
    show fixC dec τ l + fb dec τ a = (filterL (fixB dec τ) (a :: l)).length
    cases h : dec (τ a) a with
    | isTrue hy =>
      have e : filterL (fixB dec τ) (a :: l) = a :: filterL (fixB dec τ) l := by
        show (match fixB dec τ a with
          | true => a :: filterL (fixB dec τ) l
          | false => filterL (fixB dec τ) l) = a :: filterL (fixB dec τ) l
        unfold fixB
        rw [h]
        all_goals rfl
      rw [e, fb_fix dec τ a hy, fixC_filter dec τ l]
      all_goals rfl
    | isFalse hn =>
      have e : filterL (fixB dec τ) (a :: l) = filterL (fixB dec τ) l := by
        show (match fixB dec τ a with
          | true => a :: filterL (fixB dec τ) l
          | false => filterL (fixB dec τ) l) = filterL (fixB dec τ) l
        unfold fixB
        rw [h]
        all_goals rfl
      rw [e, fb_nfix dec τ a hn, fixC_filter dec τ l]
      all_goals rfl

end

end Kuhn13

#print axioms Kuhn13.len_le_inj
#print axioms Kuhn13.len_eq_inj
#print axioms Kuhn13.fixB
#print axioms Kuhn13.fixC_filter
