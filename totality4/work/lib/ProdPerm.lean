/-
  lib/ProdPerm.lean — T46 shared library, cycle 214: a product (commutative monoid) is independent of the order of a distinct-element list.

    prodL f l          Π_{x∈l} f x   (product of LibSemi.CSemi)
    remN x l           remove the first x from l (Nat.beq)
    prod_rem           x ∈ l ⇒ Π l = f x · Π (remN x l)
    prod_dist_eq       Dist l, Dist m, same elements ⇒ Π_l f = Π_m f
    prod_map           Π_{map g l} f = Π_l (f ∘ g)
  (Preparation for Euler's theorem a^φ(n) ≡ 1: shuffling the list of units by multiplying by a keeps the product.)
  Lean 4 core only, no axioms.
-/
import lib.Distinct
import lib.BoolNat

namespace LibProdPerm
open LibSemi LibPoly LibBoolNat

variable {R : Type} (K : CSemi R)

def prodL (f : Nat → R) : List Nat → R
  | [] => K.one
  | a :: l => K.mul (f a) (prodL f l)

def remN (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: l => cond (Nat.beq a x) l (a :: remN x l)

theorem prod_rem (f : Nat → R) {x : Nat} : ∀ {l : List Nat}, x ∈ l → prodL K f l = K.mul (f x) (prodL K f (remN x l))
  | a :: l, h => by
    show K.mul (f a) (prodL K f l) = K.mul (f x) (prodL K f (cond (Nat.beq a x) l (a :: remN x l)))
    cases hb : Nat.beq a x
    · have hne := beq_ne hb
      have hx : x ∈ l := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ h' => exact h'
      show K.mul (f a) (prodL K f l) = K.mul (f x) (K.mul (f a) (prodL K f (remN x l)))
      rw [prod_rem f hx, ← K.mul_assoc, ← K.mul_assoc, K.mul_comm (f a) (f x)]
    · rw [beq_eq hb]; rfl

theorem mem_of_mem_rem {x y : Nat} : ∀ {l : List Nat}, y ∈ remN x l → y ∈ l
  | a :: l, h => by
    revert h
    show y ∈ cond (Nat.beq a x) l (a :: remN x l) → y ∈ a :: l
    cases Nat.beq a x
    · intro h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail a (mem_of_mem_rem h')
    · intro h; exact List.Mem.tail a h

theorem mem_rem {x y : Nat} (hne : y ≠ x) : ∀ {l : List Nat}, y ∈ l → y ∈ remN x l
  | a :: l, h => by
    show y ∈ cond (Nat.beq a x) l (a :: remN x l)
    cases hb : Nat.beq a x
    · cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail a (mem_rem hne h')
    · cases h with
      | head => exact absurd (beq_eq hb) hne
      | tail _ h' => exact h'

theorem dist_rem (x : Nat) : ∀ {l : List Nat}, Dist l → Dist (remN x l)
  | [], _ => trivial
  | a :: l, ⟨h1, h2⟩ => by
    show Dist (cond (Nat.beq a x) l (a :: remN x l))
    cases Nat.beq a x
    · exact ⟨fun b hb => h1 b (mem_of_mem_rem hb), dist_rem x h2⟩
    · exact h2

/-- If x occurs only once, it is absent after remN. -/
theorem ne_of_mem_rem {x y : Nat} : ∀ {l : List Nat}, Dist l → y ∈ remN x l → y ≠ x
  | a :: l, ⟨h1, h2⟩, h => by
    revert h
    show y ∈ cond (Nat.beq a x) l (a :: remN x l) → y ≠ x
    cases hb : Nat.beq a x
    · intro h
      cases h with
      | head => exact beq_ne hb
      | tail _ h' => exact ne_of_mem_rem h2 h'
    · intro h; rw [← beq_eq hb]; exact h1 y h

/-- **Products over two distinct-element lists with the same elements are equal.** -/
theorem prod_dist_eq (f : Nat → R) : ∀ (l m : List Nat), Dist l → Dist m →
    (∀ x, x ∈ l → x ∈ m) → (∀ x, x ∈ m → x ∈ l) → prodL K f l = prodL K f m
  | [], [], _, _, _, _ => rfl
  | [], b :: _, _, _, _, hml => absurd (hml b (List.Mem.head _)) (fun h => nomatch h)
  | a :: l, m, ⟨h1, h2⟩, hm, hlm, hml => by
    rw [prod_rem K f (hlm a (List.Mem.head _))]
    show K.mul (f a) (prodL K f l) = _
    rw [prod_dist_eq f l (remN a m) h2 (dist_rem a hm)
      (fun x hx => mem_rem (h1 x hx) (hlm x (List.Mem.tail a hx)))
      (fun x hx => by
        have hxm := mem_of_mem_rem hx
        have hne := ne_of_mem_rem hm hx
        cases hml x hxm with
        | head => exact absurd rfl hne
        | tail _ h' => exact h')]

theorem prod_map (f : Nat → R) (g : Nat → Nat) : ∀ l : List Nat, prodL K f (l.map g) = prodL K (fun x => f (g x)) l
  | [] => rfl
  | a :: l => by show K.mul (f (g a)) (prodL K f (l.map g)) = _; rw [prod_map f g l]; rfl

end LibProdPerm

#print axioms LibProdPerm.prod_dist_eq
#print axioms LibProdPerm.prod_map

#print axioms LibProdPerm.prod_rem
#print axioms LibProdPerm.mem_of_mem_rem
#print axioms LibProdPerm.mem_rem
#print axioms LibProdPerm.dist_rem
#print axioms LibProdPerm.ne_of_mem_rem
