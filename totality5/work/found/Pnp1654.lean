/-
  T330 piece 1654. found/Pnp1654 -- placing a list of pairwise disjoint cells (route (a)-2, PNP_MAP
  note 91 progress 297, completeness step H4b): the pointer tables of the witness (pc cells,
  predecessor cells, own cells, one per node and slot) are cells at scattered addresses. putAll cs g
  places the cells cs = [(address, bits), ...] over g; when the cells are pairwise disjoint (PD), each
  of them is carried by the result (readC), and g is kept at every position outside all cells
  (putAll_out). Together with Pnp1653 (the item fields placed under the table cells) this gives the
  honest witness as one bit function.

  Disj, AllD, PD, ElemC, AllOut, putAll; alld_elem, putAll_out, readC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1652

namespace Found.Pnp1654

set_option autoImplicit false

open Found.Pnp1652 (Agree putR agree_congr putR_out agree_putR)

/-- Two cells do not meet. -/
def Disj (c d : Prod Nat (List Bool)) : Prop := c.1 + c.2.length <= d.1 \/ d.1 + d.2.length <= c.1

/-- A cell meets none of a list. -/
def AllD (c : Prod Nat (List Bool)) : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | d :: cs => Disj c d /\ AllD c cs

/-- Pairwise disjoint cells. -/
def PD : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | c :: cs => AllD c cs /\ PD cs

/-- Membership of a cell. -/
def ElemC (c : Prod Nat (List Bool)) : List (Prod Nat (List Bool)) -> Prop
  | [] => False
  | d :: cs => d = c \/ ElemC c cs

/-- A position outside every cell. -/
def AllOut (p : Nat) : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | d :: cs => (p < d.1 \/ d.1 + d.2.length <= p) /\ AllOut p cs

/-- The cells placed over g, the first one on top. -/
def putAll : List (Prod Nat (List Bool)) -> (Nat -> Bool) -> Nat -> Bool
  | [], g => g
  | d :: cs, g => putR d.1 d.2 (putAll cs g)

theorem alld_elem (d c : Prod Nat (List Bool)) : forall cs, AllD d cs -> ElemC c cs -> Disj d c
  | [], _, h => nomatch h
  | e :: cs, hd, he => by
    cases he with
    | inl h => rw [<- h]; exact hd.1
    | inr h => exact alld_elem d c cs hd.2 h

theorem putAll_out (g : Nat -> Bool) (p : Nat) : forall cs, AllOut p cs -> putAll cs g p = g p
  | [], _ => rfl
  | d :: cs, h => by
    show putR d.1 d.2 (putAll cs g) p = g p
    rw [putR_out _ d.2 d.1 p h.1]
    exact putAll_out g p cs h.2

theorem readC (g : Nat -> Bool) (c : Prod Nat (List Bool)) : forall cs, PD cs -> ElemC c cs -> Agree (putAll cs g) c.1 c.2
  | [], _, h => nomatch h
  | d :: cs, hp, he => by
    show Agree (putR d.1 d.2 (putAll cs g)) c.1 c.2
    cases he with
    | inl h => rw [<- h]; exact agree_putR _ d.2 d.1
    | inr h =>
      have dj := alld_elem d c cs hp.1 h
      apply agree_congr (putAll cs g) _ c.2 c.1 _ (readC g c cs hp.2 h)
      intro p a b
      apply putR_out _ d.2 d.1 p
      cases dj with
      | inl v => exact Or.inr (Nat.le_trans v a)
      | inr v => exact Or.inl (Nat.lt_of_lt_of_le b v)

end Found.Pnp1654

#print axioms Found.Pnp1654.alld_elem
#print axioms Found.Pnp1654.putAll_out
#print axioms Found.Pnp1654.readC
