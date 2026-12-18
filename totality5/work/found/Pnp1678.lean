/-
  T330 piece 1678. found/Pnp1678 -- table cells at slot positions (route (a)-2, PNP_MAP note 91
  progress 327, completeness step H6j): the honest table cells sit at positions E * a (slot positions
  2^e (r + 2^t j), Pnp1349 ptr_val) with width at most E. sc E L places the values l of the pairs
  (a, l) of L at E * a (stored reversed, as tab_cell of Pnp1655 reads them). With distinct keys a the
  cells are pairwise disjoint (sc_pd); a pair of L gives a cell of sc E L (sc_elem); a position at or
  above E (a + 1) for every key is outside all cells (sc_out). mix_inj: r + M j determines r < M and j.

  sc, NeA, DistA, WdA, LeA, mul_disj, cell_disj, sc_alld, sc_pd, sc_elem, sc_out, mix_lt, mix_inj.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1655
import found.Pnp101

namespace Found.Pnp1678

set_option autoImplicit false

open Found.Pnp1294 (rA)
open Found.Pnp1653 (len_rA0)
open Found.Pnp1654 (Disj AllD PD ElemC AllOut)

/-- Values l at positions E * a, stored reversed. -/
def sc (E : Nat) : List (Prod Nat (List Bool)) -> List (Prod Nat (List Bool))
  | [] => []
  | d :: L => (E * d.1, rA d.2 []) :: sc E L

/-- The key a differs from every key of L. -/
def NeA (a : Nat) : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | d :: L => Not (a = d.1) /\ NeA a L

/-- Distinct keys. -/
def DistA : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | d :: L => NeA d.1 L /\ DistA L

/-- Every value has width at most E. -/
def WdA (E : Nat) : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | d :: L => d.2.length <= E /\ WdA E L

/-- Every cell ends at or below p. -/
def LeA (E p : Nat) : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | d :: L => E * (d.1 + 1) <= p /\ LeA E p L

theorem mul_disj (E a a' : Nat) (l : List Bool) (h : a < a') (hl : l.length <= E) : E * a + l.length <= E * a' :=
  Nat.le_trans (Nat.add_le_add_left hl _) (Nat.mul_le_mul_left E (Nat.succ_le_of_lt h))

theorem cell_disj (E a a' : Nat) (l l' : List Bool) (hne : Not (a = a')) (hl : l.length <= E) (hl' : l'.length <= E) :
    Disj (E * a, rA l []) (E * a', rA l' []) := by
  show E * a + (rA l []).length <= E * a' \/ E * a' + (rA l' []).length <= E * a
  rw [len_rA0, len_rA0]
  cases Nat.lt_or_ge a a' with
  | inl lt => exact Or.inl (mul_disj E a a' l lt hl)
  | inr ge =>
    cases Nat.eq_or_lt_of_le ge with
    | inl e => exact absurd e.symm hne
    | inr lt => exact Or.inr (mul_disj E a' a l' lt hl')

theorem sc_alld (E a : Nat) (l : List Bool) (hl : l.length <= E) :
    forall L, NeA a L -> WdA E L -> AllD (E * a, rA l []) (sc E L)
  | [], _, _ => trivial
  | d :: L, hn, hw => ⟨cell_disj E a d.1 l d.2 hn.1 hl hw.1, sc_alld E a l hl L hn.2 hw.2⟩

theorem sc_pd (E : Nat) : forall L, DistA L -> WdA E L -> PD (sc E L)
  | [], _, _ => trivial
  | d :: L, hd, hw => ⟨sc_alld E d.1 d.2 hw.1 L hd.1 hw.2, sc_pd E L hd.2 hw.2⟩

theorem sc_elem (E : Nat) (a : Nat) (l : List Bool) : forall L, ElemC (a, l) L -> ElemC (E * a, rA l []) (sc E L)
  | [], h => h
  | d :: L, h => by
    cases h with
    | inl e => rw [e]; exact Or.inl rfl
    | inr h' => exact Or.inr (sc_elem E a l L h')

theorem sc_out (E p q : Nat) (hq : p <= q) : forall L, WdA E L -> LeA E p L -> AllOut q (sc E L)
  | [], _, _ => trivial
  | d :: L, hw, hle => by
    refine ⟨Or.inr ?_, sc_out E p q hq L hw.2 hle.2⟩
    show E * d.1 + (rA d.2 []).length <= q
    rw [len_rA0]
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hw.1 _) hle.1) hq

theorem mix_lt (M r j : Nat) (hr : r < M) : r + M * j < M * (j + 1) := Nat.add_lt_add_right hr (M * j) |>
  fun h => by rw [Nat.add_comm M (M * j)] at h; exact h

theorem mix_inj (M r r' j j' : Nat) (hr : r < M) (hr' : r' < M) (h : r + M * j = r' + M * j') : r = r' /\ j = j' := by
  have hj : j = j' := by
    cases Nat.lt_or_ge j j' with
    | inl lt =>
      exfalso
      have a := mix_lt M r j hr
      have b : M * (j + 1) <= r' + M * j' :=
        Nat.le_trans (Nat.mul_le_mul_left M (Nat.succ_le_of_lt lt)) (Nat.le_add_left _ _)
      rw [h] at a; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le a b)
    | inr ge =>
      cases Nat.eq_or_lt_of_le ge with
      | inl e => exact e.symm
      | inr lt =>
        exfalso
        have a := mix_lt M r' j' hr'
        have b : M * (j' + 1) <= r + M * j :=
          Nat.le_trans (Nat.mul_le_mul_left M (Nat.succ_le_of_lt lt)) (Nat.le_add_left _ _)
        rw [<- h] at a; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le a b)
  refine ⟨?_, hj⟩
  rw [hj] at h
  have h' : M * j' + r = M * j' + r' := by rw [Nat.add_comm _ r, Nat.add_comm _ r']; exact h
  exact Found.Pnp101.add_cancel_l_eq h'

end Found.Pnp1678

#print axioms Found.Pnp1678.mul_disj
#print axioms Found.Pnp1678.cell_disj
#print axioms Found.Pnp1678.sc_alld
#print axioms Found.Pnp1678.sc_pd
#print axioms Found.Pnp1678.sc_elem
#print axioms Found.Pnp1678.sc_out
#print axioms Found.Pnp1678.mix_lt
#print axioms Found.Pnp1678.mix_inj
