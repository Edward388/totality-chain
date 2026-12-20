/-
  T330 piece 2081. found/Pnp2081 -- the cone without its root (route (a)-2, concrete checker H10 step (v),
  PNP_MAP note 91 progress 701): a block whose node is a given (J) node cannot put its own node among the
  cone items, since the item check excludes the given nodes. The cone without its root, cX pr J j, is the
  cone of j for the given-node marks with j switched off (offR), with j removed (rmv). Its entries are not
  given nodes (cX_off), are positive when node 0 is given (cX_pos), increase (cX_inc), are closed under
  predecessors up to given nodes (cX_closed), and cover the predecessors of the root (cX_root).

  beq_self, offR, rmv, ge_mono, inc_ge, ge_rmv, inc_rmv, mem_rmv, rmv_mem, cX, off_ne, off_self, cX_off, cX_pos, cX_inc, cX_closed, cX_root.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1732
import found.Pnp2075

namespace Found.Pnp2081

set_option autoImplicit false

open Found.Pnp1281 (coneL)
open Found.Pnp1726 (IncL)
open Found.Pnp1731 (AllGe)

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- The given-node marks with node j switched off. -/
def offR (J : Nat -> Bool) (j : Nat) (u : Nat) : Bool :=
  match Nat.beq u j with
  | true => false
  | false => J u

/-- The list with every entry equal to v removed. -/
def rmv (v : Nat) : List Nat -> List Nat
  | [] => []
  | a :: l =>
    match Nat.beq a v with
    | true => rmv v l
    | false => a :: rmv v l

theorem ge_mono (n m : Nat) (h : n <= m) : forall l : List Nat, AllGe m l -> AllGe n l
  | [], _ => trivial
  | _ :: l, hl => ⟨Nat.le_trans h hl.1, ge_mono n m h l hl.2⟩

theorem inc_ge : forall (a : Nat) (l : List Nat), IncL (a :: l) -> AllGe (a + 1) l
  | _, [], _ => trivial
  | a, b :: l, h => ⟨h.1, ge_mono (a + 1) (b + 1) (Nat.succ_le_succ (Nat.le_of_lt h.1)) l (inc_ge b l h.2)⟩

theorem ge_rmv (n v : Nat) : forall l : List Nat, AllGe n l -> AllGe n (rmv v l)
  | [], _ => trivial
  | a :: l, h => by
    show AllGe n (match Nat.beq a v with | true => rmv v l | false => a :: rmv v l)
    cases Nat.beq a v with
    | true => exact ge_rmv n v l h.2
    | false => exact ⟨h.1, ge_rmv n v l h.2⟩

theorem inc_rmv (v : Nat) : forall l : List Nat, IncL l -> IncL (rmv v l)
  | [], _ => trivial
  | a :: l, h => by
    have hl : IncL l := by
      cases l with
      | nil => trivial
      | cons _ _ => exact h.2
    have ih := inc_rmv v l hl
    show IncL (match Nat.beq a v with | true => rmv v l | false => a :: rmv v l)
    cases Nat.beq a v with
    | true => exact ih
    | false => exact Found.Pnp1731.inc_cons a (rmv v l) ih (ge_rmv (a + 1) v l (inc_ge a l h))

theorem mem_rmv (v x : Nat) : forall l : List Nat, x ∈ rmv v l -> x ∈ l /\ Not (x = v)
  | [], hx => nomatch hx
  | a :: l, hx => by
    have hx' : x ∈ (match Nat.beq a v with | true => rmv v l | false => a :: rmv v l) := hx
    cases e : Nat.beq a v with
    | true =>
      rw [e] at hx'
      have r := mem_rmv v x l hx'
      exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      rw [e] at hx'
      cases hx' with
      | head => exact ⟨List.Mem.head _, fun hv => by rw [hv, beq_self] at e; exact Bool.noConfusion e⟩
      | tail _ t =>
        have r := mem_rmv v x l t
        exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem rmv_mem (v x : Nat) (hv : Not (x = v)) : forall l : List Nat, x ∈ l -> x ∈ rmv v l
  | [], hx => nomatch hx
  | a :: l, hx => by
    show x ∈ (match Nat.beq a v with | true => rmv v l | false => a :: rmv v l)
    cases hx with
    | head =>
      cases e : Nat.beq x v with
      | true => exact absurd (Nat.eq_of_beq_eq_true e) hv
      | false => exact List.Mem.head _
    | tail _ t =>
      cases Nat.beq a v with
      | true => exact rmv_mem v x hv l t
      | false => exact List.Mem.tail _ (rmv_mem v x hv l t)

/-- The cone of j without its root, for the marks with j switched off. -/
def cX (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : List Nat := rmv j (coneL pr (offR J j) j)

theorem off_ne (J : Nat -> Bool) (j u : Nat) (hu : Not (u = j)) : offR J j u = J u := by
  show (match Nat.beq u j with | true => false | false => J u) = J u
  cases e : Nat.beq u j with
  | true => exact absurd (Nat.eq_of_beq_eq_true e) hu
  | false => rfl

theorem off_self (J : Nat -> Bool) (j : Nat) : offR J j j = false := by
  show (match Nat.beq j j with | true => false | false => J j) = false
  rw [beq_self]

theorem cX_off (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (x : Nat) (hx : x ∈ cX pr J j) : J x = false := by
  have m := mem_rmv j x _ hx
  have o := (Found.Pnp1730.cone_closed pr (offR J j) j hpr (off_self J j) x m.1).1
  rw [off_ne J j x m.2] at o
  exact o

theorem cX_pos (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (h0 : J 0 = true) (x : Nat) (hx : x ∈ cX pr J j) : 0 < x := by
  have o := cX_off pr J j hpr x hx
  cases x with
  | zero => rw [h0] at o; exact Bool.noConfusion o
  | succ _ => exact Nat.zero_lt_succ _

theorem cX_inc (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : IncL (cX pr J j) :=
  inc_rmv j _ (Found.Pnp1731.cone_inc pr (offR J j) j)

theorem cX_closed (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (x : Nat) (hx : x ∈ cX pr J j) (u : Nat) (hu : u ∈ pr x) : J u = true \/ u ∈ cX pr J j := by
  have m := mem_rmv j x _ hx
  have xl : x < j := Nat.lt_of_le_of_ne (Found.Pnp2075.cone_le pr (offR J j) j hpr x m.1) m.2
  have un : Not (u = j) := fun e => Nat.lt_irrefl j (Nat.lt_trans (e ▸ hpr x u hu) xl)
  cases (Found.Pnp1730.cone_closed pr (offR J j) j hpr (off_self J j) x m.1).2 u hu with
  | inl a => rw [off_ne J j u un] at a; exact Or.inl a
  | inr a => exact Or.inr (rmv_mem j u un _ a)

theorem cX_root (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (u : Nat) (hu : u ∈ pr j) : J u = true \/ u ∈ cX pr J j := by
  have hj : j ∈ coneL pr (offR J j) j := Found.Pnp1281.need_cone pr _ j hpr j Found.Pnp1280.Need.root
  have un : Not (u = j) := fun e => Nat.lt_irrefl j (e ▸ hpr j u hu)
  cases (Found.Pnp1730.cone_closed pr (offR J j) j hpr (off_self J j) j hj).2 u hu with
  | inl a => rw [off_ne J j u un] at a; exact Or.inl a
  | inr a => exact Or.inr (rmv_mem j u un _ a)

end Found.Pnp2081

#print axioms Found.Pnp2081.beq_self
#print axioms Found.Pnp2081.ge_mono
#print axioms Found.Pnp2081.inc_ge
#print axioms Found.Pnp2081.ge_rmv
#print axioms Found.Pnp2081.inc_rmv
#print axioms Found.Pnp2081.mem_rmv
#print axioms Found.Pnp2081.rmv_mem
#print axioms Found.Pnp2081.off_ne
#print axioms Found.Pnp2081.off_self
#print axioms Found.Pnp2081.cX_off
#print axioms Found.Pnp2081.cX_pos
#print axioms Found.Pnp2081.cX_inc
#print axioms Found.Pnp2081.cX_closed
#print axioms Found.Pnp2081.cX_root
