/-
  T330 piece 1899. found/Pnp1899 -- the extra cells avoid the item block (route (a)-2, PNP_MAP note
  91 progress 562, completeness step H9d1e25-9o): the cone step (cone_stepX, Pnp1895) asks that every
  position p of the item block [Q0, E) lie outside every extra cell cs placed over the item fields
  (hout, AllOut of Pnp1654). When every extra cell ends by Q0 or starts at or after E (BlkOut), this
  holds (blk_out); the condition is kept under adding a cell (blkOut_cons) and under appending
  (blkOut_app), so the table cells of the y copy (before Q0) and any cells after the block can be
  listed together.

  BlkOut, blk_out, blkOut_cons, blkOut_app.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1654

namespace Found.Pnp1899

set_option autoImplicit false

open Found.Pnp1654 (AllOut)

/-- Every cell ends by A or starts at or after E. -/
def BlkOut (A E : Nat) : List (Prod Nat (List Bool)) -> Prop
  | [] => True
  | d :: cs => (d.1 + d.2.length <= A \/ E <= d.1) /\ BlkOut A E cs

theorem blk_out (A E : Nat) : forall (cs : List (Prod Nat (List Bool))), BlkOut A E cs ->
    forall p, A <= p -> p < E -> AllOut p cs
  | [], _, _, _, _ => True.intro
  | d :: cs, h, p, h1, h2 => by
    refine ⟨?_, blk_out A E cs h.2 p h1 h2⟩
    cases h.1 with
    | inl ha => exact Or.inr (Nat.le_trans ha h1)
    | inr he => exact Or.inl (Nat.lt_of_lt_of_le h2 he)

theorem blkOut_cons (A E : Nat) (d : Prod Nat (List Bool)) (cs : List (Prod Nat (List Bool)))
    (hd : d.1 + d.2.length <= A \/ E <= d.1) (hc : BlkOut A E cs) : BlkOut A E (d :: cs) := ⟨hd, hc⟩

theorem blkOut_app (A E : Nat) : forall (cs ds : List (Prod Nat (List Bool))), BlkOut A E cs -> BlkOut A E ds ->
    BlkOut A E (cs ++ ds)
  | [], _, _, hd => hd
  | _ :: cs, ds, hc, hd => ⟨hc.1, blkOut_app A E cs ds hc.2 hd⟩

end Found.Pnp1899

#print axioms Found.Pnp1899.BlkOut
#print axioms Found.Pnp1899.blk_out
#print axioms Found.Pnp1899.blkOut_cons
#print axioms Found.Pnp1899.blkOut_app
