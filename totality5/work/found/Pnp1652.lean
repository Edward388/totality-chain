/-
  T330 piece 1652. found/Pnp1652 -- placing cells on a bit function (route (a)-2, PNP_MAP note 91
  progress 295, completeness step H3): Agree f pos r says that f carries the bits of r from pos on.
  The reader then returns rA r acc (rdF_agree, rA of Pnp1294 = reversed r before acc), so a cell whose
  read value must be l is placed as rA l [] (cell_val: rdF f pos |l| [] = l). putR pos r g overwrites
  g by r from pos on (agree_putR) and keeps g outside (putR_out), and Agree only looks at the cells
  it covers (agree_congr), so cells placed one over another keep their values when they do not meet.

  Agree, putR; rdF_agree, agree_congr, agree_putR, putR_out, cell_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1651
import found.Pnp1294
import found.Pnp1305

namespace Found.Pnp1652

set_option autoImplicit false

open Found.Pnp1294 (rA rA_rA len_rA app_nil2)
open Found.Pnp1651 (rdF)

/-- f carries the bits of r from pos on. -/
def Agree (f : Nat -> Bool) : Nat -> List Bool -> Prop
  | _, [] => True
  | pos, c :: r => f pos = c /\ Agree f (pos + 1) r

/-- g overwritten by r from pos on. -/
def putR : Nat -> List Bool -> (Nat -> Bool) -> Nat -> Bool
  | _, [], g, p => g p
  | pos, c :: r, g, p => match Nat.beq p pos with
    | true => c
    | false => putR (pos + 1) r g p

theorem rdF_agree (f : Nat -> Bool) : forall (r : List Bool) (pos : Nat) (acc : List Bool), Agree f pos r ->
    rdF f pos r.length acc = rA r acc
  | [], _, _, _ => rfl
  | c :: r, pos, acc, h => by
    show rdF f (pos + 1) r.length (f pos :: acc) = rA r (c :: acc)
    rw [h.1]
    exact rdF_agree f r (pos + 1) (c :: acc) h.2

theorem agree_congr (f g : Nat -> Bool) : forall (r : List Bool) (pos : Nat),
    (forall p, pos <= p -> p < pos + r.length -> g p = f p) -> Agree f pos r -> Agree g pos r
  | [], _, _, _ => True.intro
  | _ :: r, pos, he, h =>
    ⟨(he pos (Nat.le_refl pos) (Nat.lt_succ_of_le (Nat.le_add_right pos r.length))).trans h.1,
      agree_congr f g r (pos + 1) (fun p a b => he p (Nat.le_of_succ_le a)
        (Nat.lt_of_lt_of_le b (Nat.le_of_eq (Nat.succ_add pos r.length)))) h.2⟩

theorem putR_out (g : Nat -> Bool) : forall (r : List Bool) (pos p : Nat), (p < pos \/ pos + r.length <= p) ->
    putR pos r g p = g p
  | [], _, _, _ => rfl
  | c :: r, pos, p, h => by
    have hne : Nat.beq p pos = false := by
      cases h with
      | inl v => exact Found.Pnp1305.nb_lt _ _ v
      | inr v => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right pos r.length)) v)
    show (match Nat.beq p pos with
      | true => c
      | false => putR (pos + 1) r g p) = g p
    rw [hne]
    apply putR_out g r (pos + 1) p
    cases h with
    | inl v => exact Or.inl (Nat.lt_succ_of_lt v)
    | inr v => exact Or.inr (Nat.le_trans (Nat.le_of_eq (Found.Pnp1651.succ_add' pos r.length).symm) v)

theorem agree_putR (g : Nat -> Bool) : forall (r : List Bool) (pos : Nat), Agree (putR pos r g) pos r
  | [], _ => True.intro
  | c :: r, pos => by
    refine ⟨?_, ?_⟩
    · show (match Nat.beq pos pos with
        | true => c
        | false => putR (pos + 1) r g pos) = c
      rw [Found.Pnp20.beq_refl' pos]
    · apply agree_congr (putR (pos + 1) r g) (putR pos (c :: r) g) r (pos + 1) _ (agree_putR g r (pos + 1))
      intro p hp _
      show (match Nat.beq p pos with
        | true => c
        | false => putR (pos + 1) r g p) = putR (pos + 1) r g p
      rw [Found.Pnp1305.nb_gt _ _ hp]

/-- A cell placed as rA l [] is read back as l. -/
theorem cell_val (f : Nat -> Bool) (pos : Nat) (l : List Bool) (h : Agree f pos (rA l [])) :
    rdF f pos l.length [] = l := by
  have e1 : (rA l []).length = l.length := (len_rA l []).trans (Nat.add_zero _)
  rw [<- e1, rdF_agree f (rA l []) pos [] h, rA_rA, app_nil2]
  rfl

end Found.Pnp1652

#print axioms Found.Pnp1652.rdF_agree
#print axioms Found.Pnp1652.agree_congr
#print axioms Found.Pnp1652.putR_out
#print axioms Found.Pnp1652.agree_putR
#print axioms Found.Pnp1652.cell_val
