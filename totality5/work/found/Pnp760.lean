/-
  T330 piece 760. found/Pnp760 -- circuits as descriptions of witnesses (route (a)-3, step (a3-1):
  the circuit form of the easy-witness half of the Williams frame Pnp667).

  A circuit with an output wire is written as a bit string (encD: unary numbers, three tag bits per
  formula node, a continue bit per gate; written with an accumulator, so no list associativity is
  needed) and read back with fuel equal to the length of the string (decD_encD: decD (encD C o) =
  some (C, o)). The witness described by a string d is the truth table of the circuit it decodes
  to, on m inputs (tabD). CircEW A B m is the easy-witness lemma for circuits: every yes-instance
  of the diagonal language of Pnp268 has as witness the truth table of a circuit with a description
  of length at most B. By Pnp667.frame_or, a circuit easy-witness lemma and a fast check of
  circuit descriptions cannot both hold (circ_frame_or): the circuit form of (a)-3.
    * unA, encFa, encCa, encD, decU, decF, decC, decD, sizeF, tabC, tabD, CircEW;
      decU_unA, decF_enc, len_encFa, decC_enc, len_encCa, decD_encD, circ_frame_or.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp667
import found.Pnp679
import found.Pnp8

namespace Found.Pnp760

open Found.Pnp3 (PE pe)
open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp191 (asg)
open Found.Pnp8 (allBits)
open Found.Pnp667 (Wit EasyWit FastCheck frame_or)
open Found.Pnp268 (Ld)

/-- The unary number i in front of r. -/
def unA : Nat -> List Bool -> List Bool
  | 0, r => false :: r
  | i + 1, r => true :: unA i r

/-- A formula in front of r. -/
def encFa : FmV (Sum Nat Nat) -> List Bool -> List Bool
  | .var (.inl i), r => false :: false :: false :: unA i r
  | .var (.inr w), r => false :: false :: true :: unA w r
  | .cst c, r => false :: true :: c :: r
  | .neg f, r => true :: false :: false :: encFa f r
  | .and f g, r => true :: false :: true :: encFa f (encFa g r)
  | .or f g, r => true :: true :: false :: encFa f (encFa g r)

/-- A circuit in front of r. -/
def encCa : Circ -> List Bool -> List Bool
  | [], r => false :: r
  | g :: C, r => true :: encFa g (encCa C r)

/-- The description of a circuit with output wire o. -/
def encD (C : Circ) (o : Nat) : List Bool := unA o (encCa C [])

def decU : List Bool -> Option (Prod Nat (List Bool))
  | [] => none
  | false :: r => some (0, r)
  | true :: r => match decU r with
    | none => none
    | some (i, r') => some (i + 1, r')

def decF : Nat -> List Bool -> Option (Prod (FmV (Sum Nat Nat)) (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [_] => none
  | _ + 1, [_, _] => none
  | n + 1, a :: b :: c :: l =>
    match a, b, c with
    | false, false, false => match decU l with
      | none => none
      | some (i, r) => some (.var (.inl i), r)
    | false, false, true => match decU l with
      | none => none
      | some (i, r) => some (.var (.inr i), r)
    | false, true, c => some (.cst c, l)
    | true, false, false => match decF n l with
      | none => none
      | some (f, r) => some (.neg f, r)
    | true, false, true => match decF n l with
      | none => none
      | some (f, r) => match decF n r with
        | none => none
        | some (g, r') => some (.and f g, r')
    | true, true, false => match decF n l with
      | none => none
      | some (f, r) => match decF n r with
        | none => none
        | some (g, r') => some (.or f g, r')
    | true, true, true => none

def decC : Nat -> Nat -> List Bool -> Option (Prod Circ (List Bool))
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, _, false :: l => some ([], l)
  | n + 1, s, true :: l => match decF s l with
    | none => none
    | some (g, r) => match decC n s r with
      | none => none
      | some (C, r') => some (g :: C, r')

def decD (d : List Bool) : Option (Prod Circ Nat) :=
  match decU d with
  | none => none
  | some (o, r) => match decC (d.length + 1) d.length r with
    | none => none
    | some (C, _) => some (C, o)

def sizeF : FmV (Sum Nat Nat) -> Nat
  | .var _ => 1
  | .cst _ => 1
  | .neg f => sizeF f + 1
  | .and f g => sizeF f + sizeF g + 1
  | .or f g => sizeF f + sizeF g + 1

theorem decU_unA : forall (i : Nat) (r : List Bool), decU (unA i r) = some (i, r)
  | 0, _ => rfl
  | i + 1, r => by
    show (match decU (unA i r) with | none => none | some (i, r') => some (i + 1, r')) = some (i + 1, r)
    rw [decU_unA i r]

theorem len_unA : forall (i : Nat) (r : List Bool), r.length + i + 1 <= (unA i r).length
  | 0, _ => Nat.le_refl _
  | i + 1, r => Nat.succ_le_succ (len_unA i r)

theorem decF_enc : forall (f : FmV (Sum Nat Nat)) (n : Nat) (r : List Bool), sizeF f <= n ->
    decF n (encFa f r) = some (f, r)
  | .var (.inl i), n + 1, r, _ => by
    show (match decU (unA i r) with | none => none | some (i, r) => some (FmV.var (Sum.inl i), r)) = _
    rw [decU_unA]
  | .var (.inr i), n + 1, r, _ => by
    show (match decU (unA i r) with | none => none | some (i, r) => some (FmV.var (Sum.inr i), r)) = _
    rw [decU_unA]
  | .cst false, _ + 1, _, _ => rfl
  | .cst true, _ + 1, _, _ => rfl
  | .neg f, n + 1, r, h => by
    show (match decF n (encFa f r) with | none => none | some (f, r) => some (FmV.neg f, r)) = _
    rw [decF_enc f n r (Nat.le_of_succ_le_succ h)]
  | .and f g, n + 1, r, h => by
    have h' : sizeF f + sizeF g <= n := Nat.le_of_succ_le_succ h
    show (match decF n (encFa f (encFa g r)) with
      | none => none
      | some (f, r) => match decF n r with
        | none => none
        | some (g, r') => some (FmV.and f g, r')) = _
    rw [decF_enc f n _ (Nat.le_trans (Nat.le_add_right _ _) h')]
    show (match decF n (encFa g r) with | none => none | some (g', r') => some (FmV.and f g', r')) = _
    rw [decF_enc g n r (Nat.le_trans (Nat.le_add_left _ _) h')]
  | .or f g, n + 1, r, h => by
    have h' : sizeF f + sizeF g <= n := Nat.le_of_succ_le_succ h
    show (match decF n (encFa f (encFa g r)) with
      | none => none
      | some (f, r) => match decF n r with
        | none => none
        | some (g, r') => some (FmV.or f g, r')) = _
    rw [decF_enc f n _ (Nat.le_trans (Nat.le_add_right _ _) h')]
    show (match decF n (encFa g r) with | none => none | some (g', r') => some (FmV.or f g', r')) = _
    rw [decF_enc g n r (Nat.le_trans (Nat.le_add_left _ _) h')]
  | .var (.inl _), 0, _, h => absurd h (Nat.not_succ_le_zero 0)
  | .var (.inr _), 0, _, h => absurd h (Nat.not_succ_le_zero 0)
  | .cst _, 0, _, h => absurd h (Nat.not_succ_le_zero 0)
  | .neg f, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | .and f g, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | .or f g, 0, _, h => absurd h (Nat.not_succ_le_zero _)

theorem len_encFa : forall (f : FmV (Sum Nat Nat)) (r : List Bool), r.length + sizeF f <= (encFa f r).length
  | .var (.inl i), r => Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right r.length i)) (len_unA i r)) (Nat.le_add_right _ 3)
  | .var (.inr i), r => Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right r.length i)) (len_unA i r)) (Nat.le_add_right _ 3)
  | .cst _, r => Nat.le_add_right (r.length + 1) 2
  | .neg f, r => Nat.le_trans (Nat.succ_le_succ (len_encFa f r)) (Nat.le_add_right _ 2)
  | .and f g, r => by
    have h1 := len_encFa g r
    have h2 := len_encFa f (encFa g r)
    show r.length + (sizeF f + sizeF g + 1) <= (encFa f (encFa g r)).length + 1 + 1 + 1
    refine Nat.le_trans ?_ (Nat.le_add_right _ 2)
    refine Nat.succ_le_succ (Nat.le_trans ?_ h2)
    rw [Nat.add_comm (sizeF f) (sizeF g)]
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm) (Nat.add_le_add_right h1 _)
  | .or f g, r => by
    have h1 := len_encFa g r
    have h2 := len_encFa f (encFa g r)
    show r.length + (sizeF f + sizeF g + 1) <= (encFa f (encFa g r)).length + 1 + 1 + 1
    refine Nat.le_trans ?_ (Nat.le_add_right _ 2)
    refine Nat.succ_le_succ (Nat.le_trans ?_ h2)
    rw [Nat.add_comm (sizeF f) (sizeF g)]
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm) (Nat.add_le_add_right h1 _)

/-- Every gate is at most s, the circuit has fewer than n gates. -/
theorem decC_enc : forall (C : Circ) (n s : Nat) (r : List Bool), C.length < n ->
    (forall g, g ∈ C -> sizeF g <= s) -> decC n s (encCa C r) = some (C, r)
  | [], n + 1, _, _, _, _ => rfl
  | g :: C, n + 1, s, r, hn, hs => by
    show (match decF s (encFa g (encCa C r)) with
      | none => none
      | some (g, r) => match decC n s r with
        | none => none
        | some (C, r') => some (g :: C, r')) = _
    rw [decF_enc g s _ (hs g (List.Mem.head C))]
    show (match decC n s (encCa C r) with | none => none | some (C', r') => some (g :: C', r')) = _
    rw [decC_enc C n s r (Nat.lt_of_succ_lt_succ hn) (fun g' hg => hs g' (List.Mem.tail g hg))]
  | [], 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero 0)
  | _ :: _, 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)

theorem len_encCa : forall (C : Circ) (r : List Bool),
    r.length + C.length + 1 <= (encCa C r).length /\ forall g, g ∈ C -> sizeF g <= (encCa C r).length
  | [], _ => And.intro (Nat.le_refl _) (fun g h => nomatch h)
  | g :: C, r => by
    have ih := len_encCa C r
    have hg := len_encFa g (encCa C r)
    refine And.intro ?_ (fun g' h => ?_)
    · show r.length + (C.length + 1) + 1 <= (encFa g (encCa C r)).length + 1
      refine Nat.succ_le_succ (Nat.le_trans ?_ hg)
      rw [<- Nat.add_assoc]
      exact Nat.le_trans ih.1 (Nat.le_add_right _ _)
    · refine Nat.le_trans ?_ (Nat.le_succ _)
      cases h with
      | head => exact Nat.le_trans (Nat.le_add_left _ _) hg
      | tail _ h' => exact Nat.le_trans (ih.2 g' h') (Nat.le_trans (Nat.le_add_right _ _) hg)

theorem decD_encD (C : Circ) (o : Nat) : decD (encD C o) = some (C, o) := by
  have hl := len_encCa C []
  have hu := len_unA o (encCa C [])
  have hlen : (encCa C []).length <= (encD C o).length :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ o) (Nat.le_succ _)) hu
  show (match decU (unA o (encCa C [])) with
    | none => none
    | some (o', r) => match decC ((encD C o).length + 1) (encD C o).length r with
      | none => none
      | some (C, _) => some (C, o')) = _
  rw [decU_unA]
  show (match decC ((encD C o).length + 1) (encD C o).length (encCa C []) with
    | none => none
    | some (C', _) => some (C', o)) = _
  have hn : C.length < (encD C o).length + 1 := by
    refine Nat.lt_succ_of_le (Nat.le_trans ?_ hlen)
    refine Nat.le_trans (Nat.le_succ _) (Nat.le_trans ?_ hl.1)
    exact Nat.le_of_eq (congrArg Nat.succ (Nat.zero_add _).symm)
  rw [decC_enc C _ _ [] hn (fun g h => Nat.le_trans (hl.2 g h) hlen)]

/-- The truth table of wire o of C on m inputs. -/
def tabC (m : Nat) (C : Circ) (o : Nat) : List Bool :=
  (allBits m).map (fun y => rdW (evalC (asg y) C) o)

/-- The witness described by d: the truth table of the circuit it decodes to. -/
def tabD (m : Nat -> Nat) (x d : List Bool) : List Bool :=
  match decD d with
  | none => []
  | some (C, o) => tabC (m x.length) C o

theorem tabD_encD (m : Nat -> Nat) (x : List Bool) (C : Circ) (o : Nat) :
    tabD m x (encD C o) = tabC (m x.length) C o := by
  unfold tabD
  rw [decD_encD]

/-- The easy-witness lemma for circuits. -/
def CircEW (A B : PE) (m : Nat -> Nat) : Prop := EasyWit A B (tabD m)

/-- A circuit easy-witness lemma and a fast check of circuit descriptions cannot both hold. -/
theorem circ_frame_or (A B : PE) (m : Nat -> Nat) : Not (CircEW A B m /\ FastCheck A B (tabD m)) :=
  frame_or A B (tabD m)

end Found.Pnp760

#print axioms Found.Pnp760.decU_unA
#print axioms Found.Pnp760.len_unA
#print axioms Found.Pnp760.decF_enc
#print axioms Found.Pnp760.len_encFa
#print axioms Found.Pnp760.decC_enc
#print axioms Found.Pnp760.len_encCa
#print axioms Found.Pnp760.decD_encD
#print axioms Found.Pnp760.tabD_encD
#print axioms Found.Pnp760.circ_frame_or
