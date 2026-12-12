/-
  T330 piece 1010. found/Pnp1010 -- Boolean tests as one-bit outputs (route (a)-3, toward V0c in
  P_RM: V0c is a Boolean combination of length tests, index comparisons, list equality and a bit
  read; each is computed with the one-bit output [b] by a selection selE on a unary value).

  BF P b: the one-bit list [b z] is computed on P. bf_not, bf_and, bf_or: negation, conjunction,
  disjunction. bf_ble, bf_blt, bf_beq: comparisons of unary computed numbers. eqL_beqL: the two
  list equalities agree. bf_eqL: equality of computed lists. bf_imp: implication.
    * BF; lead_one, cf_sel, cf_bit, bf_not, bf_and, bf_or, bf_imp, bf_ble, bf_blt, beq_ble, bf_beq, eqL_beqL, bf_eqL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1007
import found.Pnp270
import found.Pnp118
import found.Pnp111
import found.Owf310
import found.Pnp920

namespace Found.Pnp1010

open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf305 (bitv)
open Found.Pnp241 (selE sel_le sel_gt)

def BF (P : List Bool -> Prop) (b : List Bool -> Bool) : Prop := CompF P (fun z => [b z])

theorem lead_one (b : Bool) : Found.Owf308.lead [b] = bitv b := by
  cases b with
  | false => rfl
  | true => rfl

theorem cf_sel (P : List Bool -> Prop) (X Y : List Bool -> List Bool) (x k : List Bool -> Nat)
    (cX : CompF P X) (cY : CompF P Y) (cx : CompF P (fun z => tr (x z))) (ck : CompF P (fun z => tr (k z))) :
    CompF P (fun z => selE (X z) (Y z) (x z) (k z)) :=
  cf_ext P _ _ (Found.Owf283.cf_selS P X Y x k cX cY cx ck) (fun _ _ => rfl)

theorem cf_bit (P : List Bool -> Prop) (a : List Bool -> Bool) (ca : BF P a) : CompF P (fun z => tr (bitv (a z))) :=
  cf_ext P _ _ (cf_comp P (fun _ => True) _ _ ca (Found.Owf308.cf_lead _) (fun _ _ => True.intro))
    (fun z _ => by rw [lead_one])

theorem bf_not (P : List Bool -> Prop) (a : List Bool -> Bool) (ca : BF P a) : BF P (fun z => !a z) :=
  cf_ext P _ _ (Found.Pnp270.cf_negb P _ ca) (fun z _ => (Found.Pnp270.negb_val (a z)).symm)

theorem bf_and (P : List Bool -> Prop) (a b : List Bool -> Bool) (ca : BF P a) (cb : BF P b) :
    BF P (fun z => a z && b z) :=
  cf_ext P _ _ (cf_sel P (fun _ => [false]) (fun z => [b z]) (fun z => bitv (a z)) (fun _ => 0)
      (Found.Pnp266.cf_false P) cb (cf_bit P a ca) (Found.Owf222.cf_nil P))
    (fun z _ => by
      show [a z && b z] = selE [false] [b z] (bitv (a z)) 0
      cases a z with
      | false => exact (sel_le _ _ 0 0 (Nat.le_refl 0)).symm
      | true => exact (sel_gt _ _ 1 0 (Nat.succ_pos 0)).symm)

theorem bf_or (P : List Bool -> Prop) (a b : List Bool -> Bool) (ca : BF P a) (cb : BF P b) :
    BF P (fun z => a z || b z) :=
  cf_ext P _ _ (cf_sel P (fun z => [b z]) (fun _ => [true]) (fun z => bitv (a z)) (fun _ => 0)
      cb (Found.Pnp271.cf_const P [true]) (cf_bit P a ca) (Found.Owf222.cf_nil P))
    (fun z _ => by
      show [a z || b z] = selE [b z] [true] (bitv (a z)) 0
      cases a z with
      | false => exact (sel_le _ _ 0 0 (Nat.le_refl 0)).symm
      | true => exact (sel_gt _ _ 1 0 (Nat.succ_pos 0)).symm)

theorem bf_imp (P : List Bool -> Prop) (a b : List Bool -> Bool) (ca : BF P a) (cb : BF P b) :
    BF P (fun z => Found.Pnp920.imp (a z) (b z)) :=
  bf_or P (fun z => !a z) b (bf_not P a ca) cb

theorem bf_ble (P : List Bool -> Prop) (a b : List Bool -> Nat) (ca : CompF P (fun z => tr (a z)))
    (cb : CompF P (fun z => tr (b z))) : BF P (fun z => Nat.ble (a z) (b z)) :=
  cf_ext P _ _ (cf_sel P (fun _ => [true]) (fun _ => [false]) a b (Found.Pnp271.cf_const P [true])
      (Found.Pnp266.cf_false P) ca cb)
    (fun z _ => by
      show [Nat.ble (a z) (b z)] = selE [true] [false] (a z) (b z)
      cases Nat.lt_or_ge (b z) (a z) with
      | inl h => rw [sel_gt _ _ _ _ h, Found.Pnp111.ble_false_of_lt h]
      | inr h => rw [sel_le _ _ _ _ h, Found.Pnp118.le_ble _ _ h])

theorem bf_blt (P : List Bool -> Prop) (a b : List Bool -> Nat) (ca : CompF P (fun z => tr (a z)))
    (cb : CompF P (fun z => tr (b z))) : BF P (fun z => Nat.blt (a z) (b z)) :=
  bf_ble P (fun z => a z + 1) b
    (cf_ext P _ _ (Found.Owf274.cf_app2 P _ _ ca (Found.Owf274.cf_one P))
      (fun z _ => (Found.Owf195.tr_app (a z) 1).symm)) cb

theorem beq_ble : forall a b : Nat, Nat.beq a b = (Nat.ble a b && Nat.ble b a)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_ble a b

theorem bf_beq (P : List Bool -> Prop) (a b : List Bool -> Nat) (ca : CompF P (fun z => tr (a z)))
    (cb : CompF P (fun z => tr (b z))) : BF P (fun z => Nat.beq (a z) (b z)) :=
  cf_ext P _ _ (bf_and P _ _ (bf_ble P a b ca cb) (bf_ble P b a cb ca)) (fun z _ => by show [Nat.beq (a z) (b z)] = [Nat.ble (a z) (b z) && Nat.ble (b z) (a z)]; rw [beq_ble])

theorem eqL_beqL : forall x y : List Bool, Found.Pnp17.eqL x y = Found.Owf1.beqL x y
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    show (Found.Pnp8.beqB a b && Found.Pnp17.eqL x y) = ((a == b) && Found.Owf1.beqL x y)
    rw [eqL_beqL x y]
    cases a with
    | false => cases b with
      | false => rfl
      | true => rfl
    | true => cases b with
      | false => rfl
      | true => rfl

theorem bf_eqL (P : List Bool -> Prop) (X Y : List Bool -> List Bool) (cX : CompF P X) (cY : CompF P Y) :
    BF P (fun z => Found.Pnp17.eqL (X z) (Y z)) :=
  cf_ext P _ _ (cf_sel P (fun _ => [false]) (fun _ => [true]) (fun z => bitv (Found.Owf1.beqL (X z) (Y z))) (fun _ => 0)
      (Found.Pnp266.cf_false P) (Found.Pnp271.cf_const P [true]) (Found.Owf310.cf_eq2 P X Y cX cY) (Found.Owf222.cf_nil P))
    (fun z _ => by
      show [Found.Pnp17.eqL (X z) (Y z)] = selE [false] [true] (bitv (Found.Owf1.beqL (X z) (Y z))) 0
      rw [eqL_beqL]
      cases Found.Owf1.beqL (X z) (Y z) with
      | false => exact (sel_le _ _ 0 0 (Nat.le_refl 0)).symm
      | true => exact (sel_gt _ _ 1 0 (Nat.succ_pos 0)).symm)

end Found.Pnp1010

#print axioms Found.Pnp1010.lead_one
#print axioms Found.Pnp1010.cf_sel
#print axioms Found.Pnp1010.cf_bit
#print axioms Found.Pnp1010.bf_not
#print axioms Found.Pnp1010.bf_and
#print axioms Found.Pnp1010.bf_or
#print axioms Found.Pnp1010.bf_imp
#print axioms Found.Pnp1010.bf_ble
#print axioms Found.Pnp1010.bf_blt
#print axioms Found.Pnp1010.beq_ble
#print axioms Found.Pnp1010.bf_beq
#print axioms Found.Pnp1010.eqL_beqL
#print axioms Found.Pnp1010.bf_eqL
