/-
  T330 piece 2209. found/Pnp2209 -- the padded language with a unary length code, read by computed
  maps (4th cell, attack (A1), second piece).

  padU x r = unC r ++ x = 1^r 0 x. The padding length is lead q (Owf308) and the instance is
  unU q = dp 1 (dp (lead q) q), both computed (cf_leadU, cf_unU). padLU g L accepts q when
  lead q = g |unU q| and L accepts unU q: on a padded instance it is L (padLU_pad), an accepted input
  is a padded instance of L (padLU_of), and the padded length is r + 1 + |x| (len_padU).
    * padU, unU, lead_padU, unU_padU, len_padU, padLU, padLU_pad, padLU_of, cf_leadU, cf_unU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp266
import found.Pnp2208

namespace Found.Pnp2209

set_option autoImplicit false

open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_id)
open Found.Owf274 (cf_one)
open Found.Owf275 (cf_dp2)
open Found.Owf308 (lead cf_lead)
open Found.Pnp238 (unC app_assoc')
open Found.Pnp247 (lead_unC)
open Found.Pnp259 (dp_tr)
open Found.Pnp2208 (beq_self)

/-- The padded instance: 1^r 0 x. -/
def padU (x : List Bool) (r : Nat) : List Bool := unC r ++ x

/-- The instance part of a padded input. -/
def unU (q : List Bool) : List Bool := dp 1 (dp (lead q) q)

theorem lead_padU (x : List Bool) (r : Nat) : lead (padU x r) = r := lead_unC r x

theorem unU_padU (x : List Bool) (r : Nat) : unU (padU x r) = x := by
  unfold unU
  rw [lead_padU]
  show dp 1 (dp r ((tr r ++ [false]) ++ x)) = x
  rw [app_assoc', dp_tr]
  exact Found.Pnp240.dp0 x

theorem len_padU (x : List Bool) (r : Nat) : (padU x r).length = (r + 1) + x.length := by
  show ((tr r ++ [false]) ++ x).length = _
  rw [Found.Pnp763.len_app', Found.Pnp763.len_app', tr_len]
  rfl

/-- The padded language: the padding length must be g of the instance length. -/
def padLU (g : Nat -> Nat) (L : List Bool -> Bool) (q : List Bool) : Bool :=
  Nat.beq (lead q) (g (unU q).length) && L (unU q)

theorem padLU_pad (g : Nat -> Nat) (L : List Bool -> Bool) (x : List Bool) :
    padLU g L (padU x (g x.length)) = L x := by
  unfold padLU
  rw [lead_padU, unU_padU, beq_self]
  rfl

theorem padLU_of (g : Nat -> Nat) (L : List Bool -> Bool) (q : List Bool) (h : padLU g L q = true) :
    L (unU q) = true :=
  match hb : Nat.beq (lead q) (g (unU q).length), hl : L (unU q) with
  | _, true => rfl
  | true, false => by
      have h' := h
      unfold padLU at h'
      rw [hb, hl] at h'
      exact Bool.noConfusion h'
  | false, false => by
      have h' := h
      unfold padLU at h'
      rw [hb] at h'
      exact Bool.noConfusion h'

theorem cf_leadU (P : List Bool -> Prop) : CompF P (fun q => tr (lead q)) := cf_lead P

theorem cf_unU (P : List Bool -> Prop) : CompF P unU := by
  have cK : CompF P (fun q => tr (lead q)) := cf_lead P
  have d1 : CompF P (fun q => dp (lead q) q) :=
    cf_dp2 P (fun q => tr (lead q)) (fun q => q) cK (cf_id P) lead (fun _ _ => rfl)
  exact cf_dp2 P (fun _ => tr 1) _ (cf_one P) d1 (fun _ => 1) (fun _ _ => rfl)

end Found.Pnp2209

#print axioms Found.Pnp2209.padU
#print axioms Found.Pnp2209.unU
#print axioms Found.Pnp2209.lead_padU
#print axioms Found.Pnp2209.unU_padU
#print axioms Found.Pnp2209.len_padU
#print axioms Found.Pnp2209.padLU
#print axioms Found.Pnp2209.padLU_pad
#print axioms Found.Pnp2209.padLU_of
#print axioms Found.Pnp2209.cf_leadU
#print axioms Found.Pnp2209.cf_unU
