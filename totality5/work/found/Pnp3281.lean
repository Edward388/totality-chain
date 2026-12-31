/-
  T330 piece 3281. found/Pnp3281 -- H67 route (i), MagU piece U3c-1: making a program total by a guard. bsel b x d is x
  when b is true and d otherwise. If b is a test on P (BF P b) and X, D are computed on P, then bsel (b z) (X z) (D z) is
  computed on P (cf_bsel, by selE of Pnp241 with the bit of b). Hence if f is computed on a domain R, the test b
  guarantees R (b z = true -> R z) and the default d lies in R, then z |-> f (bsel (b z) z d) is computed on every input
  (cf_total). This turns the round loop, which only runs on well-formed layouts, into a test usable by the seed search.
    * bsel, bsel_true, bsel_false, cf_bsel, cf_total.
  CIC dependence: none.
-/
import found.Pnp3280
namespace Found.Pnp3281
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp1010 (BF cf_bit cf_sel)
open Found.Pnp271 (cf_const)

/-- x when b is true, d otherwise. -/
def bsel : Bool -> List Bool -> List Bool -> List Bool
  | true, x, _ => x
  | false, _, d => d

theorem bsel_true (x d : List Bool) : bsel true x d = x := rfl

theorem bsel_false (x d : List Bool) : bsel false x d = d := rfl

theorem sel_bit (b : Bool) (x d : List Bool) :
    Found.Pnp241.selE d x (Found.Owf305.bitv b) 0 = bsel b x d := by
  cases b with
  | true => exact Found.Pnp241.sel_gt d x 1 0 (Nat.lt_succ_self 0)
  | false => exact Found.Pnp241.sel_le d x 0 0 (Nat.le_refl 0)

/-- **selection by a test is a program.** -/
theorem cf_bsel (P : List Bool -> Prop) (b : List Bool -> Bool) (X D : List Bool -> List Bool) (cb : BF P b)
    (cX : CompF P X) (cD : CompF P D) : CompF P (fun z => bsel (b z) (X z) (D z)) :=
  cf_ext P _ _ (cf_sel P D X (fun z => Found.Owf305.bitv (b z)) (fun _ => 0) cD cX (cf_bit P b cb) (cf_const P []))
    (fun z _ => (sel_bit (b z) (X z) (D z)).symm)

/-- **a program on a domain becomes total behind a test that guarantees the domain.** -/
theorem cf_total (P R : List Bool -> Prop) (b : List Bool -> Bool) (f : List Bool -> List Bool) (d : List Bool)
    (cb : BF P b) (cf : CompF R f) (hb : forall z, P z -> b z = true -> R z) (hd : R d) :
    CompF P (fun z => f (bsel (b z) z d)) :=
  cf_comp P R (fun z => bsel (b z) z d) f (cf_bsel P b (fun z => z) (fun _ => d) cb (Found.Owf219.cf_id P) (cf_const P d)) cf
    (fun z hz => by
      cases e : b z with
      | true => exact hb z hz e
      | false => exact hd)

end Found.Pnp3281

#print axioms Found.Pnp3281.bsel_true
#print axioms Found.Pnp3281.bsel_false
#print axioms Found.Pnp3281.sel_bit
#print axioms Found.Pnp3281.cf_bsel
#print axioms Found.Pnp3281.cf_total
