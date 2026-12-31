/-
  T330 piece 3343. found/Pnp3343 -- H67 route (i), MagU piece U3c-6d-3d1: the seed length as one program.
  The seed length sdLen K1 a j (Pnp3333) is a (K1 tri j) with tri j = 0 + 1 + ... + (j - 1) (sd_eq), and
  tri (j + 1) + tri (j + 1) = j (j + 1) (tri_two), so tri (j + 1) = hlen (j (j + 1)) (tri_hlen, by Owf29.hlen_eq).
  Hence the seed length mL x of the layout (Pnp3339) is pKK n L ((42 L + 2) hlen ((pJ L + 3)(pJ L + 4))) (mL_eq), and
  when 1^(nx x) and 1^(Lx x) are computed so is 1^(mL x), built from products, sums, constants and the halving
  program Owf352.cf_half (cf_mL).
    * tri, sd_eq, tri_two, tri_hlen, mL_eq, cfm, cfk, cf_mL.
  CIC dependence: none.
-/
import found.Pnp3339
import found.Pnp330
import found.Pnp150
import found.Owf10
import found.Owf352
import found.Pnp271
import found.Pnp267
import found.Owf274
namespace Found.Pnp3343
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp3333 (sdLen)
open Found.Pnp3335 (pJ pHH pKK)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf29 (hlen)

/-- 0 + 1 + ... + (j - 1). -/
def tri : Nat -> Nat
  | 0 => 0
  | j + 1 => j + tri j

theorem sd_eq (K1 a : Nat) : forall j, sdLen K1 a j = a * (K1 * tri j)
  | 0 => rfl
  | j + 1 => by
    show a * (j * K1) + sdLen K1 a j = a * (K1 * (j + tri j))
    rw [sd_eq K1 a j, Found.Pnp330.mul_add' K1 j (tri j), Found.Pnp330.mul_add' a (K1 * j) (K1 * tri j),
      Found.Owf10.mul_comm' K1 j]

theorem tri_two : forall j : Nat, tri (j + 1) + tri (j + 1) = j * (j + 1)
  | 0 => rfl
  | j + 1 => by
    show ((j + 1) + tri (j + 1)) + ((j + 1) + tri (j + 1)) = (j + 1) * (j + 1 + 1)
    rw [(Found.Pnp150.arith4 (j + 1) (tri (j + 1))).symm, tri_two j, Nat.mul_succ (j + 1) (j + 1), Nat.mul_succ (j + 1) j, Found.Owf10.mul_comm' (j + 1) j]
    exact (Nat.add_assoc _ _ _).symm

theorem tri_hlen (j : Nat) : tri (j + 1) = hlen (j * (j + 1)) := by
  rw [← tri_two j]
  exact (Found.Owf29.hlen_eq (tri (j + 1)) 0 (Nat.zero_le 1)).1.symm

/-- **the seed length in closed form.** -/
theorem mL_eq (nx Lx : List Bool -> Nat) (x : List Bool) :
    Found.Pnp3339.mL nx Lx x =
      pKK (nx x) (Lx x) * ((42 * Lx x + 2) * hlen ((pJ (Lx x) + 3) * (pJ (Lx x) + 3 + 1))) := by
  show sdLen (42 * Lx x + 2) (pKK (nx x) (Lx x)) (pJ (Lx x) + 3 + 1) = _
  rw [sd_eq, tri_hlen]

section
variable (P : List Bool -> Prop)

theorem cfm (a b : List Bool -> Nat) (ca : CompF P (fun z => tr (a z))) (cb : CompF P (fun z => tr (b z))) :
    CompF P (fun z => tr (a z * b z)) :=
  Found.Owf274.cf_mul2 P (fun z => tr (b z)) (fun z => tr (a z)) cb ca b a (fun _ _ => rfl) (fun _ _ => rfl)

theorem cfk (k : Nat) : CompF P (fun _ => tr k) := Found.Pnp271.cf_const P (tr k)

theorem cfa (a b : List Bool -> Nat) (ca : CompF P (fun z => tr (a z))) (cb : CompF P (fun z => tr (b z))) :
    CompF P (fun z => tr (a z + b z)) := Found.Pnp267.cf_add P a b ca cb

/-- **1^(mL x) is computed when 1^(nx x) and 1^(Lx x) are.** -/
theorem cf_mL (nx Lx : List Bool -> Nat) (cn : CompF P (fun z => tr (nx z))) (cL : CompF P (fun z => tr (Lx z))) :
    CompF P (fun x => tr (Found.Pnp3339.mL nx Lx x)) := by
  have cJ : CompF P (fun z => tr (pJ (Lx z))) := cfm P Lx (fun _ => 42) cL (cfk P 42)
  have cJ1 : CompF P (fun z => tr (pJ (Lx z) + 1)) := cfa P _ (fun _ => 1) cJ (cfk P 1)
  have cJ3 : CompF P (fun z => tr (pJ (Lx z) + 3)) := cfa P _ (fun _ => 3) cJ (cfk P 3)
  have cJ4 : CompF P (fun z => tr (pJ (Lx z) + 3 + 1)) := cfa P _ (fun _ => 1) cJ3 (cfk P 1)
  have cpr : CompF P (fun z => tr ((pJ (Lx z) + 3) * (pJ (Lx z) + 3 + 1))) := cfm P _ _ cJ3 cJ4
  have chl : CompF P (fun z => tr (hlen ((pJ (Lx z) + 3) * (pJ (Lx z) + 3 + 1)))) :=
    cf_ext P _ _ (cf_comp P (fun _ => True) _ _ cpr (Found.Owf352.cf_half (fun _ => True)) (fun _ _ => trivial))
      (fun z _ => congrArg (fun k => tr (hlen k)) (Found.Pnp23.tr_len _).symm)
  have cK1 : CompF P (fun z => tr (42 * Lx z + 2)) := cfa P _ (fun _ => 2) (cfm P (fun _ => 42) Lx (cfk P 42) cL) (cfk P 2)
  have cn3 : CompF P (fun z => tr (nx z + 3)) := cfa P _ (fun _ => 3) cn (cfk P 3)
  have cq : CompF P (fun z => tr ((nx z + 3) * (pJ (Lx z) + 1))) := cfm P _ _ cn3 cJ1
  have cHH : CompF P (fun z => tr (pHH (nx z) (Lx z))) := cfa P _ (fun _ => 1) cq (cfk P 1)
  have cKK : CompF P (fun z => tr (pKK (nx z) (Lx z))) := cfa P _ _ cHH cq
  have cm := cfm P _ _ cKK (cfm P _ _ cK1 chl)
  exact cf_ext P _ _ cm (fun z _ => congrArg tr (mL_eq nx Lx z))
end

end Found.Pnp3343

#print axioms Found.Pnp3343.sd_eq
#print axioms Found.Pnp3343.tri_two
#print axioms Found.Pnp3343.tri_hlen
#print axioms Found.Pnp3343.mL_eq
#print axioms Found.Pnp3343.cfm
#print axioms Found.Pnp3343.cfk
#print axioms Found.Pnp3343.cfa
#print axioms Found.Pnp3343.cf_mL
