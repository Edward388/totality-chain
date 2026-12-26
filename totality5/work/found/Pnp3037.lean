/-
  T330 piece 3037. found/Pnp3037 -- H67 route (i), MagU piece MU2b: all threshold answers of one candidate by one program.
  Under NPinP the answer to the threshold question on a computed query is a test (Pnp3035 hit_bf). The map program of
  Pnp1001 (cf_mapR) runs it over a coded list of seeds with a shared context c, so the whole answer list of a
  candidate is computed by one program (cf_ansM), and on the input enc c (enc (seed list) []) its value is the list of
  answers HitL (qf (enc c (enc x []))), one per seed x (ansM_val).
    * ansH, cf_ansM, catM_one, ansM_val.
  CIC dependence: none.
-/
import found.Pnp3035
import found.Pnp1001
namespace Found.Pnp3037
set_option autoImplicit false
open Found.Owf219 (CompF)
open Found.Pnp3 (PE)
open Found.Pnp4 (enc)
open Found.Pnp2676 (HitL)
open Found.Pnp3035 (NPinP hit_bf)
open Found.Pnp1001 (RM mapR catM mapR_val)
open Found.Pnp614 (cList)

/-- the threshold answer on the query computed from z, as a one-bit word. -/
def ansH (qf : List Bool -> List Bool) (z : List Bool) : List Bool := [HitL (qf z)]

/-- **the answers over a coded seed list by one program.** -/
theorem cf_ansM (hp : NPinP) (qf : List Bool -> List Bool) (cq : CompF Found.Pnp267.T qf) (Bh : PE) :
    CompF (RM Found.Pnp267.T (fun _ => True) (ansH qf) Bh) (mapR (ansH qf) []) :=
  Found.Pnp1001.cf_mapR (ansH qf) [] Found.Pnp267.T (fun _ => True) Bh (hit_bf hp qf cq)
    (Found.Owf222.cf_nil _) (fun _ _ => True.intro)

/-- the answers as a list. -/
def mapB (g : List Bool -> Bool) : List (List Bool) -> List Bool
  | [] => []
  | x :: xs => g x :: mapB g xs

theorem catM_one (g : List Bool -> Bool) : forall xs : List (List Bool), catM (fun x => [g x]) xs = mapB g xs
  | [] => rfl
  | x :: xs => congrArg (List.cons (g x)) (catM_one g xs)

/-- **the value: one answer per seed.** -/
theorem ansM_val (qf : List Bool -> List Bool) (c : List Bool) (xs : List (List Bool)) :
    mapR (ansH qf) [] (enc c (enc (cList (fun x => x) xs) [])) = mapB (fun x => HitL (qf (enc c (enc x [])))) xs := by
  rw [mapR_val]
  exact catM_one (fun x => HitL (qf (enc c (enc x [])))) xs

end Found.Pnp3037

#print axioms Found.Pnp3037.cf_ansM
#print axioms Found.Pnp3037.catM_one
#print axioms Found.Pnp3037.ansM_val
