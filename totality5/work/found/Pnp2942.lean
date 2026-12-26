/-
  T330 piece 2942. found/Pnp2942 -- cell 3, step C3-7 (s2a): the one-input AND wrapA on formula codes.
  The front program of the decider (Pnp2940) has to compute window 4's formula transforms on codes. The code of
  wrapA g is the code of g between the fixed prefix [true, false, false, true] and the end mark false (code_wrap, by
  the prefix form Pnp2299.encA_app), so the map c |-> [true, false, false, true] ++ (c ++ [false]) is polynomial-time
  computable (cf_wrapC, from Pnp271.cf_const and Owf274.cf_app2) and sends encA g [] to encA (wrapA g) [] (wrap_val).
    * wrapC, code_wrap, cf_wrapC, wrap_val.
  CIC dependence: none.
-/
import found.Pnp2299
import found.Pnp271
import lib.acc.AccModelTr
namespace Found.Pnp2942
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA encAL)
open Found.Owf219 (CompF cf_ext cf_id)

/-- the code map of wrapA. -/
def wrapC (c : List Bool) : List Bool := [true, false, false, true] ++ (c ++ [false])

theorem code_wrap (g : AF) : encA (LibAccModelTr.wrapA g) [] = wrapC (encA g []) := by
  show true :: false :: false :: true :: encA g [false] = wrapC (encA g [])
  rw [Found.Pnp2299.encA_app g [false]]
  rfl

theorem cf_wrapC (P : List Bool -> Prop) : CompF P wrapC :=
  cf_ext P _ _ (Found.Owf274.cf_app2 P _ _ (Found.Pnp271.cf_const P [true, false, false, true])
    (Found.Owf274.cf_app2 P _ _ (cf_id P) (Found.Pnp271.cf_const P [false]))) (fun _ _ => rfl)

theorem wrap_val (g : AF) : wrapC (encA g []) = encA (LibAccModelTr.wrapA g) [] := (code_wrap g).symm

end Found.Pnp2942

#print axioms Found.Pnp2942.code_wrap
#print axioms Found.Pnp2942.cf_wrapC
#print axioms Found.Pnp2942.wrap_val
