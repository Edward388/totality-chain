/-
  T330 piece 2951. found/Pnp2951 -- cell 3, step C3-7 (s2d-3): the code of orRest as a concatenation.
  4's allBits (LibAccRestrict) is the chain's Pnp8.allBits (bits_eq, same order: false first). The code of an OR of a
  mapped list is the OR header, the concatenation of the member codes each behind a true, and a closing false
  (toAFL_code). So the code of orRest k f is
    true :: false :: true :: (catM (a |-> true :: encA (rs k a f) []) (allBits k) ++ [false])   (orRest_code),
  the form that Pnp1001.mapR computes from the list code of allBits k.
    * mapL_cons, bits_eq, toAFL_code, orRest_code.
  CIC dependence: none.
-/
import found.Pnp2948
import found.Pnp1001
namespace Found.Pnp2951
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA encAL)
open Found.Pnp1001 (catM)
open Found.Pnp2943 (app_assoc'')

theorem mapL_cons (b : Bool) : forall l : List (List Bool),
    LibAccFqRounds.mapL (fun a => b :: a) l = Found.Pnp8.mapC b l
  | [] => rfl
  | p :: ps => congrArg (List.cons (b :: p)) (mapL_cons b ps)

/-- 4's list of all k-bit strings is the chain's. -/
theorem bits_eq : forall k : Nat, LibAccRestrict.allBits k = Found.Pnp8.allBits k
  | 0 => rfl
  | k + 1 => by
    show LibAccFqRounds.mapL (fun a => false :: a) (LibAccRestrict.allBits k) ++
        LibAccFqRounds.mapL (fun a => true :: a) (LibAccRestrict.allBits k) =
      Found.Pnp8.mapC false (Found.Pnp8.allBits k) ++ Found.Pnp8.mapC true (Found.Pnp8.allBits k)
    rw [mapL_cons, mapL_cons, bits_eq k]

/-- The code of a mapped list as an AFL. -/
theorem toAFL_code (g : List Bool -> AF) : forall xs : List (List Bool),
    encAL (LibAccRestrict.toAFL (LibAccFqRounds.mapL g xs)) [] = catM (fun a => true :: encA (g a) []) xs ++ [false]
  | [] => rfl
  | x :: xs => by
    show true :: encA (g x) (encAL (LibAccRestrict.toAFL (LibAccFqRounds.mapL g xs)) []) =
      (true :: encA (g x) [] ++ catM (fun a => true :: encA (g a) []) xs) ++ [false]
    rw [Found.Pnp2299.encA_app (g x), toAFL_code g xs, app_assoc'']
    rfl

/-- **The code of orRest.** -/
theorem orRest_code (k : Nat) (f : AF) :
    encA (LibAccRestrict.orRest k f) [] = true :: false :: true ::
      (catM (fun a => true :: encA (LibAccRestrict.rs k a f) []) (Found.Pnp8.allBits k) ++ [false]) := by
  show true :: false :: true :: encAL (LibAccRestrict.toAFL (LibAccFqRounds.mapL (fun a => LibAccRestrict.rs k a f)
    (LibAccRestrict.allBits k))) [] = _
  rw [toAFL_code, bits_eq]

end Found.Pnp2951

#print axioms Found.Pnp2951.mapL_cons
#print axioms Found.Pnp2951.bits_eq
#print axioms Found.Pnp2951.toAFL_code
#print axioms Found.Pnp2951.orRest_code
