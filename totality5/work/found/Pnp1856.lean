/-
  T330 piece 1856. found/Pnp1856 -- the record check looks at the claimed high parts only (route
  (a)-2, PNP_MAP note 91 progress 514, completeness step H9d1e25-7u): the record check RecOk
  (Pnp1676) reads the first high part hi0 only through skZ0 and the third hi1 only through skZ1 and
  skA. With the claim field clmB V o (Pnp1702), skZ0 and skZ1 accept at once when the claim is none, so
  hi0 and hi1 matter only when the claims are present (recOk_cl). Hence records chosen for the true
  high parts (which do not depend on the witness string) pass the check over any reads that agree with
  the true high parts at the claimed nodes.

  recOk_cl.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1676
import found.Pnp1702

namespace Found.Pnp1856

set_option autoImplicit false

open Found.Pnp1676 (RecOk)
open Found.Pnp1702 (clmB)

theorem recOk_cl (V : Nat) (o0 o1 : Option Nat) (hi0 hi0' hi hi1 hi1' low lb : List Bool) (fl : Nat -> List Bool)
    (h0 : forall w, o0 = some w -> hi0 = hi0') (h1 : forall w, o1 = some w -> hi1 = hi1')
    (r : RecOk (clmB V o0) (clmB V o1) hi0' hi hi1' low lb fl) :
    RecOk (clmB V o0) (clmB V o1) hi0 hi hi1 low lb fl := by
  obtain ⟨a, b, c⟩ := r
  refine ⟨?_, ?_, c⟩
  · cases o0 with
    | none => rfl
    | some w => rw [h0 w rfl]; exact a
  · cases o1 with
    | none =>
      show (Found.Pnp1354.allF (fl 3) || true || _) = true
      cases Found.Pnp1354.allF (fl 3) <;> rfl
    | some w => rw [h1 w rfl]; exact b

end Found.Pnp1856

#print axioms Found.Pnp1856.recOk_cl
