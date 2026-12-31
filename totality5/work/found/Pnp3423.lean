/-
  T330 piece 3423. found/Pnp3423 -- chain 3, step 18t-11h-20x(b5d): the caps of the constant steps.
  The variable step of the slot compiler at input i is the fold value with no slot, the single input wire i and depth
  0; it is within the caps CapV T G B K Sc Kw D when i is at most B and Kw is at least 1 (var_cap). The nil step and
  the default value have no slot and no wire, and are within every cap (nil_cap, dflt_cap).
    * var_cap, nil_cap, dflt_cap.
  CIC dependence: none.
-/
import found.Pnp3422
namespace Found.Pnp3423
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3332 (WR SR)
open Found.Pnp3336 (crTy encC crOps)
open Found.Pnp3402 (CapV CapW CapS)

variable {G : List Ty}

/-- **the caps of the variable step.** -/
theorem var_cap (T G1 B K Sc Kw D : Nat) (R : Tm G .nat) (psL : Tm G (.list .nat))
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) (i : Ty.D .nat) (hi : Nat.le i B) (hKw : 1 <= Kw) :
    CapV T G1 B K Sc Kw D (den (crOps R psL tab).opVar (Env.cons i r)) := by
  refine ⟨[], [((i, false), false)], 0, rfl, ⟨True.intro, fun s hs => ?_, Nat.zero_le Sc⟩, ⟨fun w hw => ?_, hKw⟩, Nat.zero_le D⟩
  · cases hs
  · cases hw with
    | head => exact hi
    | tail _ h' => cases h'

/-- **the caps of the nil step.** -/
theorem nil_cap (T G1 B K Sc Kw D : Nat) (R : Tm G .nat) (psL : Tm G (.list .nat))
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) :
    CapV T G1 B K Sc Kw D (den (crOps R psL tab).opNil r) := by
  refine ⟨[], [], 0, rfl, ⟨True.intro, fun s hs => ?_, Nat.zero_le Sc⟩, ⟨fun w hw => ?_, Nat.zero_le Kw⟩, Nat.zero_le D⟩
  · cases hs
  · cases hw

/-- **the caps of the default value.** -/
theorem dflt_cap (T G1 B K Sc Kw D : Nat) (R : Tm G .nat) (psL : Tm G (.list .nat))
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) :
    CapV T G1 B K Sc Kw D (den (crOps R psL tab).opDflt r) := by
  refine ⟨[], [], 0, rfl, ⟨True.intro, fun s hs => ?_, Nat.zero_le Sc⟩, ⟨fun w hw => ?_, Nat.zero_le Kw⟩, Nat.zero_le D⟩
  · cases hs
  · cases hw

end Found.Pnp3423

#print axioms Found.Pnp3423.var_cap
#print axioms Found.Pnp3423.nil_cap
#print axioms Found.Pnp3423.dflt_cap
