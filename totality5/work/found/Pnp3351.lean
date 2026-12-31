/-
  T330 piece 3351. found/Pnp3351 -- chain 3, step 18t-11h-19c: the AND list and the output sign of the decider's table.
  Window 4's satisfiability table (Pnp3293, Pnp3295) has the AND list satLQ = prune n' (LMQ n' M B (orRest k f)), with
  LMQ the AND list LDQ at degree n' + 1 of the formula wrapA (tr n' (orRest k f)), and the output sign satFlQ = ffFl.
  With the formula term wfT of Pnp3350, LDQT of Pnp3348 and pruneT of Pnp2988, satLQT computes satLQ (den_satLQT), and
  ffFlT of Pnp3342 computes satFlQ (den_satFlQT; ffFl does not read its seed table, so any table term will do).
  With Pnp3350 every part of the decider's table (the AND list, the number of seed products, the moduli and the sign)
  is now a TL term of the bit code of f.
    * satLQT, den_satLQT, satFlQT, den_satFlQT.
  CIC dependence: none.
-/
import found.Pnp3350
import found.Pnp2988
namespace Found.Pnp3351
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp3350 (wfT den_wfT mods_wf)
open Found.Pnp3046 (numT den_numT)
open LibAccModelTr (ModLe)

variable {G : List Ty}

section
variable (psL : Tm (.nat :: G) (.list .nat)) (M : Nat) (k B : Tm (.nat :: G) .nat) (bits : Tm (.nat :: G) (.list .bool))

/-- the AND list of the decider's table. -/
def satLQT : Tm (.nat :: G) (.list (.list .nat)) :=
  Found.Pnp2988.pruneT (.var .z)
    (Found.Pnp3348.LDQT (.succ (.var .z)) (LibAccFactor.psUp LibAccFactorD.facF M).length psL LibAccFactorD.facF M (.succ .zero) B (wfT k bits))

/-- **satLQT computes window 4's satLQ.** -/
theorem den_satLQT (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (satLQT psL M k B bits) (Env.cons (t := .nat) n r) =
      Found.Pnp3293.satLQ n (den k (Env.cons (t := .nat) n r)) M (den B (Env.cons (t := .nat) n r)) f := by
  refine (Found.Pnp2988.den_prune _ _ _).trans ?_
  rw [Found.Pnp3348.den_LDQT (.succ (.var .z)) (LibAccFactor.psUp LibAccFactorD.facF M).length psL LibAccFactorD.facF M (.succ .zero) B (wfT k bits)
    (Env.cons (t := .nat) n r) _ (den_wfT k bits r n f hb) (mods_wf n _ M f hM), hp]
  rfl

/-- the output sign of the decider's table. -/
def satFlQT : Tm (.nat :: G) .bool :=
  Found.Pnp3342.ffFlT (.succ (.var .z)) (numT (LibAccFactor.psUp LibAccFactorD.facF M).length) psL LibAccFactorD.facF M (wfT k bits)

/-- **satFlQT computes window 4's satFlQ.** -/
theorem den_satFlQT (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (satFlQT psL M k bits) (Env.cons (t := .nat) n r) =
      Found.Pnp3295.satFlQ n (den k (Env.cons (t := .nat) n r)) M (den B (Env.cons (t := .nat) n r)) f := by
  refine (Found.Pnp3342.den_ffFlT (.succ (.var .z)) (numT (LibAccFactor.psUp LibAccFactorD.facF M).length) psL LibAccFactorD.facF M
    (.succ .zero) B .zero .nil (wfT k bits) (Env.cons (t := .nat) n r) _ (den_wfT k bits r n f hb) (mods_wf n _ M f hM)).trans ?_
  rw [den_numT, hp]
  rfl
end

end Found.Pnp3351

#print axioms Found.Pnp3351.den_satLQT
#print axioms Found.Pnp3351.den_satFlQT
