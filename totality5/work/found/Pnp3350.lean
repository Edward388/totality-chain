/-
  T330 piece 3350. found/Pnp3350 -- chain 3, step 18t-11h-19b: the formula of the satisfiability decider as a term,
  and two constants of its table.
  The satisfiability decider of window 4 (Pnp3293, Pnp3295) runs the table on the formula wrapA (tr n' (orRest k f)).
  wfT k bits computes its bit code from the bit code of f: the tokens of f (toksT, Pnp3031), the tokens of orRest k f
  (orRestT, Pnp3040), the tokens of wrapA (tr n' -) with n' the first context entry (wtT, Pnp3032) and back to the bit
  code (encTk, Pnp3349); so den (wfT k bits) = encA (wrapA (tr n' (orRest k f))) [] (den_wfT). Its moduli stay at most
  M when those of f do (mods_wf, from orRest_shape, mods_tr and mods_wrap of window 4). With this formula, the degree
  n' + 1 and kd = 1, the terms ffSQT and ffMsQT of Pnp3348 compute window 4's satSQ and satMsQ (den_satSQT,
  den_satMsQT): the number of seed products and the moduli of the SYM function of the decider's table.
    * wfT, den_wfT, mods_wf, satSQT, den_satSQT, satMsQT, den_satMsQT.
  CIC dependence: none.
-/
import found.Pnp3349
import found.Pnp3348
import found.Pnp3040
import found.Pnp3032
import found.Pnp3295
namespace Found.Pnp3350
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3025 (TokT)
open Found.Pnp3023 (tkA)
open Found.Pnp815 (AF dpA)
open Found.Pnp821 (encA)
open Found.Pnp3031 (toksT den_toks)
open Found.Pnp3040 (orRestT den_orRestT)
open Found.Pnp3032 (wtT den_wtT)
open Found.Pnp3349 (encTk den_encTk)
open LibAccModelTr (tr wrapA ModLe mods_tr mods_wrap)
open LibAccRestrict (orRest orRest_shape)

variable {G : List Ty}

/-- the bit code of wrapA (tr n' (orRest k f)), n' the first context entry. -/
def wfT (k : Tm (.nat :: G) .nat) (bits : Tm (.nat :: G) (.list .bool)) : Tm (.nat :: G) (.list .bool) :=
  encTk (wtT (orRestT k (toksT bits)))

/-- **the term wfT computes the formula of the satisfiability decider.** -/
theorem den_wfT (k : Tm (.nat :: G) .nat) (bits : Tm (.nat :: G) (.list .bool)) (r : Env G) (n : Nat) (f : AF)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f []) :
    den (wfT k bits) (Env.cons (t := .nat) n r) = encA (wrapA (tr n (orRest (den k (Env.cons (t := .nat) n r)) f))) [] :=
  den_encTk _ _ _ (den_wtT _ r n _ (den_orRestT k _ _ f (den_toks bits _ f hb)))

/-- the moduli of the decider's formula. -/
theorem mods_wf (n k M : Nat) (f : AF) (hM : ModLe M f) :
    LibAccPrimeList.ModsOK (fun m => m <= M) (wrapA (tr n (orRest k f))) :=
  mods_wrap _ _ (Found.Pnp3046.mods_mono _ _ (fun _ h => h.2) _ (mods_tr n M _ (orRest_shape k f M hM).1))

section
variable (psL : Tm (.nat :: G) (.list .nat)) (M : Nat) (k B : Tm (.nat :: G) .nat) (bits : Tm (.nat :: G) (.list .bool))

/-- the number of seed products of the decider's table. -/
def satSQT : Tm (.nat :: G) .nat :=
  Found.Pnp3348.ffSQT (.succ (.var .z)) (LibAccFactor.psUp LibAccFactorD.facF M).length psL LibAccFactorD.facF M (.succ .zero) B (wfT k bits)

/-- **satSQT computes window 4's satSQ.** -/
theorem den_satSQT (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (satSQT psL M k B bits) (Env.cons (t := .nat) n r) =
      Found.Pnp3295.satSQ n (den k (Env.cons (t := .nat) n r)) M (den B (Env.cons (t := .nat) n r)) f := by
  refine (Found.Pnp3348.den_ffSQT (.succ (.var .z)) (LibAccFactor.psUp LibAccFactorD.facF M).length psL LibAccFactorD.facF M (.succ .zero) B (wfT k bits)
    (Env.cons (t := .nat) n r) _ (den_wfT k bits r n f hb) (mods_wf n _ M f hM)).trans ?_
  rw [hp]
  rfl

/-- the moduli of the decider's SYM function. -/
def satMsQT : Tm (.nat :: G) (.list .nat) :=
  Found.Pnp3348.ffMsQT (.succ (.var .z)) (LibAccFactor.psUp LibAccFactorD.facF M).length psL LibAccFactorD.facF M (.succ .zero) B (wfT k bits)

/-- **satMsQT computes window 4's satMsQ.** -/
theorem den_satMsQT (r : Env G) (n : Nat) (f : AF) (hM : ModLe M f)
    (hb : den bits (Env.cons (t := .nat) n r) = encA f [])
    (hp : den psL (Env.cons (t := .nat) n r) = LibAccFactor.psUp LibAccFactorD.facF M) :
    den (satMsQT psL M k B bits) (Env.cons (t := .nat) n r) =
      Found.Pnp3295.satMsQ n (den k (Env.cons (t := .nat) n r)) M (den B (Env.cons (t := .nat) n r)) f := by
  refine (Found.Pnp3348.den_ffMsQT (.succ (.var .z)) (LibAccFactor.psUp LibAccFactorD.facF M).length psL LibAccFactorD.facF M (.succ .zero) B (wfT k bits)
    (Env.cons (t := .nat) n r) _ (den_wfT k bits r n f hb) (mods_wf n _ M f hM)).trans ?_
  rw [hp]
  rfl
end

end Found.Pnp3350

#print axioms Found.Pnp3350.den_wfT
#print axioms Found.Pnp3350.mods_wf
#print axioms Found.Pnp3350.den_satSQT
#print axioms Found.Pnp3350.den_satMsQT
