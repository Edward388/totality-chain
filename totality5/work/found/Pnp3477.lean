/-
  T330 piece 3477. found/Pnp3477 -- chain 3, step 18t-11h-20x(c5d-7): the slot compiler with the formula measures
  read off the formula.
  The inputs RT of cf_toSlots (Pnp3473) carry the fan-in K, depth D and size Z of the formula f with K, D, Z at most the
  input length. Taking K = fanA f, D = dpA f, Z = szA f these conditions hold by themselves: each is at most the nesting
  measure mz f (Pnp2374 fan_mz, sz_mz; Pnp3475 dp_mz), which is at most the code length |encA f []| (Pnp2374 mz_enc),
  and the code is the last variable of the input environment, so it is at most the input length; the token length
  is bounded the same way (Pnp3475 tk_le_enc). RT2 keeps only the certificate length A, the gate bound G1, the modulus
  bounds and the period bound as free parameters; RT2 implies RT (rt2_rt) and cf_toSlots2 is the slot compiler as one
  register program on RT2 (Owf219 cf_mono).
    * RT2, rt2_rt, cf_toSlots2.
  CIC dependence: none.
-/
import found.Pnp3473
import found.Pnp3475
namespace Found.Pnp3477
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF cf_mono)
open Found.Pnp3023 (tkA)
open Found.Pnp3214 (decE)
open Found.Pnp3304 (slTy)
open Found.Pnp3338 (litL facL toSlotsT)
open Found.Pnp3398 (QA)
open Found.Pnp3473 (GT RT bnd_len cf_toSlots)
open Found.Pnp815 (AF dpA szA)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)
open LibAccToLCShape (fanA)

/-- the inputs of the slot compiler with the fan-in, depth and size of the formula fixed. -/
def RT2 (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (z : List Bool) : Prop :=
  Exists fun r : Env GT => Exists fun f : AF => Exists fun A : Nat => Exists fun G1 : Nat => Exists fun Mx : Nat =>
  Exists fun P1 : Nat =>
    z = cV (envCode r) /\ QA (litL (G := GT) (facL fac 0 (Mt + 1))) r fac (r.get .z) G1 (fanA f) A (dpA f) (szA f) f /\
    3 <= G1 /\ ModsOK (fun m => m <= Mx) f /\ ModsOK (fun m => m <= Mt) f /\
    (forall y : Nat, List.Mem y (r.get (.s (.s .z))) -> y <= P1) /\ r.get (.s (.s (.s .z))) = encA f [] /\
    A <= z.length /\ Mx <= z.length /\ P1 <= z.length /\ G1 <= z.length

theorem rt2_rt (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (z : List Bool) (h : RT2 fac Mt z) : RT fac Mt z := by
  have ⟨r, f, A, G1, Mx, P1, ez, hq, hG, hmx, hmt, hP1, hb, hA, hMx, hP1s, hG1⟩ := h
  have he : (encA f []).length <= z.length := by
    rw [ez, ← hb]; exact bnd_len r (.s (.s (.s .z)))
  have hmz := Found.Pnp2374.mz_enc f
  exact ⟨r, f, fanA f, A, szA f, G1, dpA f, Mx, P1, ez, hq, hG, hmx, hmt, hP1, hb,
    Nat.le_trans (Nat.le_trans (Found.Pnp2374.fan_mz f) hmz) he, hA,
    Nat.le_trans (Nat.le_trans (Found.Pnp3475.dp_mz f) hmz) he,
    Nat.le_trans (Nat.le_trans (Found.Pnp2374.sz_mz f) hmz) he, hMx, hP1s, hG1,
    Nat.le_trans (Found.Pnp3475.tk_le_enc f) he⟩

/-- **the slot compiler is one register program on RT2.** -/
theorem cf_toSlots2 (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (hfac0 : fac 0 = []) :
    CompF (RT2 fac Mt) (fun z => cV (vc (.list slTy)
      (den (toSlotsT (G := GT) (.var .z) (.var (.s .z)) (.var (.s (.s .z))) fac Mt (.var (.s (.s (.s .z))))) (decE GT z)))) :=
  cf_mono _ _ _ (cf_toSlots fac Mt hfac0) (rt2_rt fac Mt)

end Found.Pnp3477

#print axioms Found.Pnp3477.rt2_rt
#print axioms Found.Pnp3477.cf_toSlots2
