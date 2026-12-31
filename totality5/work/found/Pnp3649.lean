/-
  T330 piece 3649. found/Pnp3649 -- chain 3, step c5d-15c: the bound-list and seed-count value bounds for the
  slot-list form of the layer list.
  On inputs RT3 the layer list is the slot-list term glOfT S R ps kd B (tFS Lm S) (Lm + 1) (Pnp3487, Pnp3489), whose
  value is window 4's glOf of the slots (den_glS). As for glT (Pnp3648), LayOK at every modulus index up to K gives
  LayOK at every entry (lay_glS), so the bound-list term over it has value bound V (vb_bdOf_glS). The seed count is the
  length of the seed product pfS (Pnp3501); it has value bound W when the product does and 6 (its length) + 2 <= W
  (vb_nS, by vb_len of Pnp3003).
    * lay_glS, vb_bdOf_glS, vb_nS.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3648
import found.Pnp3501
import found.Pnp3003

namespace Found.Pnp3649
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3306 (glTy encGL glOfT)
open Found.Pnp3304 (slTy encSl)
open Found.Pnp3307 (bdOfT)
open Found.Pnp3310 (vTy)
open Found.Pnp3487 (tFS den_glS)
open Found.Pnp3648 (LayOK lay_glOf hx_of)

variable {G : List Ty}

/-- **LayOK at every entry of the slot-list layer list.** -/
theorem lay_glS (n R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat)) (S : Tm G (.list slTy)) (r : Env G)
    (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (LibAccToLC.toSlots (den n r) (den R r) (den ps r) fac f).map encSl) (K M E : Nat)
    (hkd : Nat.le (den kd r) K) (hps : forall i : Nat, Nat.lt i (den R r) -> LibAccPrimeList.nthD (den ps r) i <= K)
    (hall : forall k, k <= K -> LayOK M E (den B r)
      (LibAccSymClosedMD.tF (den n r) (den R r) (den ps r) fac f (den Lm r)) k) :
    forall y, List.Mem y (den (glOfT S R ps kd B (tFS Lm S) (.succ Lm)) r) -> LayOK M E y.2.2.1 y.2.2.2 y.2.1 := by
  rw [den_glS n R kd B Lm ps S r fac f hS]
  intro y hy
  have h := lay_glOf _ (den R r) (den ps r) (den kd r) (den B r) _ K hkd hps _ y hy
  rw [h.1, h.2.1]
  exact hall y.2.1 h.2.2

/-- **the bound-list term over the slot-list layer list has value bound V.** -/
theorem vb_bdOf_glS (n R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat)) (S : Tm G (.list slTy)) (r : Env G)
    (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (LibAccToLC.toSlots (den n r) (den R r) (den ps r) fac f).map encSl)
    (K M V : Nat) (E : Tm G .nat)
    (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 6 * 8 + 2 <= V) (h8M : 8 <= M)
    (hG : VB V (glOfT S R ps kd B (tFS Lm S) (.succ Lm)) r) (hE : VB V E r) (hEM : Nat.le (den E r) M)
    (hout : (cV (vc (.list (.prod .nat .nat)) (den (bdOfT (glOfT S R ps kd B (tFS Lm S) (.succ Lm)) E) r))).length <= V)
    (hkd : Nat.le (den kd r) K) (hps : forall i : Nat, Nat.lt i (den R r) -> LibAccPrimeList.nthD (den ps r) i <= K)
    (hall : forall k, k <= K -> LayOK M (den E r) (den B r)
      (LibAccSymClosedMD.tF (den n r) (den R r) (den ps r) fac f (den Lm r)) k) :
    VB V (bdOfT (glOfT S R ps kd B (tFS Lm S) (.succ Lm)) E) r :=
  Found.Pnp3509.vb_bdOfT M V h3 h8 h8M _ E r hG hE hEM hout
    (hx_of M (den E r) _ (lay_glS n R kd B Lm ps S r fac f hS K M (den E r) hkd hps hall))

/-- **the seed count (the length of the seed product) has value bound W.** -/
theorem vb_nS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat))
    (r : Env G) (W : Nat) (hP : VB W (Found.Pnp3501.pfS ST S R kd B Lm ps) r)
    (hl : 6 * (den (Found.Pnp3501.pfS ST S R kd B Lm ps) r).length + 2 <= W) :
    VB W (Found.Pnp2989.lenT (Found.Pnp3501.pfS ST S R kd B Lm ps)) r :=
  Found.Pnp3003.vb_len W _ r hP hl

end Found.Pnp3649

#print axioms Found.Pnp3649.lay_glS
#print axioms Found.Pnp3649.vb_bdOf_glS
#print axioms Found.Pnp3649.vb_nS
