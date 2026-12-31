/-
  T330 piece 3502. found/Pnp3502 -- chain 3, step c5d-12e: the seed-product term and its count, by value.
  pfS (Pnp3501) denotes window 4's seed products PF (den_pfS), so its length is the count ffS of Pnp2937 (den_ffSS).
  There are at most a^(c + 1) products when every table entry has at most a entries and Lm <= c (len_pfS, from
  Pnp3500 len_prod), so the count term lenT pfS stays below W when pfS does and 6 a^(c + 1) + 2 <= W (vb_ffSS).
    * den_pfS, ffSS, den_ffSS, len_pfS, vb_ffSS.
  CIC dependence: none.
-/
import found.Pnp3501
import found.Pnp3342
namespace Found.Pnp3502
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp3001 (VB)
open Found.Pnp2989 (lenT)
open Found.Pnp3304 (slTy encSl)
open Found.Pnp3310 (vTy nthG vecsT)
open Found.Pnp3311 (tTy prodT)
open Found.Pnp3487 (tFS den_glS)
open Found.Pnp3501 (pfS vec_ok len_vecsOf)
open LibAccToLC (toSlots)
open LibAccToLCGL (glOf len_glOf)
open LibAccMixedField (vecsOf)

section
variable {G : List Ty}

/-- **pfS denotes the seed products PF.** -/
theorem den_pfS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat))
    (r : Env G) (n : Tm G .nat) (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (toSlots (den n r) (den R r) (den ps r) fac f).map encSl) :
    den (pfS ST S R kd B Lm ps) r =
      LibAccSymClosedMD.PF (den n r) (den R r) (den ps r) fac f (den kd r) (den B r) (den Lm r) (nthG [] (den ST r)) :=
  (Found.Pnp3311.den_prodT _ r).trans
    (congrArg LibAccProdBad.prodL' (Found.Pnp3310.den_vecsT _ _ r _ (den_glS n R kd B Lm ps S r fac f hS)))

/-- the count of seed products. -/
def ffSS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat)) : Tm G .nat :=
  lenT (pfS ST S R kd B Lm ps)

theorem den_ffSS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat))
    (r : Env G) (n : Tm G .nat) (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (toSlots (den n r) (den R r) (den ps r) fac f).map encSl) :
    den (ffSS ST S R kd B Lm ps) r =
      Found.Pnp2937.ffS (den n r) (den R r) (den ps r) fac f (den kd r) (den B r) (den Lm r) (nthG [] (den ST r)) :=
  (Found.Pnp3311.den_lenS _ r).trans (congrArg LibAccTopOne.lenS (den_pfS ST S R kd B Lm ps r n fac f hS))

/-- **there are at most a^(c + 1) seed products.** -/
theorem len_pfS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat))
    (r : Env G) (n : Tm G .nat) (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (toSlots (den n r) (den R r) (den ps r) fac f).map encSl) (a e c : Nat) (ha : 1 <= a)
    (hlc : Nat.le (den Lm r) c)
    (hSTa : forall V, List.Mem V (den ST r) -> V.length <= a /\ forall t, List.Mem t V -> (cV (vc tTy t)).length <= e) :
    (den (pfS ST S R kd B Lm ps) r).length <= a ^ (c + 1) := by
  rw [den_pfS ST S R kd B Lm ps r n fac f hS]
  have hl : (vecsOf (nthG [] (den ST r)) (glOf (toSlots (den n r) (den R r) (den ps r) fac f) (den R r) (den ps r)
      (den kd r) (den B r) (LibAccSymClosedMD.tF (den n r) (den R r) (den ps r) fac f (den Lm r)) (Nat.succ (den Lm r)))).length <= c + 1 :=
    Nat.le_trans (Nat.le_of_eq ((len_vecsOf _ _).trans (len_glOf _ _ _ _ _ _ _))) (Nat.succ_le_succ hlc)
  exact Nat.le_trans (Found.Pnp3500.len_prod a _ (fun V hV => (vec_ok a e (den ST r) hSTa _ V hV).1))
    (Found.Pnp3202.pow_mono a _ ha (c + 1) hl)

/-- **the value bound of the count term.** -/
theorem vb_ffSS (ST : Tm G (.list vTy)) (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat))
    (r : Env G) (n : Tm G .nat) (fac : Nat -> List (Nat × Nat)) (f : Found.Pnp815.AF)
    (hS : den S r = (toSlots (den n r) (den R r) (den ps r) fac f).map encSl) (a e c W : Nat) (ha : 1 <= a)
    (hlc : Nat.le (den Lm r) c)
    (hSTa : forall V, List.Mem V (den ST r) -> V.length <= a /\ forall t, List.Mem t V -> (cV (vc tTy t)).length <= e)
    (hP : VB W (pfS ST S R kd B Lm ps) r) (h6 : 6 * a ^ (c + 1) + 2 <= W) : VB W (ffSS ST S R kd B Lm ps) r :=
  Found.Pnp3003.vb_len W _ r hP (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6
    (len_pfS ST S R kd B Lm ps r n fac f hS a e c ha hlc hSTa)) 2) h6)

end
end Found.Pnp3502

#print axioms Found.Pnp3502.den_pfS
#print axioms Found.Pnp3502.den_ffSS
#print axioms Found.Pnp3502.len_pfS
#print axioms Found.Pnp3502.vb_ffSS
