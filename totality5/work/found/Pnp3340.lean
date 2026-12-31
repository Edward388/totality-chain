/-
  T330 piece 3340. found/Pnp3340 -- chain 3, step C3-7 s4 (18t-11h-16): window 4's AND list LF from the bit code of a
  formula, by TL terms.
  The output wire of compF at offset n is the head wire of the fold value of crOps placed at n (wT, den_wT, by
  compF_inst). With the slot list toSlotsT (Pnp3338), the layer list glOfT (Pnp3306), the bounds bdOfT (Pnp3307) of the
  largest MOD exponent meT (Pnp3046), the slot-count term tFT (Pnp3050) and the seed products prodT (vecsT ST ...)
  (Pnp3310, Pnp3311), the term symST (Pnp3331) computes window 4's LF n R ps fac f kd B Lm with the seed table read
  from ST (LFT, den_LFT).
    * wT, den_wT, LFT, den_LFT.
  CIC dependence: none.
-/
import found.Pnp3338
import found.Pnp3331
namespace Found.Pnp3340
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (hdT den_hd)
open Found.Pnp3046 (meT den_meT tabE)
open Found.Pnp3050 (tFT den_tFT tabP)
open Found.Pnp3306 (glTy encGL glOfT den_glOfT)
open Found.Pnp3307 (bdOfT den_bdOfT)
open Found.Pnp3310 (vTy nthG vecsT den_vecsT)
open Found.Pnp3311 (prodT den_prodT)
open Found.Pnp3331 (symST den_symST)
open Found.Pnp3304 (slTy encSl)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp3332 (compRF compF_inst)
open Found.Pnp3334 (wrTy mapL_lm)
open Found.Pnp3336 (encC)
open Found.Pnp3338 (crT den_crT instWT den_instWT toSlotsT den_toSlotsT)
open LibAccToLC (compF toSlots)
open LibAccPrimeList (ModsOK)

variable {G : List Ty}

/-- the output wire index of compF at offset n. -/
def wT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat) (bits : Tm G (.list .bool)) :
    Tm G .nat :=
  .fst (.lett (hdT (.pair (.pair .zero .ff) .ff) (.fst (.snd (crT R psL fac M bits)))) (instWT n))

theorem den_wT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (wT n R psL fac M bits) r = (compF (den R r) (den psL r) fac f (den n r)).2.1 := by
  have e : den (hdT (G := G) (.pair (.pair .zero .ff) .ff) (.fst (.snd (crT R psL fac M bits)))) r =
      (compRF (den R r) (den psL r) fac f).2 := by
    rw [den_hd]
    show lcase _ (fun x _ => x) (den (crT R psL fac M bits) r).2.1 = _
    rw [den_crT R psL fac M bits r f hb hm]
    rfl
  show (den (instWT n) (Env.cons (den (hdT (G := G) (.pair (.pair .zero .ff) .ff) (.fst (.snd (crT R psL fac M bits)))) r) r)).1 = _
  rw [e, den_instWT]
  exact congrArg (fun p : List LibAccTimedSlots.Slot × (Nat × Bool) => p.2.1) (compF_inst (den R r) (den psL r) fac f (den n r)).symm

/-- **window 4's AND list LF as a TL term.** -/
def LFT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat) (kd B Lm : Tm G .nat)
    (ST : Tm G (.list vTy)) (bits : Tm G (.list .bool)) : Tm G (.list (.list .nat)) :=
  symST (glOfT (toSlotsT n R psL fac M bits) R psL kd B (tFT (tabP fac M) n Lm bits) (.succ Lm))
    (bdOfT (glOfT (toSlotsT n R psL fac M bits) R psL kd B (tFT (tabP fac M) n Lm bits) (.succ Lm)) (meT (tabE fac M) bits))
    (wT n R psL fac M bits)
    (prodT (vecsT ST (glOfT (toSlotsT n R psL fac M bits) R psL kd B (tFT (tabP fac M) n Lm bits) (.succ Lm))))

theorem den_LFT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat) (kd B Lm : Tm G .nat)
    (ST : Tm G (.list vTy)) (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f [])
    (hm : ModsOK (fun m => m <= M) f) :
    den (LFT n R psL fac M kd B Lm ST bits) r =
      LibAccSymClosedMD.LF (den n r) (den R r) (den psL r) fac f (den kd r) (den B r) (den Lm r) (nthG [] (den ST r)) := by
  have hS : den (toSlotsT n R psL fac M bits) r = (toSlots (den n r) (den R r) (den psL r) fac f).map encSl :=
    (den_toSlotsT n R psL fac M bits r f hb hm).trans (mapL_lm _ _)
  have ht : den (tFT (tabP fac M) n Lm bits) r = LibAccSymClosedMD.tF (den n r) (den R r) (den psL r) fac f (den Lm r) :=
    den_tFT (den R r) (den psL r) fac M n Lm bits r f hb hm
  have hG : den (glOfT (toSlotsT n R psL fac M bits) R psL kd B (tFT (tabP fac M) n Lm bits) (.succ Lm)) r =
      (LibAccToLCGL.glOf (toSlots (den n r) (den R r) (den psL r) fac f) (den R r) (den psL r) (den kd r) (den B r)
        (LibAccSymClosedMD.tF (den n r) (den R r) (den psL r) fac f (den Lm r)) (Nat.succ (den Lm r))).map encGL := by
    rw [den_glOfT _ _ _ _ _ _ _ r _ hS, ht]
    rfl
  refine (den_symST _ _ _ _ r _ _ _ _ _ hG).trans ?_
  rw [den_bdOfT _ _ r _ hG, den_meT fac M bits r f hb hm, den_wT n R psL fac M bits r f hb hm]
  exact congrArg (LibAccSumSym.symS _ _ _ _ _ _ _) ((den_prodT _ r).trans (congrArg LibAccProdBad.prodL' (den_vecsT _ _ r _ hG)))

end Found.Pnp3340

#print axioms Found.Pnp3340.den_wT
#print axioms Found.Pnp3340.den_LFT
