/-
  T330 piece 3342. found/Pnp3342 -- chain 3, step C3-7 s4 (18t-11h-17): the three parts of window 4's SYM function FF
  from the bit code of a formula, by TL terms.
  FF n R ps fac f kd B Lm Fs is the threshold form xb (majZ S (nest Ms c)) Fl (Pnp2937 ff_parts) with S = ffS (the
  number of seed products), Ms = ffMs (the moduli, outermost first) and Fl = ffFl (the output sign of compF). With the
  terms of Pnp3340 these are ffST = lenT of the seed products, ffMsT = msOfT over the layer list and its bounds, and
  ffFlT = the sign of the placed output wire (den_ffST, den_ffMsT, den_ffFlT).
    * glT, den_glT, pfT, den_pfT, ffST, den_ffST, ffMsT, den_ffMsT, ffFlT, den_ffFlT.
  CIC dependence: none.
-/
import found.Pnp3340
import found.Pnp2937
namespace Found.Pnp3342
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (hdT den_hd lenT)
open Found.Pnp3046 (meT den_meT tabE numT den_numT)
open Found.Pnp3050 (tFT den_tFT tabP)
open Found.Pnp3306 (glTy encGL glOfT den_glOfT)
open Found.Pnp3307 (bdOfT den_bdOfT)
open Found.Pnp3308 (msOfT den_msOfT)
open Found.Pnp3310 (vTy nthG vecsT den_vecsT)
open Found.Pnp3311 (prodT den_prodT den_lenS)
open Found.Pnp3304 (slTy encSl)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open Found.Pnp3332 (compRF compF_inst)
open Found.Pnp3334 (mapL_lm)
open Found.Pnp3338 (crT den_crT instWT den_instWT toSlotsT den_toSlotsT)
open LibAccToLC (compF toSlots)
open LibAccPrimeList (ModsOK)

variable {G : List Ty}

section
variable (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat) (kd B Lm : Tm G .nat)
  (ST : Tm G (.list vTy)) (bits : Tm G (.list .bool))

/-- the layer list glOf ... (Lm + 1). -/
def glT : Tm G (.list glTy) := glOfT (toSlotsT n R psL fac M bits) R psL kd B (tFT (tabP fac M) n Lm bits) (.succ Lm)

theorem den_glT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (glT n R psL fac M kd B Lm bits) r =
      (LibAccToLCGL.glOf (toSlots (den n r) (den R r) (den psL r) fac f) (den R r) (den psL r) (den kd r) (den B r)
        (LibAccSymClosedMD.tF (den n r) (den R r) (den psL r) fac f (den Lm r)) (Nat.succ (den Lm r))).map encGL := by
  have hS : den (toSlotsT n R psL fac M bits) r = (toSlots (den n r) (den R r) (den psL r) fac f).map encSl :=
    (den_toSlotsT n R psL fac M bits r f hb hm).trans (mapL_lm _ _)
  rw [glT, den_glOfT _ _ _ _ _ _ _ r _ hS, den_tFT (den R r) (den psL r) fac M n Lm bits r f hb hm]
  rfl

/-- the seed products PF. -/
def pfT : Tm G (.list (.list Found.Pnp3311.tTy)) := prodT (vecsT ST (glT n R psL fac M kd B Lm bits))

theorem den_pfT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (pfT n R psL fac M kd B Lm ST bits) r =
      LibAccSymClosedMD.PF (den n r) (den R r) (den psL r) fac f (den kd r) (den B r) (den Lm r) (nthG [] (den ST r)) :=
  (den_prodT _ r).trans (congrArg LibAccProdBad.prodL' (den_vecsT _ _ r _ (den_glT n R psL fac M kd B Lm bits r f hb hm)))

/-- the number of seed products ffS. -/
def ffST : Tm G .nat := lenT (pfT n R psL fac M kd B Lm ST bits)

theorem den_ffST (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (ffST n R psL fac M kd B Lm ST bits) r =
      Found.Pnp2937.ffS (den n r) (den R r) (den psL r) fac f (den kd r) (den B r) (den Lm r) (nthG [] (den ST r)) :=
  (den_lenS _ r).trans (congrArg LibAccTopOne.lenS (den_pfT n R psL fac M kd B Lm ST bits r f hb hm))

/-- the moduli ffMs. -/
def ffMsT : Tm G (.list .nat) :=
  msOfT (glT n R psL fac M kd B Lm bits) (bdOfT (glT n R psL fac M kd B Lm bits) (meT (tabE fac M) bits)) (numT 1)
    (ffST n R psL fac M kd B Lm ST bits)

theorem den_ffMsT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (ffMsT n R psL fac M kd B Lm ST bits) r =
      Found.Pnp2937.ffMs (den n r) (den R r) (den psL r) fac f (den kd r) (den B r) (den Lm r) (nthG [] (den ST r)) := by
  have hG := den_glT n R psL fac M kd B Lm bits r f hb hm
  rw [ffMsT, den_msOfT _ _ _ _ r _ hG, den_bdOfT _ _ r _ hG, den_meT fac M bits r f hb hm, den_numT,
    den_ffST n R psL fac M kd B Lm ST bits r f hb hm]
  rfl

/-- the output sign ffFl. -/
def ffFlT : Tm G .bool :=
  .snd (.lett (hdT (.pair (.pair .zero .ff) .ff) (.fst (.snd (crT R psL fac M bits)))) (instWT n))

theorem den_ffFlT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (ffFlT n R psL fac M bits) r =
      Found.Pnp2937.ffFl (den n r) (den R r) (den psL r) fac f (den kd r) (den B r) (den Lm r) (nthG [] (den ST r)) := by
  have e : den (hdT (G := G) (.pair (.pair .zero .ff) .ff) (.fst (.snd (crT R psL fac M bits)))) r =
      (compRF (den R r) (den psL r) fac f).2 := by
    rw [den_hd]
    show lcase _ (fun x _ => x) (den (crT R psL fac M bits) r).2.1 = _
    rw [den_crT R psL fac M bits r f hb hm]
    rfl
  show (den (instWT n) (Env.cons (den (hdT (G := G) (.pair (.pair .zero .ff) .ff) (.fst (.snd (crT R psL fac M bits)))) r) r)).2 = _
  rw [e, den_instWT]
  exact congrArg (fun p : List LibAccTimedSlots.Slot × (Nat × Bool) => p.2.2) (compF_inst (den R r) (den psL r) fac f (den n r)).symm
end

end Found.Pnp3342

#print axioms Found.Pnp3342.den_glT
#print axioms Found.Pnp3342.den_pfT
#print axioms Found.Pnp3342.den_ffST
#print axioms Found.Pnp3342.den_ffMsT
#print axioms Found.Pnp3342.den_ffFlT
