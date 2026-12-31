/-
  T330 piece 3348. found/Pnp3348 -- chain 3, step C3-7 s4 (18t-11h-18b): window 4's AND list LDQ and the parts of its
  SYM function FDQ from the bit code, by TL terms, with the seed table computed by the front program.
  vecsQT maps frontAt (Pnp3347) over the layer list, reading each layer's prime, so it computes the seed vectors
  vecsOf (FsQ e B t) Gl (den_vecsQT). With the round count LmT R (dpT bits) (Pnp3048, Pnp3042), the slot count tFT and
  eOfT B, the term LDQT is window 4's LDQ n R ps fac f kd B (den_LDQT), and ffSQT, ffMsQT are the number of seed
  products and the moduli of FDQ (den_ffSQT, den_ffMsQT); the output sign is ffFlT of Pnp3342.
    * vecsQT, vecsQ_aux, fs_congr, frontAt_x, den_vecsQT, LmQT, tQT, GQT, den_GQT, pfQT, den_pfQT, LDQT, den_LDQT, ffSQT, den_ffSQT, ffMsQT,
      den_ffMsQT.
  CIC dependence: none.
-/
import found.Pnp3347
import found.Pnp3342
import found.Pnp3048
import found.Pnp3042
import found.Pnp3292
namespace Found.Pnp3348
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 den_wk1)
open Found.Pnp2989 (lenT)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3306 (glTy encGL glOfT den_glOfT)
open Found.Pnp3307 (bdOfT den_bdOfT)
open Found.Pnp3308 (msOfT den_msOfT)
open Found.Pnp3310 (vTy)
open Found.Pnp3311 (prodT den_prodT den_lenS)
open Found.Pnp3046 (meT den_meT tabE numT den_numT)
open Found.Pnp3050 (tFT den_tFT tabP)
open Found.Pnp3048 (LmT den_LmT eOfT den_eOfT)
open Found.Pnp3042 (dpT den_dpT)
open Found.Pnp3347 (frontAt den_frontAt)
open Found.Pnp3342 (glT den_glT)
open Found.Pnp3340 (wT den_wT)
open Found.Pnp3331 (symST den_symST)
open Found.Pnp815 (AF dpA)
open Found.Pnp821 (encA)
open LibAccLayerC (LG)
open LibAccFqRounds (mapL)
open LibAccPrimeList (ModsOK)
open LibAccSymClosedMD (LmOf eOf tF)

variable {G : List Ty}

/-- the seed vectors of the layers, by the front program at each layer's prime. -/
def vecsQT (Gt : Tm G (.list glTy)) (eT BT tT : Tm G .nat) : Tm G (.list vTy) :=
  mapGT (frontAt (.fst (.snd (.var .z))) (ren eT (wk1 glTy)) (ren BT (wk1 glTy)) (ren tT (wk1 glTy))) Gt

theorem vecsQ_aux (e B t : Nat) : forall Gl : List (List LG × Nat × Nat × Nat),
    mapL (fun x : Ty.D glTy => Found.Pnp3286.FsQ e B t x.2.1) (Gl.map encGL) =
      LibAccMixedField.vecsOf (Found.Pnp3286.FsQ e B t) Gl
  | [] => rfl
  | (_, _, _, _) :: Gl => congrArg (List.cons _) (vecsQ_aux e B t Gl)

theorem fs_congr (a a' b b' c c' q q' : Nat) (ha : a = a') (hb : b = b') (hc : c = c') (hq : q = q') :
    Found.Pnp3286.FsQ a b c q = Found.Pnp3286.FsQ a' b' c' q' := by
  subst ha hb hc hq
  rfl

theorem frontAt_x (eT BT tT : Tm G .nat) (r : Env G) (x : Ty.D glTy) :
    den (frontAt (.fst (.snd (.var .z))) (ren eT (wk1 glTy)) (ren BT (wk1 glTy)) (ren tT (wk1 glTy))) (Env.cons x r) =
      Found.Pnp3286.FsQ (den eT r) (den BT r) (den tT r) x.2.1 :=
  (den_frontAt _ _ _ _ (Env.cons x r)).trans
    (fs_congr _ (den eT r) _ (den BT r) _ (den tT r) _ x.2.1 (den_wk1 glTy eT r x) (den_wk1 glTy BT r x) (den_wk1 glTy tT r x) rfl)

theorem den_vecsQT (Gt : Tm G (.list glTy)) (eT BT tT : Tm G .nat) (r : Env G)
    (Gl : List (List LG × Nat × Nat × Nat)) (hG : den Gt r = Gl.map encGL) :
    den (vecsQT Gt eT BT tT) r = LibAccMixedField.vecsOf (Found.Pnp3286.FsQ (den eT r) (den BT r) (den tT r)) Gl := by
  refine (den_mapGT _ _ r).trans ?_
  refine (congrArg (mapL _) hG).trans ?_
  refine Eq.trans ?_ (vecsQ_aux (den eT r) (den BT r) (den tT r) Gl)
  exact Found.Pnp3146.map_congr _ _ (frontAt_x eT BT tT r) _

section
variable (n : Tm G .nat) (R0 : Nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat) (kd B : Tm G .nat)
  (bits : Tm G (.list .bool))

/-- the round count LmOf R (dpA f). -/
def LmQT : Tm G .nat := LmT R0 (dpT bits)

/-- the slot count tF at that round count. -/
def tQT : Tm G .nat := tFT (tabP fac M) n (LmQT R0 bits) bits

/-- the layer list. -/
def GQT : Tm G (.list glTy) := glT n (numT R0) psL fac M kd B (LmQT R0 bits) bits

theorem den_GQT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (GQT n R0 psL fac M kd B bits) r =
      (LibAccToLCGL.glOf (LibAccToLC.toSlots (den n r) R0 (den psL r) fac f) R0 (den psL r) (den kd r) (den B r)
        (tF (den n r) R0 (den psL r) fac f (LmOf R0 (dpA f))) (Nat.succ (LmOf R0 (dpA f)))).map encGL := by
  have h := den_glT n (numT R0) psL fac M kd B (LmQT R0 bits) bits r f hb hm
  rw [den_numT, LmQT, den_LmT, den_dpT bits r f hb] at h
  exact h

/-- the seed products with the computed seed table. -/
def pfQT : Tm G (.list (.list Found.Pnp3311.tTy)) :=
  prodT (vecsQT (GQT n R0 psL fac M kd B bits) (eOfT B) B (tQT n R0 fac M bits))

theorem den_pfQT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (pfQT n R0 psL fac M kd B bits) r =
      LibAccSymClosedMD.PF (den n r) R0 (den psL r) fac f (den kd r) (den B r) (LmOf R0 (dpA f))
        (Found.Pnp3286.FsQ (eOf (den B r)) (den B r) (tF (den n r) R0 (den psL r) fac f (LmOf R0 (dpA f)))) := by
  have ht : den (tQT n R0 fac M bits) r = tF (den n r) R0 (den psL r) fac f (LmOf R0 (dpA f)) := by
    rw [tQT, den_tFT R0 (den psL r) fac M n (LmQT R0 bits) bits r f hb hm, LmQT, den_LmT, den_dpT bits r f hb]
  refine (den_prodT _ r).trans (congrArg LibAccProdBad.prodL' ?_)
  rw [den_vecsQT _ _ _ _ r _ (den_GQT n R0 psL fac M kd B bits r f hb hm), den_eOfT, ht]

/-- **window 4's AND list LDQ from the bit code.** -/
def LDQT : Tm G (.list (.list .nat)) :=
  symST (GQT n R0 psL fac M kd B bits) (bdOfT (GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits))
    (wT n (numT R0) psL fac M bits) (pfQT n R0 psL fac M kd B bits)

theorem den_LDQT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (LDQT n R0 psL fac M kd B bits) r = Found.Pnp3292.LDQ (den n r) R0 (den psL r) fac f (den kd r) (den B r) := by
  have hG := den_GQT n R0 psL fac M kd B bits r f hb hm
  refine (den_symST _ _ _ _ r _ _ _ _ _ hG).trans ?_
  have hw := den_wT n (numT R0) psL fac M bits r f hb hm
  rw [den_numT] at hw
  rw [den_bdOfT _ _ r _ hG, den_meT fac M bits r f hb hm, hw]
  exact congrArg (LibAccSumSym.symS _ _ _ _ _ _ _) (den_pfQT n R0 psL fac M kd B bits r f hb hm)

/-- the number of seed products of FDQ. -/
def ffSQT : Tm G .nat := lenT (pfQT n R0 psL fac M kd B bits)

theorem den_ffSQT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (ffSQT n R0 psL fac M kd B bits) r =
      Found.Pnp2937.ffS (den n r) R0 (den psL r) fac f (den kd r) (den B r) (LmOf R0 (dpA f))
        (Found.Pnp3286.FsQ (eOf (den B r)) (den B r) (tF (den n r) R0 (den psL r) fac f (LmOf R0 (dpA f)))) :=
  (den_lenS _ r).trans (congrArg LibAccTopOne.lenS (den_pfQT n R0 psL fac M kd B bits r f hb hm))

/-- the moduli of FDQ. -/
def ffMsQT : Tm G (.list .nat) :=
  msOfT (GQT n R0 psL fac M kd B bits) (bdOfT (GQT n R0 psL fac M kd B bits) (meT (tabE fac M) bits)) (numT 1)
    (ffSQT n R0 psL fac M kd B bits)

theorem den_ffMsQT (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (ffMsQT n R0 psL fac M kd B bits) r =
      Found.Pnp2937.ffMs (den n r) R0 (den psL r) fac f (den kd r) (den B r) (LmOf R0 (dpA f))
        (Found.Pnp3286.FsQ (eOf (den B r)) (den B r) (tF (den n r) R0 (den psL r) fac f (LmOf R0 (dpA f)))) := by
  have hG := den_GQT n R0 psL fac M kd B bits r f hb hm
  rw [ffMsQT, den_msOfT _ _ _ _ r _ hG, den_bdOfT _ _ r _ hG, den_meT fac M bits r f hb hm, den_numT,
    den_ffSQT n R0 psL fac M kd B bits r f hb hm]
  rfl
end

end Found.Pnp3348

#print axioms Found.Pnp3348.vecsQ_aux
#print axioms Found.Pnp3348.fs_congr
#print axioms Found.Pnp3348.frontAt_x
#print axioms Found.Pnp3348.den_vecsQT
#print axioms Found.Pnp3348.den_GQT
#print axioms Found.Pnp3348.den_pfQT
#print axioms Found.Pnp3348.den_LDQT
#print axioms Found.Pnp3348.den_ffSQT
#print axioms Found.Pnp3348.den_ffMsQT
