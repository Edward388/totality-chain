/-
  T330 piece 3331. found/Pnp3331 -- chain 3, step C3-7 s4 (18t-11h-11): window 4's SYM gate symS as a TL term.
  symS gs k n t Gl Bd w ss is the AND list of the sum of the seed polynomials of the circuit (gs, k, n, t) :: Gl,
  with the negative part repeated (lastD M Ms - 1) times, where M = sqNat (k + 1) (depth2 #ss) and Ms is the modulus
  list of the remaining layers. symST builds it from polsST (Pnp3329), sumPT, symLT, lastDT (Pnp3315) and msOfT
  (Pnp3308), and reads back to symS on the code of any circuit (den_symST).
    * symST, den_symST.
  CIC dependence: none.
-/
import found.Pnp3329
import found.Pnp3315
namespace Found.Pnp3331
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (subT den_sub)
open Found.Pnp2989 (hdT tlT lenT den_len)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3307 (powNT den_powNT)
open Found.Pnp3306 (glTy encGL)
open Found.Pnp3308 (dGL sqNatT den_sqNatT depth2T den_depth2T aNT den_aNT hdBT tlBT den_tlBT den_fstHdB den_sndHdB msOfT den_msOfT)
open Found.Pnp3313 (pTy decP)
open Found.Pnp3315 (symLT den_symLT sumPT den_sumPT lastDT den_lastDT)
open Found.Pnp3329 (sE polsST den_polsST)
open LibAccLayerC (LG)
open LibAccTopMajC (GL)

variable {G : List Ty}

/-- **window 4's SYM AND list of a circuit code as a TL term.** -/
def symST (Glt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (w : Tm G .nat) (sst : Tm G (.list sE)) :
    Tm G (.list (.list .nat)) :=
  symLT (sumPT (polsST Glt Bt w sst))
    (subT (lastDT (sqNatT (.succ (.fst (.snd (hdT dGL Glt)))) (depth2T (lenT sst)))
      (msOfT (tlT Glt) (tlBT Bt) (mulT (numT 1) (mulT (powNT (numT 3) (depth2T (lenT sst))) (.fst (hdBT Bt))))
        (mulT (lenT sst) (powNT (aNT (depth2T (lenT sst)) (.snd (hdBT Bt))) (numT 1))))) (numT 1))

theorem den_symST (Glt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (w : Tm G .nat) (sst : Tm G (.list sE))
    (r : Env G) (gs : List LG) (k n t : Nat) (Gl : GL) (h : den Glt r = ((gs, k, n, t) :: Gl).map encGL) :
    den (symST Glt Bt w sst) r = LibAccSumSym.symS gs k n t Gl (den Bt r) (den w r) (den sst r) := by
  have hN : den (lenT sst) r = LibAccTopOne.lenS (den sst r) := (den_len sst r).trans (Found.Pnp3311.lenS_eq _).symm
  have hk : den (G := G) (.fst (.snd (hdT dGL Glt))) r = k :=
    congrArg (fun l : List (Ty.D glTy) => (lcase (den (dGL (G := G)) r) (fun x _ => x) l).2.1) h
  have hT : den (tlT Glt) r = Gl.map encGL := congrArg (fun l : List (Ty.D glTy) => lcase [] (fun _ tl => tl) l) h
  refine (den_symLT _ _ r).trans ?_
  rw [den_sumPT, den_polsST _ _ _ _ r ((gs, k, n, t) :: Gl) h, den_sub, den_lastDT, den_sqNatT, den_depth2T, hN,
    den_msOfT _ _ _ _ r Gl hT, den_tlBT, den_mulT, den_mulT, den_powNT, den_depth2T, hN, den_fstHdB, den_mulT, den_powNT,
    den_aNT, den_depth2T, hN, den_sndHdB]
  show LibAccSymSeed.symL _ (Nat.sub (LibAccSymSeed.lastD (LibAccEvalI.sqNat (Nat.succ (den (G := G) (.fst (.snd (hdT dGL Glt))) r)) _) _) 1) = _
  rw [hk]
  rfl

end Found.Pnp3331

#print axioms Found.Pnp3331.den_symST
