/-
  T330 piece 3328. found/Pnp3328 -- chain 3, step C3-7 s4 (18t-11h-9): window 4's layer fold foldB2 as a TL term.
  foldB2 walks the list of layers (gs, k, s) with a bound list Bd and numbers D, N, and replaces the running polynomial
  r by the substitution of the amplified gate polynomials ampI (depth2 N) (gQ k gs s i) into it. The state of the TL
  loop is (layers left, Bd, D, N, r); stepF0 is one step (den_stepF), the loop takes as many steps as there are layers
  (iter_fold), and foldT reads back to the polynomial part of foldB2 (den_foldT).
    * layTy, encLay, fsTy, dLay, stepF0, den_stepF, stepFT, den_stepFT, iter_fold, foldT, den_foldT.
  CIC dependence: none.
-/
import found.Pnp3327
import found.Pnp3308
import lib.acc.AccFold2
namespace Found.Pnp3328
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 lift agree_lift nrec_congr)
open Found.Pnp2989 (hdT tlT lenT den_len)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3307 (powNT den_powNT)
open Found.Pnp3308 (sqNatT depth2T den_depth2T aNT den_aNT hdBT tlBT den_tlBT den_fstHdB den_sndHdB nrec_shift)
open Found.Pnp3304 (lgTy encLG)
open Found.Pnp3313 (pTy decP)
open Found.Pnp3319 (ampIT den_ampIT substIT den_substIT)
open Found.Pnp3327 (gQT den_gQT)
open LibAccLayerC (LG)
open LibAccDepthSeed (Lay gQ)
open LibAccFold2 (foldB2)

/-- the code of a layer (gates, k, wires below). -/
def layTy : Ty := .prod (.list lgTy) (.prod .nat (.list (.list .nat)))

def encLay (L : Lay) : Ty.D layTy := (L.1.map encLG, (L.2.1, L.2.2))

/-- the state: (layers left, bounds left, D, N, running polynomial). -/
def fsTy : Ty := .prod (.list layTy) (.prod (.list (.prod .nat .nat)) (.prod .nat (.prod .nat pTy)))

variable {G : List Ty}

def dLay : Tm G layTy := .pair .nil (.pair .zero .nil)

/-- one step of the fold, on the state in variable 0. -/
def stepF0 : Tm (fsTy :: G) fsTy :=
  .pair (tlT (.fst (.var .z)))
    (.pair (tlBT (.fst (.snd (.var .z))))
      (.pair (mulT (.fst (.snd (.snd (.var .z))))
          (mulT (powNT (numT 3) (depth2T (.fst (.snd (.snd (.snd (.var .z))))))) (.fst (hdBT (.fst (.snd (.var .z)))))))
        (.pair (mulT (.fst (.snd (.snd (.snd (.var .z)))))
            (powNT (aNT (depth2T (.fst (.snd (.snd (.snd (.var .z)))))) (.snd (hdBT (.fst (.snd (.var .z))))))
              (.fst (.snd (.snd (.var .z))))))
          (substIT
            (ampIT (depth2T (.fst (.snd (.snd (.snd (.var (.s .z)))))))
              (gQT (.fst (.snd (hdT dLay (.fst (.var (.s .z)))))) (.fst (hdT dLay (.fst (.var (.s .z)))))
                (.snd (.snd (hdT dLay (.fst (.var (.s .z)))))) (.var .z)))
            (.snd (.snd (.snd (.snd (.var .z)))))))))

theorem den_stepF (gs : List LG) (k : Nat) (s : List (List Nat)) (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat)
    (P : Ty.D pTy) (r : Env G) :
    (den (stepF0 (G := G)) (Env.cons (t := fsTy) (((gs, k, s) :: T).map encLay, (Bd, (D, (N, P)))) r)).1 = T.map encLay /\
    (den (stepF0 (G := G)) (Env.cons (t := fsTy) (((gs, k, s) :: T).map encLay, (Bd, (D, (N, P)))) r)).2.1 = LibAccDepthBd.tlB Bd /\
    (den (stepF0 (G := G)) (Env.cons (t := fsTy) (((gs, k, s) :: T).map encLay, (Bd, (D, (N, P)))) r)).2.2.1 =
      D * (3 ^ LibAccDepth2.depth2 N * (LibAccDepthBd.hdB Bd).1) /\
    (den (stepF0 (G := G)) (Env.cons (t := fsTy) (((gs, k, s) :: T).map encLay, (Bd, (D, (N, P)))) r)).2.2.2.1 =
      N * LibAccFoldI.aN (LibAccDepth2.depth2 N) (LibAccDepthBd.hdB Bd).2 ^ D /\
    decP (den (stepF0 (G := G)) (Env.cons (t := fsTy) (((gs, k, s) :: T).map encLay, (Bd, (D, (N, P)))) r)).2.2.2.2 =
      LibAccSubstI.substI (fun i => LibAccFoldI.ampI (LibAccDepth2.depth2 N) (gQ k gs s i)) (decP P) := by
  refine ⟨rfl, den_tlBT _ _, ?_, ?_, ?_⟩
  · show den (mulT (G := fsTy :: G) _ _) _ = _
    rw [den_mulT, den_mulT, den_powNT, den_numT, den_depth2T, den_fstHdB]
    rfl
  · show den (mulT (G := fsTy :: G) _ _) _ = _
    rw [den_mulT, den_powNT, den_aNT, den_depth2T, den_sndHdB]
    rfl
  · show decP (den (substIT (G := fsTy :: G) _ _) _) = _
    refine (den_substIT _ _ _).trans ?_
    refine Found.Pnp3326.substI_congr _ _ (fun i => ?_) _
    refine (den_ampIT _ _ _).trans ?_
    exact congr (congrArg LibAccFoldI.ampI (den_depth2T _ _)) (den_gQT _ _ _ _ _ gs rfl)

/-- the same step with the loop counter in variable 1, as natrec wants it. -/
def stepFT : Tm (fsTy :: .nat :: G) fsTy := ren stepF0 (lift fsTy (wk1 .nat))

theorem den_stepFT (x : Ty.D fsTy) (i : Nat) (r : Env G) :
    den (stepFT (G := G)) (Env.cons (t := fsTy) x (Env.cons (t := .nat) i r)) = den (stepF0 (G := G)) (Env.cons (t := fsTy) x r) :=
  den_ren stepF0 _ _ _ (agree_lift fsTy (wk1 .nat) r _ (agree_wk1 .nat r i) x)

theorem iter_fold (r : Env G) : forall (T : List Lay) (x : Ty.D fsTy) (Bd : List (Nat × Nat)) (D N : Nat),
    x.1 = T.map encLay -> x.2.1 = Bd -> x.2.2.1 = D -> x.2.2.2.1 = N ->
    decP (nrec x (fun _ y => den (stepF0 (G := G)) (Env.cons (t := fsTy) y r)) T.length).2.2.2.2 =
      (foldB2 T Bd D N (decP x.2.2.2.2)).1
  | [], x, _, _, _, _, _, _, _ => rfl
  | (gs, k, s) :: T, x, Bd, D, N, h1, h2, h3, h4 => by
    cases x with
    | mk a rest =>
      cases rest with
      | mk b rest =>
        cases rest with
        | mk c rest =>
          cases rest with
          | mk d p =>
            have e1 : a = ((gs, k, s) :: T).map encLay := h1
            have e2 : b = Bd := h2
            have e3 : c = D := h3
            have e4 : d = N := h4
            subst e1 e2 e3 e4
            refine (congrArg (fun y : Ty.D fsTy => decP y.2.2.2.2)
              (nrec_shift (fun y => den (stepF0 (G := G)) (Env.cons (t := fsTy) y r)) T.length _)).trans ?_
            obtain ⟨f1, f2, f3, f4, f5⟩ := den_stepF (G := G) gs k s T b c d p r
            refine (iter_fold r T _ _ _ _ f1 f2 f3 f4).trans ?_
            exact congrArg (fun q => (foldB2 T (LibAccDepthBd.tlB b) (Nat.mul c (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 d)) (LibAccDepthBd.hdB b).1))
              (Nat.mul d (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 d) (LibAccDepthBd.hdB b).2) c)) q).1) f5

/-- **the polynomial part of window 4's layer fold as a TL term.** -/
def foldT (Tt : Tm G (.list layTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (Pt : Tm G pTy) : Tm G pTy :=
  .snd (.snd (.snd (.snd (.natrec (lenT Tt) (.pair Tt (.pair Bt (.pair Dt (.pair Nt Pt)))) stepFT))))

theorem den_foldT (Tt : Tm G (.list layTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (Pt : Tm G pTy)
    (r : Env G) (T : List Lay) (hT : den Tt r = T.map encLay) :
    decP (den (foldT Tt Bt Dt Nt Pt) r) = (foldB2 T (den Bt r) (den Dt r) (den Nt r) (decP (den Pt r))).1 := by
  have e := nrec_congr (A := Ty.D fsTy) ((den Tt r, (den Bt r, (den Dt r, (den Nt r, den Pt r)))))
    (fun i x => den (stepFT (G := G)) (Env.cons (t := fsTy) x (Env.cons (t := .nat) i r)))
    (fun _ x => den (stepF0 (G := G)) (Env.cons (t := fsTy) x r)) (fun i x => den_stepFT x i r) (den (lenT Tt) r)
  refine (congrArg (fun x : Ty.D fsTy => decP x.2.2.2.2) e).trans ?_
  rw [den_len, hT, Found.Pnp3088.map_len encLay T]
  exact iter_fold r T _ (den Bt r) (den Dt r) (den Nt r) (hT ▸ rfl) rfl rfl rfl

end Found.Pnp3328

#print axioms Found.Pnp3328.den_stepF
#print axioms Found.Pnp3328.den_stepFT
#print axioms Found.Pnp3328.iter_fold
#print axioms Found.Pnp3328.den_foldT
