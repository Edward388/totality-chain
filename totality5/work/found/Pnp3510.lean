/-
  T330 piece 3510. found/Pnp3510 -- chain 3, step c5d-13f: value bounds for the number parts of one msOf step.
  hdBT b is the head of b with default (0, 1) (vb_hdBT, its two fields vb_fstHd, vb_sndHd). The third part of stepMT is
  D (3^(depth2 N) h) with h the first field of the head bound (vb_c3), the fourth is N (aN (depth2 N) h')^D with h' the
  second field (vb_c4). Each stays below W when its inputs do and every number met is at most M.
    * vb_hdBT, vb_fstHd, vb_sndHd, vb_c3, vb_c4.
  CIC dependence: none.
-/
import found.Pnp3508
namespace Found.Pnp3510
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3307 (powNT den_powNT)
open Found.Pnp3308 (hdBT den_hdBT depth2T den_depth2T aNT den_aNT)

variable {G : List Ty}

theorem vb_hdBT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h1M : 1 <= M) (b : Tm G (.list (.prod .nat .nat)))
    (e : Env G) (hb : VB V b e) : VB V (hdBT b) e := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  show VB V (Found.Pnp2989.hdT (.pair .zero (.succ .zero)) b) e
  exact Found.Pnp3165.vb_hd V _ b e
    ⟨Found.Pnp3159.pairN M V h3 0 1 (Nat.zero_le M) h1M, Found.Pnp3002.nb M V hM 0 (Nat.zero_le M),
      ⟨Found.Pnp3002.nb M V hM 1 h1M, Found.Pnp3002.nb M V hM 0 (Nat.zero_le M)⟩⟩ hb

theorem vb_fstHd (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h1M : 1 <= M) (b : Tm G (.list (.prod .nat .nat)))
    (e : Env G) (hb : VB V b e) (h : Nat.le (LibAccDepthBd.hdB (den b e)).1 M) : VB V (Tm.fst (hdBT b)) e :=
  ⟨Eq.mpr (congrArg (fun p : Nat × Nat => (cV (vcN p.1)).length <= V) (den_hdBT b e))
      (Found.Pnp3002.nb M V (Found.Pnp3159.le3 (6 * M + 2) V h3) _ h), vb_hdBT M V h3 h1M b e hb⟩

theorem vb_sndHd (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h1M : 1 <= M) (b : Tm G (.list (.prod .nat .nat)))
    (e : Env G) (hb : VB V b e) (h : Nat.le (LibAccDepthBd.hdB (den b e)).2 M) : VB V (Tm.snd (hdBT b)) e :=
  ⟨Eq.mpr (congrArg (fun p : Nat × Nat => (cV (vcN p.2)).length <= V) (den_hdBT b e))
      (Found.Pnp3002.nb M V (Found.Pnp3159.le3 (6 * M + 2) V h3) _ h), vb_hdBT M V h3 h1M b e hb⟩

/-- **the third part of a step: D (3^(depth2 N) h).** -/
theorem vb_c3 (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (hS : Found.Pnp3486.stc M <= V) (h3M : 3 <= M)
    (Dt Nt : Tm G .nat) (Bt : Tm G (.list (.prod .nat .nat))) (e : Env G) (hD : VB V Dt e) (hN : VB V Nt e)
    (hB : VB V Bt e) (h2N : Nat.le (Nat.mul 2 (den Nt e)) M)
    (hB1 : (Nat.mul 2 (den Nt e) + Nat.mul 2 (den Nt e) + 2) + (Nat.mul 2 (den Nt e) + Nat.mul 2 (den Nt e) + 2) <= M)
    (hB2 : (LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + 2) +
      (LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + 2) <= M)
    (hp3 : forall j, Nat.le j (LibAccDepth2.depth2 (den Nt e)) -> Nat.le (Nat.pow 3 j) M)
    (hh : Nat.le (LibAccDepthBd.hdB (den Bt e)).1 M)
    (hph : Nat.le (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 (den Nt e))) (LibAccDepthBd.hdB (den Bt e)).1) M)
    (hDM : Nat.le (den Dt e) M)
    (hv : Nat.le (Nat.mul (den Dt e) (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 (den Nt e))) (LibAccDepthBd.hdB (den Bt e)).1)) M) :
    VB V (mulT Dt (mulT (powNT (numT 3) (depth2T Nt)) (Tm.fst (hdBT Bt)))) e := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have h1M : 1 <= M := Nat.le_trans (Nat.le_add_left 1 2) h3M
  have h2M : 2 <= M := Nat.le_trans (Nat.le_succ 2) h3M
  have h3V : 6 * 3 + 2 <= V := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h3M) 2) hM
  have vd2 : VB V (depth2T Nt) e := Found.Pnp3508.vb_depth2T M V h3 h8 hS h2M Nt e hN h2N hB1 hB2
  have dP : den (powNT (numT 3) (depth2T Nt)) e = Nat.pow 3 (LibAccDepth2.depth2 (den Nt e)) :=
    (den_powNT _ _ e).trans (congr (congrArg Nat.pow (den_numT e 3)) (den_depth2T Nt e))
  have vP : VB V (powNT (numT 3) (depth2T Nt)) e :=
    Found.Pnp3504.vb_powNT M V h3 _ _ e (Found.Pnp3405.vb_numT V e 3 h3V) vd2
      (fun j hj => Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.pow x j) M) (den_numT e 3))
        (hp3 j (Eq.mp (congrArg (fun y : Nat => Nat.le j y) (den_depth2T Nt e)) hj)))
  have dH : den (Tm.fst (hdBT Bt)) e = (LibAccDepthBd.hdB (den Bt e)).1 := congrArg Prod.fst (den_hdBT Bt e)
  have vI : VB V (mulT (powNT (numT 3) (depth2T Nt)) (Tm.fst (hdBT Bt))) e :=
    Found.Pnp3163.vb_mulT M V h3 _ _ e vP (vb_fstHd M V h3 h1M Bt e hB hh)
      (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) dP) (hp3 _ (Nat.le_refl _)))
      (Eq.mpr (congrArg (fun x : Nat => Nat.le x M) (congr (congrArg Nat.mul dP) dH)) hph)
  have dI : den (mulT (powNT (numT 3) (depth2T Nt)) (Tm.fst (hdBT Bt))) e =
      Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 (den Nt e))) (LibAccDepthBd.hdB (den Bt e)).1 :=
    (den_mulT _ _ e).trans (congr (congrArg Nat.mul dP) dH)
  exact Found.Pnp3163.vb_mulT M V h3 Dt _ e hD vI hDM
    (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.mul (den Dt e) x) M) dI) hv)

/-- **the fourth part of a step: N (aN (depth2 N) h')^D.** -/
theorem vb_c4 (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (hS : Found.Pnp3486.stc M <= V) (h3M : 3 <= M)
    (Dt Nt : Tm G .nat) (Bt : Tm G (.list (.prod .nat .nat))) (e : Env G) (hD : VB V Dt e) (hN : VB V Nt e)
    (hB : VB V Bt e) (h2N : Nat.le (Nat.mul 2 (den Nt e)) M)
    (hB1 : (Nat.mul 2 (den Nt e) + Nat.mul 2 (den Nt e) + 2) + (Nat.mul 2 (den Nt e) + Nat.mul 2 (den Nt e) + 2) <= M)
    (hB2 : (LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + 2) +
      (LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + LibAccAmpDepth.depth (Nat.mul 2 (den Nt e)) + 2) <= M)
    (hh : Nat.le (LibAccDepthBd.hdB (den Bt e)).2 M)
    (ha : forall i, Nat.le i (LibAccDepth2.depth2 (den Nt e)) ->
      Nat.le (LibAccFoldI.aN i (LibAccDepthBd.hdB (den Bt e)).2) M)
    (hpa : forall j, Nat.le j (den Dt e) ->
      Nat.le (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (den Nt e)) (LibAccDepthBd.hdB (den Bt e)).2) j) M)
    (hNM : Nat.le (den Nt e) M)
    (hv : Nat.le (Nat.mul (den Nt e) (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (den Nt e)) (LibAccDepthBd.hdB (den Bt e)).2)
      (den Dt e))) M) :
    VB V (mulT Nt (powNT (aNT (depth2T Nt) (Tm.snd (hdBT Bt))) Dt)) e := by
  have h1M : 1 <= M := Nat.le_trans (Nat.le_add_left 1 2) h3M
  have h2M : 2 <= M := Nat.le_trans (Nat.le_succ 2) h3M
  have vd2 : VB V (depth2T Nt) e := Found.Pnp3508.vb_depth2T M V h3 h8 hS h2M Nt e hN h2N hB1 hB2
  have dS : den (Tm.snd (hdBT Bt)) e = (LibAccDepthBd.hdB (den Bt e)).2 := congrArg Prod.snd (den_hdBT Bt e)
  have dA : den (aNT (depth2T Nt) (Tm.snd (hdBT Bt))) e =
      LibAccFoldI.aN (LibAccDepth2.depth2 (den Nt e)) (LibAccDepthBd.hdB (den Bt e)).2 :=
    (den_aNT _ _ e).trans (congr (congrArg LibAccFoldI.aN (den_depth2T Nt e)) dS)
  have vA : VB V (aNT (depth2T Nt) (Tm.snd (hdBT Bt))) e :=
    Found.Pnp3508.vb_aNT M V h3 h3M _ _ e vd2 (vb_sndHd M V h3 h1M Bt e hB hh)
      (fun i hi => Eq.mpr (congrArg (fun x : Nat => Nat.le (LibAccFoldI.aN i x) M) dS)
        (ha i (Eq.mp (congrArg (fun y : Nat => Nat.le i y) (den_depth2T Nt e)) hi)))
  have vP : VB V (powNT (aNT (depth2T Nt) (Tm.snd (hdBT Bt))) Dt) e :=
    Found.Pnp3504.vb_powNT M V h3 _ _ e vA hD
      (fun j hj => Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.pow x j) M) dA) (hpa j hj))
  have dP : den (powNT (aNT (depth2T Nt) (Tm.snd (hdBT Bt))) Dt) e =
      Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (den Nt e)) (LibAccDepthBd.hdB (den Bt e)).2) (den Dt e) :=
    (den_powNT _ _ e).trans (congrArg (fun x => Nat.pow x (den Dt e)) dA)
  exact Found.Pnp3163.vb_mulT M V h3 Nt _ e hN vP hNM
    (Eq.mpr (congrArg (fun x : Nat => Nat.le (Nat.mul (den Nt e) x) M) dP) hv)

end Found.Pnp3510

#print axioms Found.Pnp3510.vb_hdBT
#print axioms Found.Pnp3510.vb_fstHd
#print axioms Found.Pnp3510.vb_sndHd
#print axioms Found.Pnp3510.vb_c3
#print axioms Found.Pnp3510.vb_c4
