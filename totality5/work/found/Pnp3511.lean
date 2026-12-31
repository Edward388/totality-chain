/-
  T330 piece 3511. found/Pnp3511 -- chain 3, step c5d-13g: value bound for one step stepMT of the msOf loop.
  The state is (layers, bounds, D, N, moduli). stepMT drops the head layer and the head bound, multiplies D by
  3^(depth2 N) h and N by (aN (depth2 N) h')^D (vb_c3, vb_c4, Pnp3510), and appends sqNat (n+1) (depth2 N) for the
  head layer's n (the default layer when the list is empty). Every field of the state codes no longer than the state,
  so the step stays below W when the state does, its result codes at most W, and the numbers met are at most M
  (vb_stepMT).
    * vb_dGL, vb_stepMT.
  CIC dependence: none.
-/
import found.Pnp3510
import found.Pnp3404
namespace Found.Pnp3511
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (appT hdT tlT)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy stepMT dGL sqNatT depth2T tlBT hdBT)
open Found.Pnp3404 (cl cr)

variable {G : List Ty}

/-- the default layer. -/
theorem vb_dGL (M V : Nat) (hM : 6 * M + 2 <= V) (e : Env G)
    (hd : (cV (vc glTy (den (dGL (G := G)) e))).length <= V) : VB V (dGL (G := G)) e := by
  have c2 := Nat.le_trans (cr (den (dGL (G := G)) e)) hd
  have c22 := Nat.le_trans (cr (den (dGL (G := G)) e).2) c2
  exact ⟨hd, Nat.le_trans (cl (den (dGL (G := G)) e)) hd,
    ⟨c2, Found.Pnp3002.nb M V hM 0 (Nat.zero_le M), ⟨c22, Found.Pnp3002.nb M V hM 0 (Nat.zero_le M),
      Found.Pnp3002.nb M V hM 0 (Nat.zero_le M)⟩⟩⟩

/-- **one step of the msOf loop.** -/
theorem vb_stepMT (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (hS : Found.Pnp3486.stc M <= V)
    (h3M : 3 <= M) (s : Ty.D msTy) (i : Nat) (r : Env G)
    (hs : (cV (vc msTy s)).length <= V)
    (hres : (cV (vc msTy (den (stepMT (G := G)) (Env.cons (t := msTy) s (Env.cons (t := .nat) i r))))).length <= V)
    (hdg : (cV (vc glTy (den (dGL (G := msTy :: .nat :: G)) (Env.cons (t := msTy) s (Env.cons (t := .nat) i r))))).length <= V)
    (h2N : Nat.le (Nat.mul 2 s.2.2.2.1) M)
    (hB1 : (Nat.mul 2 s.2.2.2.1 + Nat.mul 2 s.2.2.2.1 + 2) + (Nat.mul 2 s.2.2.2.1 + Nat.mul 2 s.2.2.2.1 + 2) <= M)
    (hB2 : (LibAccAmpDepth.depth (Nat.mul 2 s.2.2.2.1) + LibAccAmpDepth.depth (Nat.mul 2 s.2.2.2.1) + 2) +
      (LibAccAmpDepth.depth (Nat.mul 2 s.2.2.2.1) + LibAccAmpDepth.depth (Nat.mul 2 s.2.2.2.1) + 2) <= M)
    (hp3 : forall j, Nat.le j (LibAccDepth2.depth2 s.2.2.2.1) -> Nat.le (Nat.pow 3 j) M)
    (hh1 : Nat.le (LibAccDepthBd.hdB s.2.1).1 M)
    (hph : Nat.le (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 s.2.2.2.1)) (LibAccDepthBd.hdB s.2.1).1) M)
    (hDM : Nat.le s.2.2.1 M)
    (hv3 : Nat.le (Nat.mul s.2.2.1 (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 s.2.2.2.1)) (LibAccDepthBd.hdB s.2.1).1)) M)
    (hh2 : Nat.le (LibAccDepthBd.hdB s.2.1).2 M)
    (ha : forall i, Nat.le i (LibAccDepth2.depth2 s.2.2.2.1) -> Nat.le (LibAccFoldI.aN i (LibAccDepthBd.hdB s.2.1).2) M)
    (hpa : forall j, Nat.le j s.2.2.1 ->
      Nat.le (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 s.2.2.2.1) (LibAccDepthBd.hdB s.2.1).2) j) M)
    (hNM : Nat.le s.2.2.2.1 M)
    (hv4 : Nat.le (Nat.mul s.2.2.2.1 (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 s.2.2.2.1) (LibAccDepthBd.hdB s.2.1).2)
      s.2.2.1)) M)
    (hg : Nat.le (den (Tm.succ (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))))
      (Env.cons (t := msTy) s (Env.cons (t := .nat) i r))) M)
    (hsq : forall j, Nat.le j (LibAccDepth2.depth2 s.2.2.2.1) ->
      Nat.le (LibAccEvalI.sqNat (den (Tm.succ (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))))
        (Env.cons (t := msTy) s (Env.cons (t := .nat) i r))) j) M) :
    VB V (stepMT (G := G)) (Env.cons (t := msTy) s (Env.cons (t := .nat) i r)) := by
  have hM : 6 * M + 2 <= V := Found.Pnp3159.le3 (6 * M + 2) V h3
  have h2M : 2 <= M := Nat.le_trans (Nat.le_succ 2) h3M
  let e : Env (msTy :: .nat :: G) := Env.cons (t := msTy) s (Env.cons (t := .nat) i r)
  have vz : VB V (Tm.var (G := msTy :: .nat :: G) .z) e := hs
  have c1 := Nat.le_trans (cl s) hs
  have c2 := Nat.le_trans (cr s) hs
  have c21 := Nat.le_trans (cl s.2) c2
  have c22 := Nat.le_trans (cr s.2) c2
  have c221 := Nat.le_trans (cl s.2.2) c22
  have c222 := Nat.le_trans (cr s.2.2) c22
  have c2221 := Nat.le_trans (cl s.2.2.2) c222
  have c2222 := Nat.le_trans (cr s.2.2.2) c222
  have vF : VB V (Tm.fst (Tm.var (G := msTy :: .nat :: G) .z)) e := ⟨c1, vz⟩
  have vS : VB V (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z)) e := ⟨c2, vz⟩
  have vB : VB V (Tm.fst (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z))) e := ⟨c21, vS⟩
  have vS2 : VB V (Tm.snd (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z))) e := ⟨c22, vS⟩
  have vD : VB V (Tm.fst (Tm.snd (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z)))) e := ⟨c221, vS2⟩
  have vS3 : VB V (Tm.snd (Tm.snd (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z)))) e := ⟨c222, vS2⟩
  have vN : VB V (Tm.fst (Tm.snd (Tm.snd (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z))))) e := ⟨c2221, vS3⟩
  have vL : VB V (Tm.snd (Tm.snd (Tm.snd (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z))))) e := ⟨c2222, vS3⟩
  have v3 := Found.Pnp3510.vb_c3 M V h3 h8 hS h3M _ _ _ e vD vN vB h2N hB1 hB2 hp3 hh1 hph hDM hv3
  have v4 := Found.Pnp3510.vb_c4 M V h3 h8 hS h3M _ _ _ e vD vN vB h2N hB1 hB2 hh2 ha hpa hNM hv4
  have vd2 : VB V (depth2T (Tm.fst (Tm.snd (Tm.snd (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z)))))) e :=
    Found.Pnp3508.vb_depth2T M V h3 h8 hS h2M _ e vN h2N hB1 hB2
  have vHd : VB V (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))) e := Found.Pnp3165.vb_hd V _ _ e (vb_dGL M V hM e hdg) vF
  have cHd := vb_res V _ e vHd
  have vHs : VB V (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z)))) e := ⟨Nat.le_trans (cr _) cHd, vHd⟩
  have hgM : Nat.le (den (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))) e) M := Nat.le_trans (Nat.le_succ _) hg
  have vHf : VB V (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))) e := ⟨Found.Pnp3002.nb M V hM _ hgM, vHs⟩
  have vSc : VB V (Tm.succ (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z)))))) e := ⟨Found.Pnp3002.nb M V hM _ hg, vHf⟩
  have vSq : VB V (sqNatT (Tm.succ (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))))
      (depth2T (Tm.fst (Tm.snd (Tm.snd (Tm.snd (Tm.var .z))))))) e :=
    Found.Pnp3508.vb_sqNatT M V h3 _ _ e vSc vd2
      (fun j hj => hsq j (Eq.mp (congrArg (fun y : Nat => Nat.le j y) (Found.Pnp3308.den_depth2T _ e)) hj))
  have hr5 : (cV (vc (.list .nat) (den (appT (Tm.snd (Tm.snd (Tm.snd (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z)))))
      (Tm.cons (sqNatT (Tm.succ (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))))
        (depth2T (Tm.fst (Tm.snd (Tm.snd (Tm.snd (Tm.var .z))))))) Tm.nil)) e))).length <= V :=
    Nat.le_trans (cr (den (stepMT (G := G)) e).2.2.2) (Nat.le_trans (cr (den (stepMT (G := G)) e).2.2)
      (Nat.le_trans (cr (den (stepMT (G := G)) e).2) (Nat.le_trans (cr (den (stepMT (G := G)) e)) hres)))
  have hr5' : (cV (vc (.list .nat) (List.append s.2.2.2.2 [den (sqNatT (Tm.succ (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))))
        (depth2T (Tm.fst (Tm.snd (Tm.snd (Tm.snd (Tm.var .z))))))) e]))).length <= V := by
    exact Eq.mp (congrArg (fun l => (cV (vc (.list .nat) l)).length <= V) (Found.Pnp2989.den_app _ _ e)) hr5
  have cOne := Nat.le_trans (Found.Pnp3154.code_app_r .nat _ s.2.2.2.2) hr5'
  have vOne : VB V (Tm.cons (sqNatT (Tm.succ (Tm.fst (Tm.snd (hdT (dGL (G := msTy :: .nat :: G)) (Tm.fst (Tm.var .z))))))
      (depth2T (Tm.fst (Tm.snd (Tm.snd (Tm.snd (Tm.var .z))))))) Tm.nil) e :=
    ⟨cOne, vSq, Nat.le_trans (Found.Pnp3155.code_nil_le .nat _) cOne⟩
  have v5 := Found.Pnp3003.vb_app V _ _ e vL vOne hr5'
  have v2 : VB V (tlBT (Tm.fst (Tm.snd (Tm.var (G := msTy :: .nat :: G) .z)))) e := Found.Pnp3165.vb_tl V _ e vB
  have v1 : VB V (tlT (Tm.fst (Tm.var (G := msTy :: .nat :: G) .z))) e := Found.Pnp3165.vb_tl V _ e vF
  have r1 := Nat.le_trans (cr _) hres
  have r2 := Nat.le_trans (cr _) r1
  have r3 := Nat.le_trans (cr _) r2
  exact ⟨hres, v1, ⟨r1, v2, ⟨r2, v3, ⟨r3, v4, v5⟩⟩⟩⟩

end Found.Pnp3511

#print axioms Found.Pnp3511.vb_dGL
#print axioms Found.Pnp3511.vb_stepMT
