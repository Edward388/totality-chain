/-
  T330 piece 3008. found/Pnp3008 -- cell 3, step C3-7 (s3, TL6k): value bounds (VB) for one zeta stage stageT.
  If the blocks of L have entries at most M0 and length at most B0, there are at most K of them (1 <= K), and W covers
  the codes of pairs of block lists with bounds (2 M0, 2 B0, K), of number lists with bounds (2 M0, 2 B0) and of numbers
  at most 2 M0, then stageT L satisfies VB W (vb_stage). The fold states are bounded by sinv (Pnp3007), the merge
  X ++ zipS X P by vb_app and vb_zip.
    * TPP, stepS, stage_eq, cPP, cLL_le, allBB_mono, pairLL, lLL, lN, hsS, stepVBs, vb_stage.
  CIC dependence: none.
-/
import found.Pnp3007
namespace Found.Pnp3008
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2989 (appT den_app zipS)
open Found.Pnp2992 (zipT den_zip)
open Found.Pnp2993 (sstep stageT)
open Found.Pnp2999 (nil_len)
open Found.Owf140 (enc_len)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3003 (vb_app)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP cL_le vb_zip)
open Found.Pnp3007 (allBB cLL codeLL sinv len_app' zipS_len zipS_allB)

abbrev TPP : Ty := Ty.prod (Ty.list (Ty.list Ty.nat)) (Ty.list (Ty.list Ty.nat))

/-- the step of the stage fold. -/
def stepS {G : List Ty} : Tm (TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) TPP :=
  .listcase (.fst (.var .z)) (.pair (.cons (.var (.s .z)) .nil) (.snd (.var .z)))
    (.pair .nil (.cons (appT (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z))) (.snd (.var (.s (.s .z))))))

theorem stage_eq {G : List Ty} (L : Tm G (.list (.list .nat))) : stageT L = .snd (.listrec L (.pair .nil .nil) stepS) := rfl

/-- the code bound of a pair of block lists. -/
def cPP (M B K : Nat) : Nat := cLL M B K + cLL M B K + 2 + cLL M B K

theorem cLL_le (M B K : Nat) : cLL M B K <= cPP M B K := Nat.le_add_left _ _

theorem allBB_mono (M M' B B' : Nat) (hM : M <= M') (hB : B <= B') : forall L : List (List Nat), allBB M B L -> allBB M' B' L
  | [], _ => True.intro
  | X :: L, h => ⟨⟨allB_mono M M' hM X h.1.1, Nat.le_trans h.1.2 hB⟩, allBB_mono M M' B B' hM hB L h.2⟩

theorem pairLL (M B K W : Nat) (hW : cPP M B K <= W) (p : List (List Nat) × List (List Nat)) (hu : allBB M B p.1)
    (hun : p.1.length <= K) (hv : allBB M B p.2) (hvn : p.2.length <= K) : (cV (vc TPP p)).length <= W := by
  show (Found.Pnp4.enc (cV (vcL (vc (.list .nat)) p.1)) (cV (vcL (vc (.list .nat)) p.2))).length <= W
  rw [enc_len]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (codeLL M B K _ hu hun) (codeLL M B K _ hu hun)) 2)
    (codeLL M B K _ hv hvn)) hW

theorem lLL (M B K W : Nat) (hW : cPP M B K <= W) (L : List (List Nat)) (h : allBB M B L) (hn : L.length <= K) :
    (cV (vcL (vc (.list .nat)) L)).length <= W := Nat.le_trans (codeLL M B K L h hn) (Nat.le_trans (cLL_le M B K) hW)

theorem lN (M B W : Nat) (hW : cP M B <= W) (X : List Nat) (h : allB M X) (hn : X.length <= B) :
    (cV (vcL (vc .nat) X)).length <= W := Nat.le_trans (codeL M B X h hn) (Nat.le_trans (cL_le M B) hW)

theorem hsS {G : List Ty} (X : List Nat) (tl : List (List Nat)) (acc : List (List Nat) × List (List Nat)) (r : Env G) :
    den (G := TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) stepS (Env.cons acc (Env.cons X (Env.cons tl r))) = sstep X acc := by
  cases acc with
  | mk pd o =>
    cases pd with
    | nil => rfl
    | cons P ps =>
      show ([], den (appT (G := Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G)
          (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z))) _ :: o) = ([], (X ++ zipS X P) :: o)
      rw [den_app, den_zip]
      rfl

theorem stepVBs {G : List Ty} (M0 B0 K W : Nat) (hK : 1 <= K) (hW1 : cPP (M0 + M0) (B0 + B0) K <= W)
    (hW2 : cP (M0 + M0) (B0 + B0) <= W) (hWz : cP (M0 + M0) B0 <= W) (hW3 : 6 * (M0 + M0) + 2 <= W)
    (X : List Nat) (tl : List (List Nat)) (acc : List (List Nat) × List (List Nat)) (r : Env G)
    (hX : allB M0 X) (hXn : X.length <= B0) (h1 : allBB M0 B0 acc.1) (h1n : acc.1.length <= 1)
    (h2 : allBB (M0 + M0) (B0 + B0) acc.2) (h2n : acc.2.length + 1 <= K) :
    VB W (stepS (G := G)) (Env.cons (t := TPP) acc (Env.cons (t := Ty.list Ty.nat) X (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))) := by
  have hM : M0 <= M0 + M0 := Nat.le_add_right _ _
  have hB : B0 <= B0 + B0 := Nat.le_add_right _ _
  have hXM : allB (M0 + M0) X := allB_mono M0 (M0 + M0) hM X hX
  have hXW : (cV (vcL (vc .nat) X)).length <= W := lN (M0 + M0) (B0 + B0) W hW2 X hXM (Nat.le_trans hXn hB)
  have h2W : 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_trans (cLL_le _ _ _) hW1)
  have hnil : (cV .nil).length <= W := Nat.le_trans (Nat.le_of_eq nil_len) h2W
  cases acc with
  | mk pd o =>
    have hpd : allBB (M0 + M0) (B0 + B0) pd := allBB_mono M0 (M0 + M0) B0 (B0 + B0) hM hB pd h1
    have hpdn : pd.length <= K := Nat.le_trans h1n hK
    have hon : o.length <= K := Nat.le_trans (Nat.le_succ _) h2n
    have hacc : (cV (vc TPP (pd, o))).length <= W := pairLL _ _ K W hW1 (pd, o) hpd hpdn h2 hon
    have hoW : (cV (vcL (vc (.list .nat)) o)).length <= W := lLL _ _ K W hW1 o h2 hon
    have hXs : allBB (M0 + M0) (B0 + B0) [X] := ⟨⟨hXM, Nat.le_trans hXn hB⟩, True.intro⟩
    have hX1 : (cV (vcL (vc (.list .nat)) [X])).length <= W := lLL _ _ K W hW1 [X] hXs hK
    cases pd with
    | nil =>
      exact ⟨pairLL _ _ K W hW1 ([X], o) hXs hK h2 hon, ⟨lLL _ _ K W hW1 [] True.intro (Nat.zero_le _), hacc⟩,
        ⟨pairLL _ _ K W hW1 ([X], o) hXs hK h2 hon, ⟨hX1, hXW, hnil⟩, ⟨hoW, hacc⟩⟩, fun P ps hpp => by cases hpp⟩
    | cons P ps =>
      have hP : allB M0 P := h1.1.1
      have hPn : P.length <= B0 := h1.1.2
      have hY : allB (M0 + M0) (X ++ zipS X P) :=
        Found.Pnp3005.allB_app _ X _ hXM (zipS_allB M0 M0 X P hX hP)
      have hYn : (X ++ zipS X P).length <= B0 + B0 := by
        rw [len_app']; exact Nat.add_le_add hXn (Nat.le_trans (zipS_len X P) hXn)
      have hS : VB W (G := Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G)
          (.pair (.nil (t := Ty.list Ty.nat)) (.cons (appT (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z))) (.snd (.var (.s (.s .z))))))
          (Env.cons (t := Ty.list Ty.nat) P (Env.cons (t := Ty.list (Ty.list Ty.nat)) ps
            (Env.cons (t := TPP) (P :: ps, o) (Env.cons (t := Ty.list Ty.nat) X (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))))) := by
        have eY : den (appT (G := Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G)
            (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z)))
            (Env.cons (t := Ty.list Ty.nat) P (Env.cons (t := Ty.list (Ty.list Ty.nat)) ps
              (Env.cons (t := TPP) (P :: ps, o) (Env.cons (t := Ty.list Ty.nat) X (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r)))))
            = X ++ zipS X P := (den_app _ _ _).trans (congrArg (List.append X) (den_zip _ _ _))
        have hYo : allBB (M0 + M0) (B0 + B0) ((X ++ zipS X P) :: o) := ⟨⟨hY, hYn⟩, h2⟩
        have hYB : allBB (M0 + M0) (B0 + B0) (den (appT (G := Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G)
            (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z)))
            (Env.cons (t := Ty.list Ty.nat) P (Env.cons (t := Ty.list (Ty.list Ty.nat)) ps
              (Env.cons (t := TPP) (P :: ps, o) (Env.cons (t := Ty.list Ty.nat) X (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))))) :: o) :=
          Eq.mpr (congrArg (fun Y => allBB (M0 + M0) (B0 + B0) (Y :: o)) eY) hYo
        have hZ : VB W (zipT (G := Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G)
            (.var (.s (.s (.s .z)))) (.var .z))
            (Env.cons (t := Ty.list Ty.nat) P (Env.cons (t := Ty.list (Ty.list Ty.nat)) ps
              (Env.cons (t := TPP) (P :: ps, o) (Env.cons (t := Ty.list Ty.nat) X (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))))) :=
          vb_zip M0 M0 (M0 + M0) B0 W (Nat.le_refl _) hM hWz hW3 _ _ _ hXW
            (lN (M0 + M0) (B0 + B0) W hW2 P (allB_mono M0 (M0 + M0) hM P hP) (Nat.le_trans hPn hB)) hX hP hXn hPn
        have hs : (cV (vcL (vc .nat) (List.append X (den (zipT (G := Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: TPP :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G)
            (.var (.s (.s (.s .z)))) (.var .z))
            (Env.cons (t := Ty.list Ty.nat) P (Env.cons (t := Ty.list (Ty.list Ty.nat)) ps
              (Env.cons (t := TPP) (P :: ps, o) (Env.cons (t := Ty.list Ty.nat) X (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))))))))).length <= W :=
          Eq.mpr (congrArg (fun Z => (cV (vcL (vc .nat) (List.append X Z))).length <= W) (den_zip _ _ _))
            (lN (M0 + M0) (B0 + B0) W hW2 _ hY hYn)
        exact ⟨pairLL _ _ K W hW1 _ True.intro (Nat.zero_le _) hYB h2n, hnil,
          ⟨lLL _ _ K W hW1 _ hYB h2n, vb_app W _ _ _ hXW hZ hs, ⟨hoW, hacc⟩⟩⟩
      refine ⟨?_, ⟨lLL _ _ K W hW1 (P :: ps) hpd hpdn, hacc⟩,
        ⟨pairLL _ _ K W hW1 ([X], o) hXs hK h2 hon, ⟨hX1, hXW, hnil⟩, ⟨hoW, hacc⟩⟩, fun P' ps' hpp => ?_⟩
      · have hR := vb_res W _ _ hS
        exact hR
      · cases hpp
        exact hS

/-- **stageT satisfies the value bound.** -/
theorem vb_stage {G : List Ty} (M0 B0 K W : Nat) (hK : 1 <= K) (hW1 : cPP (M0 + M0) (B0 + B0) K <= W)
    (hW2 : cP (M0 + M0) (B0 + B0) <= W) (hWz : cP (M0 + M0) B0 <= W) (hW3 : 6 * (M0 + M0) + 2 <= W)
    (L : Tm G (.list (.list .nat))) (r : Env G) (hL : VB W L r) (hB : allBB M0 B0 (den L r)) (hn : (den L r).length <= K) :
    VB W (stageT L) r := by
  have e2 : den (G := G) (.listrec L (.pair .nil .nil) stepS) r
      = lrec (([] : List (List Nat)), ([] : List (List Nat))) (fun X _ acc => sstep X acc) (den L r) :=
    lrec_congr (([] : List (List Nat)), ([] : List (List Nat))) _ (fun X _ acc => sstep X acc) (fun X tl acc => hsS X tl acc r) (den L r)
  have hz := sinv M0 B0 (den L r) hB
  have hM : M0 <= M0 + M0 := Nat.le_add_right _ _
  have hBB : B0 <= B0 + B0 := Nat.le_add_right _ _
  have hF1 : allBB (M0 + M0) (B0 + B0) (Prod.fst (den (G := G) (.listrec L (.pair .nil .nil) stepS) r)) :=
    Eq.mpr (congrArg (fun p => allBB (M0 + M0) (B0 + B0) (Prod.fst p)) e2) (allBB_mono M0 (M0 + M0) B0 (B0 + B0) hM hBB _ hz.1)
  have hF1n : (Prod.fst (den (G := G) (.listrec L (.pair .nil .nil) stepS) r)).length <= K :=
    Eq.mpr (congrArg (fun p => (Prod.fst p).length <= K) e2) (Nat.le_trans hz.2.1 hK)
  have hF2 : allBB (M0 + M0) (B0 + B0) (Prod.snd (den (G := G) (.listrec L (.pair .nil .nil) stepS) r)) :=
    Eq.mpr (congrArg (fun p => allBB (M0 + M0) (B0 + B0) (Prod.snd p)) e2) hz.2.2.1
  have hF2n : (Prod.snd (den (G := G) (.listrec L (.pair .nil .nil) stepS) r)).length <= K :=
    Eq.mpr (congrArg (fun p => (Prod.snd p).length <= K) e2) (Nat.le_trans hz.2.2.2 hn)
  have h2W : 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_trans (cLL_le _ _ _) hW1)
  have hnil : (cV .nil).length <= W := Nat.le_trans (Nat.le_of_eq nil_len) h2W
  show VB W (.snd (.listrec L (.pair .nil .nil) stepS)) r
  refine ⟨lLL _ _ K W hW1 _ hF2 hF2n, pairLL _ _ K W hW1 _ hF1 hF1n hF2 hF2n, hL,
    ⟨pairLL _ _ K W hW1 ([], []) True.intro (Nat.zero_le _) True.intro (Nat.zero_le _), hnil, hnil⟩, ?_⟩
  refine rec_inv _ (fun u => allBB M0 B0 u /\ u.length <= K) (fun X tl hq => ?_)
    (fun X tl hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) _ ⟨hB, hn⟩
  have etl := lrec_congr (([] : List (List Nat)), ([] : List (List Nat))) _ (fun X _ acc => sstep X acc) (fun X tl acc => hsS X tl acc r) tl
  have zt := sinv M0 B0 tl hq.1.2
  exact stepVBs M0 B0 K W hK hW1 hW2 hWz hW3 X tl _ r hq.1.1.1 hq.1.1.2
    (Eq.mpr (congrArg (fun p => allBB M0 B0 (Prod.fst p)) etl) zt.1)
    (Eq.mpr (congrArg (fun p => (Prod.fst p).length <= 1) etl) zt.2.1)
    (Eq.mpr (congrArg (fun p => allBB (M0 + M0) (B0 + B0) (Prod.snd p)) etl) zt.2.2.1)
    (Eq.mpr (congrArg (fun p => (Prod.snd p).length + 1 <= K) etl) (Nat.le_trans (Nat.succ_le_succ zt.2.2.2) hq.2))

end Found.Pnp3008

#print axioms Found.Pnp3008.stage_eq
#print axioms Found.Pnp3008.cLL_le
#print axioms Found.Pnp3008.allBB_mono
#print axioms Found.Pnp3008.pairLL
#print axioms Found.Pnp3008.lLL
#print axioms Found.Pnp3008.lN
#print axioms Found.Pnp3008.hsS
#print axioms Found.Pnp3008.stepVBs
#print axioms Found.Pnp3008.vb_stage
