/-
  T330 piece 3009. found/Pnp3009 -- cell 3, step C3-7 (s3, TL6l): monotone code bounds, mapST, and the output of a stage.
  dbl j m doubles m j times. The code bounds cL, cP, cLL, cPP are monotone in every argument (cL_mono, cP_mono,
  cLL_mono, cPP_mono). mapST cuts a bounded number list into one-entry blocks and satisfies VB (vb_mapS). The output of
  stageT on blocks bounded by (M0, B0) is bounded by (2 M0, 2 B0) and has no more blocks than the input (stage_out).
    * dbl, dbl_le_succ, dbl_mono, cL_mono, cP_mono, cLL_mono, cPP_mono, mapS_inv, vb_mapS, stage_out.
  CIC dependence: none.
-/
import found.Pnp3008
import found.Pnp2994
namespace Found.Pnp3009
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2993 (sstep stageT)
open Found.Pnp2994 (mapST)
open Found.Pnp2999 (nil_len)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (allBB cLL sinv)
open Found.Pnp3008 (cPP stepS hsS lLL lN)

/-- m doubled j times. -/
def dbl : Nat -> Nat -> Nat
  | 0, m => m
  | j + 1, m => dbl j m + dbl j m

theorem dbl_le_succ (j m : Nat) : dbl j m <= dbl (j + 1) m := Nat.le_add_right _ _

theorem dbl_mono (m j : Nat) : forall d : Nat, dbl j m <= dbl (j + d) m
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (dbl_mono m j d) (dbl_le_succ (j + d) m)

theorem cL_mono (M M' N N' : Nat) (hM : M <= M') (hN : N <= N') : cL M N <= cL M' N' := by
  have h6 : 6 * M + 2 <= 6 * M' + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hM) 2
  exact Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right (Nat.add_le_add h6 h6) 2)) 2

theorem cP_mono (M M' N N' : Nat) (hM : M <= M') (hN : N <= N') : cP M N <= cP M' N' := by
  have h := cL_mono M M' N N' hM hN
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h h) 2) h

theorem cLL_mono (M M' B B' K K' : Nat) (hM : M <= M') (hB : B <= B') (hK : K <= K') : cLL M B K <= cLL M' B' K' := by
  have h := cL_mono M M' B B' hM hB
  exact Nat.add_le_add_right (Nat.mul_le_mul hK (Nat.add_le_add_right (Nat.add_le_add h h) 2)) 2

theorem cPP_mono (M M' B B' K K' : Nat) (hM : M <= M') (hB : B <= B') (hK : K <= K') : cPP M B K <= cPP M' B' K' := by
  have h := cLL_mono M M' B B' K K' hM hB hK
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h h) 2) h

theorem mapS_inv (M0 : Nat) : forall u : List Nat, allB M0 u ->
    allBB M0 1 (lrec [] (fun x _ acc => [x] :: acc) u) /\ (lrec [] (fun x _ acc => [x] :: acc) u).length <= u.length
  | [], _ => ⟨True.intro, Nat.le_refl _⟩
  | _ :: u, h =>
    have ih := mapS_inv M0 u h.2
    ⟨⟨⟨⟨h.1, True.intro⟩, Nat.le_refl _⟩, ih.1⟩, Nat.succ_le_succ ih.2⟩

theorem vb_mapS {G : List Ty} (M0 Kb W : Nat) (hW1 : cPP M0 1 Kb <= W) (hW2 : cP M0 1 <= W)
    (l : Tm G (.list .nat)) (r : Env G) (hl : VB W l r) (hB : allB M0 (den l r)) (hn : (den l r).length <= Kb) :
    VB W (mapST l) r := by
  have h2W : 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_trans (Found.Pnp3008.cLL_le _ _ _) hW1)
  have hnil : (cV .nil).length <= W := Nat.le_trans (Nat.le_of_eq nil_len) h2W
  have hz := mapS_inv M0 (den l r) hB
  refine ⟨lLL M0 1 Kb W hW1 _ hz.1 (Nat.le_trans hz.2 hn), hl, hnil, ?_⟩
  refine rec_inv _ (fun u => allB M0 u /\ u.length <= Kb) (fun x tl hq => ?_)
    (fun x tl hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) _ ⟨hB, hn⟩
  have zt := mapS_inv M0 tl hq.1.2
  have hx1 : allBB M0 1 [[x]] := ⟨⟨⟨hq.1.1, True.intro⟩, Nat.le_refl _⟩, True.intro⟩
  have hacc : (cV (vcL (vc (.list .nat)) (lrec [] (fun x _ acc => [x] :: acc) tl))).length <= W :=
    lLL M0 1 Kb W hW1 _ zt.1 (Nat.le_trans zt.2 (Nat.le_trans (Nat.le_succ _) hq.2))
  have hall : allBB M0 1 ([x] :: lrec [] (fun x _ acc => [x] :: acc) tl) := ⟨⟨⟨hq.1.1, True.intro⟩, Nat.le_refl _⟩, zt.1⟩
  exact ⟨lLL M0 1 Kb W hW1 _ hall (Nat.le_trans (Nat.succ_le_succ zt.2) hq.2),
    ⟨lN M0 1 W hW2 [x] ⟨hq.1.1, True.intro⟩ (Nat.le_refl _),
      Nat.le_trans (Found.Pnp3001.enc_l' _ _) (lN M0 1 W hW2 [x] ⟨hq.1.1, True.intro⟩ (Nat.le_refl _)), hnil⟩, hacc⟩

/-- **the output of a stage.** -/
theorem stage_out {G : List Ty} (M0 B0 : Nat) (L : Tm G (.list (.list .nat))) (r : Env G) (hB : allBB M0 B0 (den L r)) :
    allBB (M0 + M0) (B0 + B0) (den (stageT L) r) /\ (den (stageT L) r).length <= (den L r).length := by
  have e2 : den (G := G) (.listrec L (.pair .nil .nil) stepS) r
      = lrec (([] : List (List Nat)), ([] : List (List Nat))) (fun X _ acc => sstep X acc) (den L r) :=
    lrec_congr (([] : List (List Nat)), ([] : List (List Nat))) _ (fun X _ acc => sstep X acc) (fun X tl acc => hsS X tl acc r) (den L r)
  have hz := sinv M0 B0 (den L r) hB
  exact ⟨Eq.mpr (congrArg (fun p => allBB (M0 + M0) (B0 + B0) (Prod.snd p)) e2) hz.2.2.1,
    Eq.mpr (congrArg (fun p => (Prod.snd p).length <= (den L r).length) e2) hz.2.2.2⟩

end Found.Pnp3009

#print axioms Found.Pnp3009.dbl_le_succ
#print axioms Found.Pnp3009.dbl_mono
#print axioms Found.Pnp3009.cL_mono
#print axioms Found.Pnp3009.cP_mono
#print axioms Found.Pnp3009.cLL_mono
#print axioms Found.Pnp3009.cPP_mono
#print axioms Found.Pnp3009.mapS_inv
#print axioms Found.Pnp3009.vb_mapS
#print axioms Found.Pnp3009.stage_out
