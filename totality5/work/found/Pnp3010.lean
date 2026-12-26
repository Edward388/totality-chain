/-
  T330 piece 3010. found/Pnp3010 -- cell 3, step C3-7 (s3, TL6m): value bounds (VB) for the whole zeta pass zetaT.
  After j stages the blocks have entries at most dbl j M0, length at most dbl j 1, and there are at most |l| of them
  (acc_inv, by stage_out). If W covers the code bounds at the last stage Kn = den k r, every stage satisfies VB W by
  vb_stage and monotonicity, and so does zetaT k l (vb_zetaT).
    * dbl_le, hd_code, accZ, acc_inv, vb_zetaT.
  CIC dependence: none.
-/
import found.Pnp3009
namespace Found.Pnp3010
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2993 (stageT)
open Found.Pnp2994 (mapST zetaT)
open Found.Pnp2999 (nil_len)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3005 (allB cL)
open Found.Pnp3006 (cP cL_le)
open Found.Pnp3007 (allBB cLL)
open Found.Pnp3008 (cPP lLL lN vb_stage cLL_le)
open Found.Pnp3009 (dbl dbl_le_succ cL_mono cP_mono cLL_mono cPP_mono mapS_inv vb_mapS stage_out)

theorem dbl_le (m : Nat) {a b : Nat} (h : a <= b) : dbl a m <= dbl b m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (dbl_le_succ _ m)

theorem hd_code (M B W : Nat) (hW : cP M B <= W) : forall L : List (List Nat), allBB M B L ->
    (cV (vcL (vc .nat) (lcase [] (fun x _ => x) L))).length <= W
  | [], _ => lN M B W hW [] True.intro (Nat.zero_le _)
  | X :: _, h => lN M B W hW X h.1.1 h.1.2

/-- the blocks after j stages. -/
def accZ {G : List Ty} (l : Tm G (.list .nat)) (r : Env G) (j : Nat) : List (List Nat) :=
  nrec (den (mapST l) r) (fun i acc => den (G := Ty.list (Ty.list Ty.nat) :: Ty.nat :: G) (stageT (.var .z))
      (Env.cons (t := Ty.list (Ty.list Ty.nat)) acc (Env.cons (t := Ty.nat) i r))) j

theorem acc_inv {G : List Ty} (M0 : Nat) (l : Tm G (.list .nat)) (r : Env G) (hB : allB M0 (den l r)) : forall j : Nat,
    allBB (dbl j M0) (dbl j 1) (accZ l r j) /\
    (accZ l r j).length <= (den l r).length
  | 0 => mapS_inv M0 (den l r) hB
  | j + 1 => by
    have ih := acc_inv M0 l r hB j
    have hs := stage_out (dbl j M0) (dbl j 1) (.var .z) (Env.cons (t := Ty.list (Ty.list Ty.nat)) (accZ l r j) (Env.cons (t := Ty.nat) j r)) ih.1
    exact ⟨hs.1, Nat.le_trans hs.2 ih.2⟩

/-- **zetaT satisfies the value bound.** -/
theorem vb_zetaT {G : List Ty} (M0 Kb W Kn : Nat) (hK : 1 <= Kb) (k : Tm G .nat) (l : Tm G (.list .nat)) (r : Env G)
    (hk : den k r = Kn) (hkV : VB W k r) (hl : VB W l r) (hB : allB M0 (den l r)) (hn : (den l r).length <= Kb)
    (hW1 : cPP (dbl Kn M0) (dbl Kn 1) Kb <= W) (hW2 : cP (dbl Kn M0) (dbl Kn 1) <= W) (hW3 : 6 * dbl Kn M0 + 2 <= W) :
    VB W (zetaT k l) r := by
  have h2W : 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_trans (cLL_le _ _ _) hW1)
  have hnil : (cV .nil).length <= W := Nat.le_trans (Nat.le_of_eq nil_len) h2W
  have hlast := acc_inv M0 l r hB Kn
  have hKn : allBB (dbl Kn M0) (dbl Kn 1) (accZ l r (den k r)) /\
      (accZ l r (den k r)).length <= (den l r).length :=
    Eq.mpr (congrArg (fun z => allBB (dbl Kn M0) (dbl Kn 1) (accZ l r z) /\
      (accZ l r z).length <= (den l r).length) hk) hlast
  have h1 : 1 <= dbl Kn 1 := dbl_le 1 (Nat.zero_le Kn)
  have hM0 : M0 <= dbl Kn M0 := dbl_le M0 (Nat.zero_le Kn)
  have hres : (cV (vcL (vc (.list .nat)) (accZ l r (den k r)))).length <= W :=
    lLL _ _ Kb W hW1 _ hKn.1 (Nat.le_trans hKn.2 hn)
  refine ⟨hd_code _ _ W hW2 _ hKn.1, ⟨hres, hkV, ?_, fun j hj => ?_⟩, hnil, fun x tl hxt => ?_⟩
  · exact vb_mapS M0 Kb W (Nat.le_trans (cPP_mono M0 _ 1 _ Kb Kb hM0 h1 (Nat.le_refl _)) hW1)
      (Nat.le_trans (cP_mono M0 _ 1 _ hM0 h1) hW2) l r hl hB hn
  · have hjK : j + 1 <= Kn := Eq.mpr (congrArg (fun z => j + 1 <= z) hk.symm) hj
    have hM : dbl j M0 + dbl j M0 <= dbl Kn M0 := dbl_le M0 hjK
    have hBj : dbl j 1 + dbl j 1 <= dbl Kn 1 := dbl_le 1 hjK
    have hM' : dbl j M0 <= dbl Kn M0 := dbl_le M0 (Nat.le_trans (Nat.le_succ j) hjK)
    have hB' : dbl j 1 <= dbl Kn 1 := dbl_le 1 (Nat.le_trans (Nat.le_succ j) hjK)
    have ij := acc_inv M0 l r hB j
    exact vb_stage (dbl j M0) (dbl j 1) Kb W hK (Nat.le_trans (cPP_mono _ _ _ _ Kb Kb hM hBj (Nat.le_refl _)) hW1)
      (Nat.le_trans (cP_mono _ _ _ _ hM hBj) hW2) (Nat.le_trans (cP_mono _ _ _ _ hM hB') hW2)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hM) 2) hW3) (.var .z) _
      (lLL _ _ Kb W (Nat.le_trans (cPP_mono _ _ _ _ Kb Kb hM' hB' (Nat.le_refl _)) hW1) _ ij.1 (Nat.le_trans ij.2 hn))
      ij.1 (Nat.le_trans ij.2 hn)
  · have hc : allBB (dbl Kn M0) (dbl Kn 1) (x :: tl) := Eq.mpr (congrArg (allBB (dbl Kn M0) (dbl Kn 1)) hxt) hKn.1
    exact lN _ _ W hW2 x hc.1.1 hc.1.2

end Found.Pnp3010

#print axioms Found.Pnp3010.dbl_le
#print axioms Found.Pnp3010.hd_code
#print axioms Found.Pnp3010.acc_inv
#print axioms Found.Pnp3010.vb_zetaT
