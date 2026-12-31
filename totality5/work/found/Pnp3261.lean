/-
  T330 piece 3261. found/Pnp3261 -- H67 route (i), step MU3c UniGood U3b-2: the pairwise seed test as a two-block
  verifier. An input x = enc 1^(n+1) (enc 1^L (enc 1^|P| (pchain P))) carries the points (P = pairsOf f ps) as in
  the block test pB of Pnp2673. The verifier gV reads a witness W, splits it at L into w1 and w2, and accepts unless
  both blocks pass the block test while w1 /= w2. gV is a Boolean function computed by a register program (bf_gV).
  On honest inputs gV accepts every witness when Ec f (RW n L L) ps <= 1 (gV_of_ec), and if it accepts every
  witness of length L + L then Ec f (RW n L L) ps <= 1 (ec_of_gV).
    * pbx, kx, gV, bf_gV, gIn, gV_enc, pbx_gIn, kx_gIn, cd_cond, cond_cd, gV_of_ec, ec_of_gV.
  CIC dependence: none.
-/
import found.Pnp3258
import found.Pnp2676
import found.Owf275
import found.Owf331
namespace Found.Pnp3261
set_option autoImplicit false
open Found.Pnp8 (InL allBits allBits_len)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (rdW)
open Found.Pnp17 (eqL)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_ext)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1049 (T)
open Found.Pnp1010 (BF bf_and bf_or bf_not bf_eqL)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec)
open Found.Pnp2665 (RW toV goodB CdW)
open Found.Pnp2629 (pchain)
open Found.Pnp2673 (pB pairsOf pB_iff)

/-- the block test bit on the context x. -/
def pbx (x w : List Bool) : Bool := rdW (pB (fET x) (fET (sET x)) (sET (sET x)) w) 0

/-- the block length read from the context. -/
def kx (x : List Bool) : Nat := (fET (sET x)).length

/-- the pairwise verifier. -/
def gV (z : List Bool) : Bool :=
  !(pbx (fET z) (tk (kx (fET z)) (sET z)) && pbx (fET z) (dp (kx (fET z)) (sET z)))
    || eqL (tk (kx (fET z)) (sET z)) (dp (kx (fET z)) (sET z))

theorem bf_gV : BF T gV := by
  have cSx : CompF T (fun z => sET (fET z)) := Found.Pnp1013.cf_fs fET sET cf_fET cf_sET
  have cN : CompF T (fun z => fET (fET z)) := Found.Pnp1013.cf_fs fET fET cf_fET cf_fET
  have cLt : CompF T (fun z => fET (sET (fET z))) := Found.Pnp1013.cf_fs _ fET cSx cf_fET
  have cQ : CompF T (fun z => sET (sET (fET z))) := Found.Pnp1013.cf_fs _ sET cSx cf_sET
  have cK : CompF T (fun z => tr (fET (sET (fET z))).length) := Found.Pnp267.cf_len' _ cLt
  have c1 : CompF T (fun z => tk (kx (fET z)) (sET z)) :=
    Found.Owf275.cf_tk2 T _ sET cK cf_sET (fun z => kx (fET z)) (fun _ _ => rfl)
  have c2 : CompF T (fun z => dp (kx (fET z)) (sET z)) :=
    Found.Owf275.cf_dp2 T _ sET cK cf_sET (fun z => kx (fET z)) (fun _ _ => rfl)
  have cp1 : BF T (fun z => pbx (fET z) (tk (kx (fET z)) (sET z))) := by
    refine cf_ext T _ _ (Found.Pnp2673.cf_pB _ _ _ _ cN cLt cQ c1) (fun z _ => ?_)
    show [rdW (pB _ _ _ _) 0] = pB _ _ _ _
    unfold pB
    rw [Found.Pnp2673.andL_gen]
    rfl
  have cp2 : BF T (fun z => pbx (fET z) (dp (kx (fET z)) (sET z))) := by
    refine cf_ext T _ _ (Found.Pnp2673.cf_pB _ _ _ _ cN cLt cQ c2) (fun z _ => ?_)
    show [rdW (pB _ _ _ _) 0] = pB _ _ _ _
    unfold pB
    rw [Found.Pnp2673.andL_gen]
    rfl
  exact bf_or T _ _ (bf_not T _ (bf_and T _ _ cp1 cp2)) (bf_eqL T _ _ c1 c2)

/-- the honest context for the points ps of a round and the function f. -/
def gIn (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) : List Bool :=
  enc (tr (n + 1)) (enc (tr L) (enc (tr (pairsOf f (q.1 ++ [q.2])).length) (pchain (pairsOf f (q.1 ++ [q.2])))))

theorem gV_enc (x W : List Bool) :
    gV (enc x W) = (!(pbx x (tk (kx x) W) && pbx x (dp (kx x) W)) || eqL (tk (kx x) W) (dp (kx x) W)) := by
  unfold gV
  rw [fET_enc, sET_enc]

theorem pbx_gIn (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (w : List Bool) :
    pbx (gIn n L f q) w = rdW (pB (tr (n + 1)) (tr L) (enc (tr (pairsOf f (q.1 ++ [q.2])).length) (pchain (pairsOf f (q.1 ++ [q.2])))) w) 0 := by
  unfold pbx gIn
  rw [fET_enc, sET_enc, fET_enc, sET_enc]

theorem kx_gIn (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) : kx (gIn n L f q) = L := by
  unfold kx gIn
  rw [sET_enc, fET_enc]
  exact Found.Owf147.tr_len L

/-- a member of CdW has length L and passes both conditions. -/
theorem cd_cond (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (w : List Bool)
    (h : InL w (CdW n L L f q)) :
    w.length = L /\ (rightAll f (q.1 ++ [q.2]) (toV L w) && goodB n L (toV L w)) = true := by
  have i1 := Found.Pnp2673.InL_filt_inv _ w _ h
  have i2 := Found.Pnp2673.InL_filt_inv _ w _ i1.2
  refine ⟨allBits_len L w i2.2, ?_⟩
  show (rightAll f (q.1 ++ [q.2]) (toV L w) && goodB n L (toV L w)) = true
  rw [i1.1, i2.1]
  rfl

/-- a string of length L passing both conditions is a member of CdW. -/
theorem cond_cd (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (w : List Bool)
    (hl : w.length = L) (hc : (rightAll f (q.1 ++ [q.2]) (toV L w) && goodB n L (toV L w)) = true) :
    InL w (CdW n L L f q) :=
  Found.Pnp2673.InL_filt_of _ w (Found.Pnp2665.and_l hc) _
    (Found.Pnp2673.InL_filt_of _ w (Found.Pnp2665.and_r hc) _
      (Found.Pnp2673.mem_InL w _ (Found.Pnp2668.mem_allBits L w hl)))

/-- **if at most one good circuit agrees, the verifier accepts every witness.** -/
theorem gV_of_ec (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (hE : Ec f (RW n L L) (q.1 ++ [q.2]) <= 1) (W : List Bool) : gV (enc (gIn n L f q) W) = true := by
  rw [gV_enc, kx_gIn, pbx_gIn, pbx_gIn]
  cases h1 : rdW (pB (tr (n + 1)) (tr L) (enc (tr (pairsOf f (q.1 ++ [q.2])).length) (pchain (pairsOf f (q.1 ++ [q.2])))) (tk L W)) 0 with
  | false => rfl
  | true =>
    cases h2 : rdW (pB (tr (n + 1)) (tr L) (enc (tr (pairsOf f (q.1 ++ [q.2])).length) (pchain (pairsOf f (q.1 ++ [q.2])))) (dp L W)) 0 with
    | false => rfl
    | true =>
      have m1 := cd_cond n L f q _ ((pB_iff n L f q _).mp h1)
      have m2 := cd_cond n L f q _ ((pB_iff n L f q _).mp h2)
      exact Found.Pnp3258.pair_of_ec n L L f (q.1 ++ [q.2]) hE _ _ m1.1 m2.1 m1.2 m2.2

/-- **if the verifier accepts every witness of length L + L, at most one good circuit agrees.** -/
theorem ec_of_gV (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (hV : forall W : List Bool, W.length = L + L -> gV (enc (gIn n L f q) W) = true) :
    Ec f (RW n L L) (q.1 ++ [q.2]) <= 1 := by
  refine Found.Pnp3258.ec_le1_of n L L f (q.1 ++ [q.2]) (fun w1 w2 h1 h2 c1 c2 => ?_)
  have p1 := (pB_iff n L f q w1).mpr (cond_cd n L f q w1 h1 c1)
  have p2 := (pB_iff n L f q w2).mpr (cond_cd n L f q w2 h2 c2)
  have hW : (w1 ++ w2).length = L + L := by
    rw [Found.Pnp464.len_app, h1, h2]
  have hv := hV (w1 ++ w2) hW
  rw [gV_enc, kx_gIn, pbx_gIn, pbx_gIn] at hv
  have ht : tk L (w1 ++ w2) = w1 := by rw [<- h1]; exact Found.Owf331.tk_app_exact w1 w2
  have hd : dp L (w1 ++ w2) = w2 := by rw [<- h1]; exact Found.Owf331.dp_app_exact w1 w2
  rw [ht, hd, p1, p2] at hv
  exact hv

end Found.Pnp3261

#print axioms Found.Pnp3261.bf_gV
#print axioms Found.Pnp3261.gV_enc
#print axioms Found.Pnp3261.pbx_gIn
#print axioms Found.Pnp3261.kx_gIn
#print axioms Found.Pnp3261.cd_cond
#print axioms Found.Pnp3261.cond_cd
#print axioms Found.Pnp3261.gV_of_ec
#print axioms Found.Pnp3261.ec_of_gV
