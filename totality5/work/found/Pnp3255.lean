/-
  T330 piece 3255. found/Pnp3255 -- chain 3, step C3-7 s4 (TLA9f-18t-1): the front term on a padded input. The seed
  table can be longer than the code of its input environment, so the program reads w = enc pad z with z the code of
  the environment and bounds every size by |w| (RSFP). Then frontT has bounded values at the width WFPE PM of |w| and
  the front term is one program on padded inputs (cf_frontP, via cf_of_VB with the input map sET).
    * RSFP, cf_frontP.
  CIC dependence: none.
-/
import found.Pnp3252
import found.Pnp242
namespace Found.Pnp3255
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_mono)
open Found.Pnp3005 (allB)
open Found.Pnp3047 (cf_of_VB)
open Found.Pnp2181 (sET cf_sET sET_enc)
open Found.Pnp3214 (decE decE_ok)
open Found.Pnp3215 (Mz PM n_le_Mz add_le_Mz sq_le_Mz aqq_le_Mz lt_Mz dbl1_le_Mz)
open Found.Pnp3225 (g2)
open Found.Pnp3240 (GI hvF env8 envF frontT)
open Found.Pnp3251 (vb_frontT)
open Found.Pnp3252 (WFPE pe_WF bndI_nat bndI_list)

/-- padded inputs: w = enc pad z with z the code of a front environment, all sizes at most |w|. -/
def RSFP (w : List Bool) : Prop :=
  Exists fun q : Nat => Exists fun g0 : Nat => Exists fun g : List Nat => Exists fun r : Env GI =>
  Exists fun pad : List Bool =>
    w = enc pad (cV (envCode r)) /\ (hvF r).2 = g0 :: g /\ r.get (.s .z) = q + 1 /\ r.get (.s (.s .z)) = g.length + 1 /\
    allB q (g0 :: g) /\ allB q (r.get .z) /\ 1 <= (r.get .z).length /\
    Nat.le (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) w.length /\ 1 <= Nat.pow (r.get .z).length (r.get (.s (.s .z))) /\
    Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z)))))
      (r.get (.s (.s (.s (.s (.s .z))))))) w.length /\
    (cV (envCode (env8 r))).length <= w.length /\ (cV (envCode (envF q r))).length <= w.length

/-- **the front term is one program on padded inputs.** -/
theorem cf_frontP : CompF RSFP (fun w => cV (vc (.list (.list (.list .nat))) (den frontT (decE GI (sET w))))) := by
  refine cf_of_VB frontT RSFP sET (fun w => decE GI (sET w)) (WFPE PM) .x (cf_mono _ RSFP sET cf_sET (fun _ _ => True.intro))
    ?_ ?_ ?_
  · intro w hw
    have ⟨_, _, _, r, pad, ew, _⟩ := hw
    subst ew
    rw [sET_enc, decE_ok]
  · intro w hw
    have ⟨q, g0, g, r, pad, ew, hg, hp, hn', hgB, hEB, hE1, hEK, hX1, hK, hc8, hcF⟩ := hw
    subst ew
    rw [sET_enc, decE_ok, pe_WF]
    have hz := Found.Pnp242.len_enc pad (cV (envCode r))
    have hq : q + 1 <= (enc pad (cV (envCode r))).length := Nat.le_trans (hp ▸ bndI_nat r (.s .z)) hz
    have hq' : q <= (enc pad (cV (envCode r))).length := Nat.le_trans (Nat.le_succ q) hq
    have hgl : g.length + 1 <= (enc pad (cV (envCode r))).length := Nat.le_trans (hn' ▸ bndI_nat r (.s (.s .z))) hz
    exact vb_frontT q g0 (Mz (enc pad (cV (envCode r))).length) g r (n_le_Mz _ _ hz) (n_le_Mz _ _ hc8)
      (n_le_Mz _ _ hcF) hg hp hn' (aqq_le_Mz _ q hq') (add_le_Mz _ q q hq' hq') (lt_Mz _ _ hq) (n_le_Mz _ _ hgl)
      (dbl1_le_Mz _ _ hgl) (Nat.le_trans (g2 _) (dbl1_le_Mz _ _ hgl)) hEB hE1
      (n_le_Mz _ _ (Nat.le_trans (bndI_list r .z) hz)) (n_le_Mz _ _ hEK) hX1 (sq_le_Mz _ _ hEK) (n_le_Mz _ _ hK)
      (n_le_Mz _ _ (Nat.le_trans (bndI_nat r _) hz)) (n_le_Mz _ _ (Nat.le_trans (bndI_nat r _) hz)) hgB
  · intro w hw
    have ⟨_, _, _, r, pad, ew, _⟩ := hw
    subst ew
    rw [sET_enc, decE_ok]
    exact Found.Pnp242.len_enc pad _

end Found.Pnp3255

#print axioms Found.Pnp3255.cf_frontP
