/-
  T330 piece 3548. found/Pnp3548 -- chain 3, step c5d-14h: the value bound of the layer list on its inputs.
  The proof of cf_glP (Pnp3489) shows, on an input z of RT3, that the layer list glP has value bound
  Wg (Wsl (|z| + Ct)) in the decoded environment. That bound is stated here on its own (vb_glP), so that the value bound
  hypothesis hG of vb_ffMsT (Pnp3538) can be met inside one program on the inputs RT3.
    * vb_glP.
  CIC dependence: none.
-/
import found.Pnp3489
namespace Found.Pnp3548
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3212 (vb_var)
open Found.Pnp3214 (decE decE_ok)
open Found.Pnp3470 (Wsl)
open Found.Pnp3473 (Ct)
open Found.Pnp3488 (Wg)
open Found.Pnp3489 (GL3 SL glP RT3 bnd_nat3 bnd_len3 mem_le)
open Found.Pnp821 (encA)
open Found.Pnp3338 (facL)

/-- **the layer list's value bound on the inputs RT3.** -/
theorem vb_glP (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (hfac0 : fac 0 = []) (z : List Bool) (hz : RT3 fac Mt z) :
    VB (Wg (Wsl (z.length + Ct fac Mt))) (glP fac Mt) (decE GL3 z) := by
    have ⟨r, f, K, A, Z, G1, D, Mx, P1, ez, hq, hG, hmx, hmt, hP1, hb, hK, hA, hD, hZ, hMx, hP1s, hG1, htk⟩ := hz
    subst ez
    rw [decE_ok]
    have hz6 : (cV (envCode r)).length <= (cV (envCode r)).length + Ct fac Mt := Nat.le_add_right _ _
    have hs6 : 6 <= (cV (envCode r)).length + Ct fac Mt := Nat.le_trans (Nat.le_add_left 6 _) (Nat.le_add_left _ _)
    have up : forall a : Nat, a <= (cV (envCode r)).length -> a <= (cV (envCode r)).length + Ct fac Mt :=
      fun a h => Nat.le_trans h hz6
    have henc : (encA f []).length <= (cV (envCode r)).length := hb ▸ bnd_len3 r (.s (.s (.s .z)))
    have htc : (cV (vc (.list (.list (.prod .nat .nat))) (facL fac 0 (Mt + 1)))).length <= (cV (envCode r)).length + Ct fac Mt :=
      Nat.le_trans (Nat.le_add_right _ 6) (Nat.le_add_left _ _)
    have hSv : VB (Wsl ((cV (envCode r)).length + Ct fac Mt)) (SL fac Mt) r :=
      Found.Pnp3470.vb_toSlotsU r fac Mt (r.get .z) K A Z (.var (.s .z)) (.var (.s (.s .z))) f G1 D hq hG Mx hmx hmt
        P1 hP1 hfac0 (.var (.s (.s (.s .z)))) hb (.var .z) rfl (r.get (.s .z)) rfl (r.get (.s (.s .z))) rfl
        _ hs6 (up _ (bnd_nat3 r .z)) (up _ hK) (up _ hA) (up _ hD) (up _ hZ) (up _ hMx) (up _ (bnd_nat3 r (.s .z)))
        (up _ (bnd_len3 r (.s (.s .z)))) (up _ hP1s) (up _ hG1) (up _ htk) (up _ henc) htc
        (vb_var _ r _ hz6) (vb_var _ r _ hz6) (vb_var _ r _ hz6) (vb_var _ r _ hz6)
    have hcz : (cV (envCode r)).length <= Wsl ((cV (envCode r)).length + Ct fac Mt) :=
      Nat.le_trans hz6 (Found.Pnp3470.s_le _)
    have hS := (Found.Pnp3338.den_toSlotsT (.var .z) (.var (.s .z)) (.var (.s (.s .z))) fac Mt (.var (.s (.s (.s .z)))) r f hb hmt).trans
      (Found.Pnp3334.mapL_lm _ _)
    have vv : forall {t : Ty} (v : Var GL3 t), VB (Wsl ((cV (envCode r)).length + Ct fac Mt)) (.var v) r :=
      fun v => vb_var _ r v hcz
    exact Found.Pnp3488.vb_glS (SL fac Mt) (.var (.s .z)) (.var (.s (.s (.s (.s .z))))) (.var (.s (.s (.s (.s (.s .z))))))
      (.var (.s (.s (.s (.s (.s (.s .z))))))) (.var (.s (.s .z))) r _ hS _ hSv (vv _) (vv _) (vv _) (vv _) (vv _)
      _ _ _ _ rfl rfl rfl rfl (Nat.le_trans (bnd_nat3 r _) hcz) (Nat.le_trans (bnd_nat3 r _) hcz)
      (Nat.le_trans (bnd_nat3 r _) hcz) (Nat.le_trans (bnd_nat3 r _) hcz)
      (fun a ha => Nat.le_trans (mem_le r (.s (.s .z)) a ha) hcz)

end Found.Pnp3548

#print axioms Found.Pnp3548.vb_glP
