/-
  T330 piece 3489. found/Pnp3489 -- chain 3, step 18t-11h-20x(c5d-11e): the layer list as one register program.
  The context GL3 extends GT (Pnp3473: variable count n, round count R, period list, formula code bits) by the default
  modulus kd, the input count B and Lm. glP is the layer list glOfT S R ps kd B (tFS Lm S) (Lm + 1) over the slot list S
  of the formula (Pnp3488), whose value is the one of glT (Pnp3487 den_glS). On the inputs RT3 (the conditions of RT
  over GL3), the slot list has value bound c = Wsl (|z| + Ct) (Pnp3470 vb_toSlotsU, as in Pnp3473), every other entry of
  the environment is at most |z| <= c, so the layer list has value bound Wg c (Pnp3488 vb_glS). Wg has the polynomial
  companion WgP (pe_Wg), so cf_of_VB (Pnp3047) makes the layer list one register program (cf_glP).
    * PcP, MgP, EBP, GLgP, stcP, WgP, pe_Wg, GL3, SL, glP, RT3, bnd_nat3, bnd_len3, mem_le, cf_glP.
  CIC dependence: none.
-/
import found.Pnp3488
import found.Pnp3473
namespace Found.Pnp3489
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_id)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3047 (cf_of_VB)
open Found.Pnp3212 (var_le vb_var)
open Found.Pnp3214 (decE decE_ok nat_le_code len_le_vc)
open Found.Pnp3304 (slTy)
open Found.Pnp3306 (glTy glOfT)
open Found.Pnp3338 (litL facL toSlotsT)
open Found.Pnp3398 (QA)
open Found.Pnp3470 (Wsl)
open Found.Pnp3472 (WslP pe_Wsl n6)
open Found.Pnp3473 (Ct)
open Found.Pnp3487 (tFS)
open Found.Pnp3488 (Wg)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)

def PcP (C : PE) : PE := .mul (.mul (.c 2) (.add C (.c 1))) C

def MgP (C : PE) : PE :=
  .add (.add (.add (.add (PcP C) (PcP C)) (.c 2)) (.add (.add (PcP C) (PcP C)) (.c 2)))
    (.add (.mul (.c 3) (PcP C)) (.add (.add (.mul (.c 2) (.add C (.c 1))) (.c 3)) (.add C (.c 2))))

def EBP (s0 C M K n t : PE) : PE :=
  .add (.add (.add (.add (.mul s0 (.add (.add (.add C (.add (.mul (.c 24) M) (.c 98))) (.add C (.add (.mul (.c 24) M) (.c 98)))) (.c 2))) (.c 2))
      (.add (.mul s0 (.add (.add (.add C (.add (.mul (.c 24) M) (.c 98))) (.add C (.add (.mul (.c 24) M) (.c 98)))) (.c 2))) (.c 2))) (.c 2))
    (.add (.add (.add (n6 K) (n6 K)) (.c 2)) (.add (.add (.add (n6 n) (n6 n)) (.c 2)) (n6 t)))

def GLgP (C : PE) : PE :=
  .add (.mul (.add C (.c 1)) (.add (.add (EBP C C C C C (MgP C)) (EBP C C C C C (MgP C))) (.c 2))) (.c 2)

def stcP (M : PE) : PE :=
  .add (.add (.add (.add (.add (.add (.c 8) (.c 8)) (.c 2)) (n6 M)) (.add (.add (.add (.c 8) (.c 8)) (.c 2)) (n6 M))) (.c 2))
    (.add (.add (.add (n6 M) (n6 M)) (.c 2)) (n6 M))

def WgP (C : PE) : PE :=
  .add (.add (.mul (.c 3) (n6 (MgP C))) (.c 2))
    (.add (.add (.mul (.c 24) (MgP C)) (.c 98)) (.add (stcP (MgP C)) (.add (n6 C) (.add C (GLgP C)))))

theorem pe_Wg (c : Nat) : pe (WgP .x) c = Wg c := rfl

/-- the context: variable count, round count, period list, formula code, default modulus, input count, Lm. -/
def GL3 : List Ty := [.nat, .nat, .list .nat, .list .bool, .nat, .nat, .nat]

/-- the slot list of the formula. -/
def SL (fac : Nat -> List (Nat × Nat)) (Mt : Nat) : Tm GL3 (.list slTy) :=
  toSlotsT (.var .z) (.var (.s .z)) (.var (.s (.s .z))) fac Mt (.var (.s (.s (.s .z))))

/-- the layer list with the slot count from the slot list. -/
def glP (fac : Nat -> List (Nat × Nat)) (Mt : Nat) : Tm GL3 (.list glTy) :=
  glOfT (SL fac Mt) (.var (.s .z)) (.var (.s (.s .z))) (.var (.s (.s (.s (.s .z))))) (.var (.s (.s (.s (.s (.s .z))))))
    (tFS (.var (.s (.s (.s (.s (.s (.s .z))))))) (SL fac Mt)) (.succ (.var (.s (.s (.s (.s (.s (.s .z))))))))

section
variable (fac : Nat -> List (Nat × Nat)) (Mt : Nat)

/-- the inputs of the layer list program. -/
def RT3 (z : List Bool) : Prop :=
  Exists fun r : Env GL3 => Exists fun f : AF => Exists fun K : Nat => Exists fun A : Nat => Exists fun Z : Nat =>
  Exists fun G1 : Nat => Exists fun D : Nat => Exists fun Mx : Nat => Exists fun P1 : Nat =>
    z = cV (envCode r) /\ QA (litL (G := GL3) (facL fac 0 (Mt + 1))) r fac (r.get .z) G1 K A D Z f /\ 3 <= G1 /\
    ModsOK (fun m => m <= Mx) f /\ ModsOK (fun m => m <= Mt) f /\
    (forall y : Nat, List.Mem y (r.get (.s (.s .z))) -> y <= P1) /\ r.get (.s (.s (.s .z))) = encA f [] /\
    K <= z.length /\ A <= z.length /\ D <= z.length /\ Z <= z.length /\ Mx <= z.length /\ P1 <= z.length /\
    G1 <= z.length /\ (tkA f []).length <= z.length

theorem bnd_nat3 {G : List Ty} (r : Env G) (v : Var G .nat) : Nat.le (r.get v) (cV (envCode r)).length :=
  Nat.le_trans (nat_le_code _) (var_le r v)

theorem bnd_len3 {G : List Ty} {t : Ty} (r : Env G) (v : Var G (.list t)) : (r.get v).length <= (cV (envCode r)).length :=
  Nat.le_trans (len_le_vc _ _) (var_le r v)

theorem mem_le {G : List Ty} (r : Env G) (v : Var G (.list .nat)) (a : Nat) (h : List.Mem a (r.get v)) :
    Nat.le a (cV (envCode r)).length :=
  Nat.le_trans (nat_le_code a) (Nat.le_trans (Found.Pnp3155.code_mem .nat h) (var_le r v))

/-- **the layer list is one register program on RT3.** -/
theorem cf_glP (hfac0 : fac 0 = []) :
    CompF (RT3 fac Mt) (fun z => cV (vc (.list glTy) (den (glP fac Mt) (decE GL3 z)))) := by
  refine cf_of_VB _ (RT3 fac Mt) (fun z => z) (decE GL3)
    (Found.Pnp3.comp (WgP .x) (Found.Pnp3.comp WslP (.add .x (.c (Ct fac Mt))))) .x (cf_id (RT3 fac Mt)) ?_ ?_ ?_
  · intro z hz
    have ⟨r, _, _, _, _, _, _, _, _, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
  · intro z hz
    have ⟨r, f, K, A, Z, G1, D, Mx, P1, ez, hq, hG, hmx, hmt, hP1, hb, hK, hA, hD, hZ, hMx, hP1s, hG1, htk⟩ := hz
    subst ez
    rw [decE_ok, Found.Pnp3.pe_comp, Found.Pnp3.pe_comp, pe_Wg]
    show VB (Wg (pe WslP ((cV (envCode r)).length + Ct fac Mt))) _ r
    rw [pe_Wsl]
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
  · intro z hz
    have ⟨r, _, _, _, _, _, _, _, _, ez, _⟩ := hz
    subst ez
    rw [decE_ok]
    exact Nat.le_refl _
end

end Found.Pnp3489

#print axioms Found.Pnp3489.pe_Wg
#print axioms Found.Pnp3489.bnd_nat3
#print axioms Found.Pnp3489.bnd_len3
#print axioms Found.Pnp3489.mem_le
#print axioms Found.Pnp3489.cf_glP
