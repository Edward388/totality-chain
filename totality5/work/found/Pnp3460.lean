/-
  T330 piece 3460. found/Pnp3460 -- chain 3, step 18t-11h-20x(c5d-4d): the value bound of the slot list.
  The slot list toSlotsT nt ... bits appends the shifted compiled slots (mapGT of instST nt over the first part of the
  compiler term crT) to the variable slots varSlotsT nt. Under the hypotheses of vb_crT (Pnp3452), with nt of value
  bound W, every wire of every compiled slot shifted by nt at most M, 6M + 2 <= W, 2(6M + 2) + 10 <= W and the code of
  the final slot list at most W, the whole term toSlotsT has value bound W (vb_toSlotsT).
    * vb_toSlotsT.
  CIC dependence: none.
-/
import found.Pnp3452
import found.Pnp3454
import found.Pnp3456
import found.Pnp3407
namespace Found.Pnp3460
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (revT appT den_app)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3304 (slTy)
open Found.Pnp3334 (srTy)
open Found.Pnp3336 (crTy)
open Found.Pnp3338 (litL facL crT instST varSlotsT toSlotsT)
open Found.Pnp3398 (QA)
open Found.Pnp3443 (WbF cF MF BsF)
open Found.Pnp3450 (SB)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)

variable {G : List Ty}

/-- **the value bound of the slot list.** -/
theorem vb_toSlotsT (r : Env G) (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (n K A Z : Nat) (R : Tm G .nat)
    (psL : Tm G (.list .nat)) (f : AF) (G1 D : Nat)
    (hf : QA (litL (G := G) (facL fac 0 (Mt + 1))) r fac n G1 K A D Z f) (hG : 3 <= G1)
    (Mx : Nat) (hmx : ModsOK (fun m => m <= Mx) f) (P1 : Nat) (hP1 : forall y : Nat, List.Mem y (den psL r) -> y <= P1)
    (hfac0 : fac 0 = []) (W : Nat)
    (hWb : WbF (tkA f []).length (cF G1 K A D Z n Mx (den R r) (den psL r))
      (MF G1 A D Z n Mx (den R r) P1 (den psL r)) (BsF n A Z Mx) (Z * (A + 1)) <= W)
    (hR : VB W R r) (hps : VB W psL r)
    (htc : (cV (vc (.list (.list (.prod .nat .nat))) (facL fac 0 (Mt + 1)))).length <= W)
    (bits : Tm G (.list .bool)) (hb : den bits r = encA f []) (hbv : VB W bits r)
    (Mb B : Nat) (h8 : 8 <= W) (h14 : 14 <= W) (hMb : 6 * Mb + 2 <= W) (h6 : 6 <= Mb) (hBM : B <= Mb) (hSB : SB Mb B <= W)
    (hlen : (den (revT bits) r).length <= B)
    (nt : Tm G .nat) (hnt : VB W nt r) (M : Nat) (hM : 6 * M + 2 <= W)
    (hP : (6 * M + 2) + (6 * M + 2) + 2 + 8 <= W)
    (hW : forall x, List.Mem x (den (Tm.fst (crT R psL fac Mt bits)) r) -> forall w, List.Mem w x.2.2 -> Nat.add (den nt r) w.1.1 <= M)
    (hTot : (cV (vc (.list slTy) (den (toSlotsT nt R psL fac Mt bits) r))).length <= W) :
    VB W (toSlotsT nt R psL fac Mt bits) r := by
  have hcr := Found.Pnp3452.vb_crT r fac Mt n K A Z R psL f G1 D hf hG Mx hmx P1 hP1 hfac0 W hWb hR hps htc bits hb hbv Mb B h8 h14 hMb h6 hBM hSB hlen
  have hTot' : (cV (vc (.list slTy) (List.append (den (varSlotsT nt) r) (den (mapGT (instST nt) (Tm.fst (crT R psL fac Mt bits))) r)))).length <= W := by
    rw [← den_app]
    exact hTot
  have hA := Nat.le_trans (Found.Pnp3155.code_app_l slTy _ _) hTot'
  have hB := Nat.le_trans (Found.Pnp3154.code_app_r slTy _ _) hTot'
  have hB' := hB
  rw [den_mapGT] at hB'
  have hcr1 : (cV (vc (.list srTy) (den (Tm.fst (crT R psL fac Mt bits)) r))).length <= W :=
    Nat.le_trans (Found.Pnp3404.cl (a := .list srTy) (b := .prod (.list Found.Pnp3334.wrTy) .nat) (den (crT R psL fac Mt bits) r)) hcr.1
  have hfst : VB W (Tm.fst (crT R psL fac Mt bits)) r := ⟨hcr1, hcr⟩
  have hf : forall x, List.Mem x (den (Tm.fst (crT R psL fac Mt bits)) r) -> VB W (instST nt) (Env.cons x r) := fun x hx =>
    Found.Pnp3454.vb_instST W M h8 hM hP nt r hnt x (Nat.le_trans (Found.Pnp3155.code_mem srTy hx) hcr1)
      (Nat.le_trans (Found.Pnp3155.code_mem slTy (Found.Pnp3407.mem_mapF (fun x => den (instST nt) (Env.cons x r)) x _ hx)) hB') (hW x hx)
  exact Found.Pnp3003.vb_app W _ _ r (Found.Pnp3456.vb_varSlotsT W nt r hnt hA)
    (Found.Pnp3154.vb_mapGT W (instST nt) r _ hfst
      (Nat.le_trans (Nat.le_of_eq Found.Pnp2999.nil_len) (Nat.le_trans (Nat.le_add_left 2 6) h8)) hf hB') hTot'

end Found.Pnp3460

#print axioms Found.Pnp3460.vb_toSlotsT
