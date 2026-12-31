/-
  T330 piece 3466. found/Pnp3466 -- chain 3, step 18t-11h-20x(c5d-5c): the slot-list value bound with its three list
  hypotheses discharged.
  vb_toSlotsT (Pnp3460) asks three facts about lists: the reversed formula code is short (hlen), every instantiated wire
  index is at most M (hW) and the final slot list has a short code (hTot). Here hlen holds with B = |encA f []| (den_rev,
  len_revS), hW follows from the formula property QA (variables below n) and hW_crT (Pnp3462) once n + (n + Z (A+1)) <= M,
  and hTot follows from hTot_code (Pnp3464) and the monotonicity of the slot bound siB (siB_mono) once
  (n + Z (A+1)) (2 siB ((R+1) D + |ps| + 1) G (n + (n + Z (A+1))) K + 2) + 2 <= W. So the slot-list term is bounded by W
  under size conditions only (vb_toSlotsQ).
    * iB_mono, siB_mono, vb_toSlotsQ.
  CIC dependence: none.
-/
import found.Pnp3464
namespace Found.Pnp3466
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (revT den_rev)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3304 (slTy)
open Found.Pnp3338 (litL facL crT toSlotsT)
open Found.Pnp3398 (QA)
open Found.Pnp3443 (WbF cF MF BsF)
open Found.Pnp3450 (SB)
open Found.Pnp3464 (iB siB)
open Found.Pnp815 (AF szA dpA)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)

variable {G : List Ty}

theorem iB_mono (B B' : Nat) (h : B <= B') : iB B <= iB B' := by
  have h6 : 6 * B + 2 <= 6 * B' + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h6 h6) 2) 8

theorem siB_mono (T T' Gk B B' k : Nat) (hT : T <= T') (hB : B <= B') : siB T Gk B k <= siB T' Gk B' k := by
  have h6 : 6 * T + 2 <= 6 * T' + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hT) 2
  have hw : k * (2 * iB B + 2) + 2 <= k * (2 * iB B' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (iB_mono B B' hB)) 2)) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h6 h6) 2) (Nat.add_le_add_left hw _)

/-- **the slot-list term is bounded by W under size conditions only.** -/
theorem vb_toSlotsQ (r : Env G) (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (n K A Z : Nat) (R : Tm G .nat)
    (psL : Tm G (.list .nat)) (f : AF) (G1 D : Nat)
    (hf : QA (litL (G := G) (facL fac 0 (Mt + 1))) r fac n G1 K A D Z f) (hG : 3 <= G1)
    (Mx : Nat) (hmx : ModsOK (fun m => m <= Mx) f) (hmt : ModsOK (fun m => m <= Mt) f)
    (P1 : Nat) (hP1 : forall y : Nat, List.Mem y (den psL r) -> y <= P1)
    (hfac0 : fac 0 = []) (W : Nat)
    (hWb : WbF (tkA f []).length (cF G1 K A D Z n Mx (den R r) (den psL r))
      (MF G1 A D Z n Mx (den R r) P1 (den psL r)) (BsF n A Z Mx) (Z * (A + 1)) <= W)
    (hR : VB W R r) (hps : VB W psL r)
    (htc : (cV (vc (.list (.list (.prod .nat .nat))) (facL fac 0 (Mt + 1)))).length <= W)
    (bits : Tm G (.list .bool)) (hb : den bits r = encA f []) (hbv : VB W bits r)
    (Mb : Nat) (h8 : 8 <= W) (h14 : 14 <= W) (hMb : 6 * Mb + 2 <= W) (h6 : 6 <= Mb)
    (hBM : (encA f []).length <= Mb) (hSB : SB Mb (encA f []).length <= W)
    (nt : Tm G .nat) (hnt : VB W nt r) (hn : den nt r = n) (Rv : Nat) (hRv : den R r = Rv)
    (ps : List Nat) (hpsv : den psL r = ps)
    (M : Nat) (hM : 6 * M + 2 <= W) (hP : (6 * M + 2) + (6 * M + 2) + 2 + 8 <= W)
    (hnM : n + (n + Z * (A + 1)) <= M)
    (hTW : (n + Z * (A + 1)) * (2 * siB ((Rv + 1) * D + ps.length + 1) G1 (n + (n + Z * (A + 1))) K + 2) + 2 <= W) :
    VB W (toSlotsT nt R psL fac Mt bits) r := by
  have hv := hf.1
  have hfK := hf.2.1
  have hc := hf.2.2.1
  have hA := hf.2.2.2.1
  have hD := hf.2.2.2.2.2.1
  have hZ := hf.2.2.2.2.2.2
  have hlen : (den (revT bits) r).length <= (encA f []).length := by
    rw [den_rev]
    exact Nat.le_of_eq ((Found.Pnp3005.len_revS (den bits r)).trans (congrArg List.length hb))
  have hLZ : (Found.Pnp3332.compRF (den R r) (den psL r) fac f).1.length <= Z * (A + 1) :=
    Nat.le_trans (Found.Pnp3378.len_compRF (den R r) (den psL r) fac A f hA) (Nat.mul_le_mul_right _ hZ)
  have hW := Found.Pnp3462.hW_crT R psL fac Mt bits r f hb hmt n hv (den nt r) M (by
    rw [hn]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left hLZ n) n) hnM)
  have hT0 := Found.Pnp3464.hTot_code nt R psL fac Mt bits r f hb hmt G1 K A n Rv ps hn hRv hpsv hG hv hfK hc hA
  have hTot : (cV (vc (.list slTy) (den (toSlotsT nt R psL fac Mt bits) r))).length <= W := by
    refine Nat.le_trans hT0 (Nat.le_trans ?_ hTW)
    have hsz : szA f * (A + 1) <= Z * (A + 1) := Nat.mul_le_mul_right _ hZ
    have hT : (Rv + 1) * dpA f + ps.length + 1 <= (Rv + 1) * D + ps.length + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hD) _) _
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_left hsz n)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (siB_mono _ _ G1 _ _ K hT
        (Nat.add_le_add_left (Nat.add_le_add_left hsz n) n))) 2)) 2
  exact Found.Pnp3460.vb_toSlotsT r fac Mt n K A Z R psL f G1 D hf hG Mx hmx P1 hP1 hfac0 W hWb hR hps htc bits hb hbv
    Mb (encA f []).length h8 h14 hMb h6 hBM hSB hlen nt hnt M hM hP hW hTot

end Found.Pnp3466

#print axioms Found.Pnp3466.iB_mono
#print axioms Found.Pnp3466.siB_mono
#print axioms Found.Pnp3466.vb_toSlotsQ
