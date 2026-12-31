/-
  T330 piece 3443. found/Pnp3443 -- chain 3, step 18t-11h-20x(c5c-3): the parameters of the token run.
  The code caps wB, sB and capB are monotone (wB_mono, sB_mono, capB_mono). Fixing the parameters of cr_run
  (Pnp3434) as explicit expressions in n, K, A, D, Z, the maximal modulus Mx, the size R, the list ps and a bound P1 on
  its entries (TpF, BsF, BpF, cF, MF, WbF), all its inequalities follow from the one bound WbF <= W. So for a formula
  f with QA whose moduli are at most Mx, when row 0 of the table is empty, the token run of the slot compiler has
  value bound W (cr_runP).
    * wB_mono, sB_mono, capB_mono, TpF, BsF, BpF, cF, MF, WbF, cr_runP.
  CIC dependence: none.
-/
import found.Pnp3441
namespace Found.Pnp3443
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp815 (AF)
open Found.Pnp2989 (revT)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3025 (TokT runT)
open Found.Pnp3310 (nthG)
open Found.Pnp3336 (crTy crOps)
open Found.Pnp3383 (wB sB gB)
open Found.Pnp3398 (QA)
open Found.Pnp3402 (TC)
open Found.Pnp3428 (capB)
open LibAccPrimeList (ModsOK)
open LibAccToLC (tMain)

theorem wB_mono (B B' : Nat) (h : B <= B') : wB B <= wB B' := by
  have ha : 6 * B + 2 <= 6 * B' + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2
  have hx : (6 * B + 2) + (6 * B + 2) + 2 + 8 <= (6 * B' + 2) + (6 * B' + 2) + 2 + 8 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) 8
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) 8

theorem sB_mono (T T' G B B' k k' : Nat) (hT : T <= T') (hB : B <= B') (hk : k <= k') : sB T G B k <= sB T' G B' k' := by
  have h6 : 6 * T + 2 <= 6 * T' + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hT) 2
  have hw : k * (2 * wB B + 2) + 2 <= k' * (2 * wB B' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hk (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (wB_mono B B' hB)) 2)) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h6 h6) 2) (Nat.add_le_add_left hw _)

theorem capB_mono (T T' G B B' K K' Sc Sc' Kw Kw' D D' : Nat) (hT : T <= T') (hB : B <= B') (hK : K <= K')
    (hSc : Sc <= Sc') (hKw : Kw <= Kw') (hD : D <= D') : capB T G B K Sc Kw D <= capB T' G B' K' Sc' Kw' D' := by
  have hs := sB_mono T T' G B B' K K' hT hB hK
  have hx : Sc * (2 * sB T G B K + 2) + 2 <= Sc' * (2 * sB T' G B' K' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hSc (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) 2)) 2
  have hy : Kw * (2 * wB B + 2) + 2 <= Kw' * (2 * wB B' + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hKw (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (wB_mono B B' hB)) 2)) 2
  have hd : 6 * D + 2 <= 6 * D' + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hD) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hx hx) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) hd)

/-- the time cap. -/
def TpF (D R : Nat) (ps : List Nat) : Nat := TC D R ps + tMain R (D + 1)
/-- the wire index cap of the stack. -/
def BsF (n A Z Mx : Nat) : Nat := Z * (A + 1) + n + Mx
/-- the wire index cap of the operations. -/
def BpF (n A Z Mx : Nat) : Nat := Z * (A + 1) + BsF n A Z Mx + A
/-- the code bound of the values. -/
def cF (G1 K A D Z n Mx R : Nat) (ps : List Nat) : Nat :=
  capB (TpF D R ps) G1 (BpF n A Z Mx) (K + 1 + A) (Z * (A + 1) + Z * (A + 1) + (A + 1)) ((K + 1) + (K + 1)) (D + 1)
/-- the number bound. -/
def MF (G1 A D Z n Mx R P1 : Nat) (ps : List Nat) : Nat :=
  (R + 1) * (D + 1) + (BpF n A Z Mx + (G1 + (TpF D R ps + P1)))
/-- the value bound. -/
def WbF (nt c M Bs Ss : Nat) : Nat :=
  ((nt + 1) * (2 * c + 2) + 2) + (c + ((3 * (6 * M + 2) + 2) + (wB M + ((6 * Ss + 2) + ((6 * Bs + 80) + 8)))))

/-- **the token run of the slot compiler with the parameters fixed.** -/
theorem cr_runP {G0 : List Ty} (tab : Tm G0 (.list (.list (.prod .nat .nat)))) (r : Env G0)
    (fac : Nat -> List (Nat × Nat)) (n K A Z : Nat) (R : Tm G0 .nat) (psL : Tm G0 (.list .nat)) (f : AF) (G1 D : Nat)
    (hf : QA tab r fac n G1 K A D Z f) (hG : 3 <= G1)
    (Mx : Nat) (hmx : ModsOK (fun m => m <= Mx) f) (P1 : Nat) (hP1 : forall y : Nat, List.Mem y (den psL r) -> y <= P1)
    (h0 : nthG [] (den tab r) 0 = [])
    (W : Nat)
    (hWb : WbF (tkA f []).length (cF G1 K A D Z n Mx (den R r) (den psL r))
      (MF G1 A D Z n Mx (den R r) P1 (den psL r)) (BsF n A Z Mx) (Z * (A + 1)) <= W)
    (hR : VB W R r) (hps : VB W psL r) (htab : VB W tab r)
    (toks : Tm G0 (.list TokT)) (ht : den toks r = tkA f []) (hrt : VB W (revT toks) r) :
    VB W (runT (crOps R psL tab) toks .nil) r := by
  -- the summands of the value bound
  have e1 : ((tkA f []).length + 1) * (2 * cF G1 K A D Z n Mx (den R r) (den psL r) + 2) + 2 <= W :=
    Nat.le_trans (Nat.le_add_right _ _) hWb
  have e2 : cF G1 K A D Z n Mx (den R r) (den psL r) <= W :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hWb
  have e3 : 3 * (6 * MF G1 A D Z n Mx (den R r) P1 (den psL r) + 2) + 2 <= W :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hWb
  have e4 : wB (MF G1 A D Z n Mx (den R r) P1 (den psL r)) <= W :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hWb
  have e5 : 6 * (Z * (A + 1)) + 2 <= W :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hWb
  have e6 : 6 * BsF n A Z Mx + 80 <= W :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hWb
  have h8 : 8 <= W :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left 8 _)
      (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hWb
  have h2 : 2 <= W := Nat.le_trans (Nat.le_add_left 2 6) h8
  -- the caps
  have hTp : TC D (den R r) (den psL r) <= TpF D (den R r) (den psL r) := Nat.le_add_right _ _
  have hBsBp : BsF n A Z Mx <= BpF n A Z Mx := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ A)
  have hSA : Z * (A + 1) + A <= BpF n A Z Mx := Nat.add_le_add_right (Nat.le_add_right _ _) A
  have hSB : Z * (A + 1) + BsF n A Z Mx <= BpF n A Z Mx := Nat.le_add_right _ A
  have hKw1 : 1 <= K + 1 := Nat.succ_le_succ (Nat.zero_le K)
  have hKK : K + 1 <= K + 1 + A := Nat.le_add_right _ A
  have hSc : Z * (A + 1) <= Z * (A + 1) + Z * (A + 1) + (A + 1) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ (A + 1))
  -- the number bound
  have hmM : Nat.succ (den R r) * Nat.succ D <= MF G1 A D Z n Mx (den R r) P1 (den psL r) := Nat.le_add_right _ _
  have hBpM : BpF n A Z Mx <= MF G1 A D Z n Mx (den R r) P1 (den psL r) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hGM : G1 <= MF G1 A D Z n Mx (den R r) P1 (den psL r) :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right G1 _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  have hTpM : TpF D (den R r) (den psL r) <= MF G1 A D Z n Mx (den R r) P1 (den psL r) :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ P1) (Nat.le_add_left _ G1)) (Nat.le_add_left _ _))
      (Nat.le_add_left _ _)
  have hP1M : P1 <= MF G1 A D Z n Mx (den R r) P1 (den psL r) :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left P1 _) (Nat.le_add_left _ G1)) (Nat.le_add_left _ _))
      (Nat.le_add_left _ _)
  have hRM : Nat.succ (den R r) <= MF G1 A D Z n Mx (den R r) P1 (den psL r) :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (Nat.succ (den R r))).symm)
      (Nat.mul_le_mul_left (Nat.succ (den R r)) (Nat.succ_le_succ (Nat.zero_le D)))) hmM
  have hDM : Nat.succ D <= MF G1 A D Z n Mx (den R r) P1 (den psL r) :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul (D + 1)).symm)
      (Nat.mul_le_mul_right (D + 1) (Nat.succ_le_succ (Nat.zero_le (den R r))))) hmM
  have hTCM : Nat.succ (den R r) * D + (den psL r).length + 1 <= MF G1 A D Z n Mx (den R r) P1 (den psL r) :=
    Nat.le_trans hTp hTpM
  have bl : Nat.le (Nat.succ (den psL r).length) (MF G1 A D Z n Mx (den R r) P1 (den psL r)) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (den psL r).length (Nat.succ (den R r) * D)) 1) hTCM
  -- the moduli and the rows
  have hMxB : Mx <= BsF n A Z Mx := Nat.le_add_left _ _
  have hmB : ModsOK (fun m => m <= BsF n A Z Mx) f :=
    LibAccCertPos.mods_mono _ _ (fun m h => Nat.le_trans h hMxB) f hmx
  have hnB : n <= BsF n A Z Mx + 1 :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left n _) (Nat.le_add_right _ Mx)) (Nat.le_succ _)
  exact Found.Pnp3434.cr_run tab r fac n K A Z R psL f G1 D hf
    (TC D (den R r) (den psL r)) (BsF n A Z Mx) (K + 1 + A) (Z * (A + 1)) (K + 1)
    (cF G1 K A D Z n Mx (den R r) (den psL r)) W hG (Nat.le_refl _) (Nat.le_add_right _ Mx)
    (Nat.le_trans (Nat.le_succ K) hKK) (Nat.le_refl _) (Nat.le_refl _)
    (capB_mono _ _ G1 _ _ _ _ _ _ _ _ _ _ hTp hBsBp (Nat.le_refl _) hSc (Nat.le_add_right _ _) (Nat.le_succ D))
    e2 e1 hnB
    (Found.Pnp3435.rows_ok tab r fac n G1 K A D Z f hf (BsF n A Z Mx) hmB)
    (Found.Pnp3435.row0_ok tab r G1 A h0)
    (Found.Pnp3441.tok_code f n (BsF n A Z Mx) W hnB hf.1 hmB e6)
    (TpF D (den R r) (den psL r)) (BpF n A Z Mx) (MF G1 A D Z n Mx (den R r) P1 (den psL r))
    hKw1 hTp hTp (Nat.le_add_left _ _) hKK (Nat.le_add_left A (K + 1)) hBsBp hSA hSB
    (capB_mono _ _ G1 _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.add_le_add (Nat.le_add_right _ _) (Nat.succ_le_succ (Nat.zero_le A)))
      (Nat.le_trans hKw1 (Nat.le_add_right _ _)) (Nat.le_refl _))
    (capB_mono _ _ G1 _ _ _ _ _ _ _ _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      (Nat.add_le_add_right (Nat.le_add_right _ _) (A + 1))
      (Nat.le_trans hKw1 (Nat.le_add_right _ _)) (Nat.le_refl _))
    (capB_mono _ _ G1 _ _ _ _ _ _ _ _ _ _ hTp (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_right _ _)
      (Nat.le_refl _) (Nat.le_succ D))
    h8 e3 (Nat.le_trans (wB_mono _ _ (Nat.le_trans hBsBp hBpM)) e4) e4 e5 hR hps htab
    (Nat.le_trans (Nat.le_of_eq Found.Pnp2999.nil_len) h2)
    hRM hDM hmM (Nat.le_trans hSA hBpM) (Nat.le_trans hSB hBpM) hGM hTCM
    (fun y hy => Nat.le_trans (hP1 y hy) hP1M) bl toks ht hrt
    (Nat.le_trans (Nat.le_of_eq Found.Pnp2999.nil_len) h2)

end Found.Pnp3443

#print axioms Found.Pnp3443.wB_mono
#print axioms Found.Pnp3443.sB_mono
#print axioms Found.Pnp3443.capB_mono
#print axioms Found.Pnp3443.cr_runP
