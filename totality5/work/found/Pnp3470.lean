/-
  T330 piece 3470. found/Pnp3470 -- chain 3, step 18t-11h-20x(c5d-5d-2): the slot-list bound at one size s.
  Replace every parameter of vb_toSlotsQ (Pnp3466) by one size bound s >= 6: the number of variables n, the fan-in K,
  the certificate length A, the depth D, the size Z, the modulus bound Mx, the round count R, the period list length,
  the period bound P1, the gate bound G1, the token and code lengths of the formula and the table code length. With
  Mb = s and M = Mu s = s + (s + s (s + 1)) every condition of vb_toSlotsQ holds at the single value W = Wsl s, by the
  monotonicity of Pnp3468 and vb_mono (Pnp3248) for the input terms (vb_toSlotsU). Wsl is a fixed polynomial in s.
    * len_repN, Mu, WbU, PMu, TWu, Wsl, wb_le, s_le, six_le, sb_le, pm_le, tw_le, mu_le, vb_toSlotsU.
  CIC dependence: none.
-/
import found.Pnp3468
import found.Pnp3248
namespace Found.Pnp3470
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3338 (litL facL toSlotsT)
open Found.Pnp3398 (QA)
open Found.Pnp3443 (WbF cF MF BsF)
open Found.Pnp3450 (SB)
open Found.Pnp3464 (siB)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)

variable {G : List Ty}

theorem len_repN : forall s : Nat, (List.replicate s (0 : Nat)).length = s
  | 0 => rfl
  | s + 1 => congrArg Nat.succ (len_repN s)

def Mu (s : Nat) : Nat := s + (s + s * (s + 1))

def WbU (s : Nat) : Nat :=
  WbF s (cF s s s s s s s s (List.replicate s 0)) (MF s s s s s s s s (List.replicate s 0)) (BsF s s s s) (s * (s + 1))

def PMu (s : Nat) : Nat := (6 * Mu s + 2) + (6 * Mu s + 2) + 2 + 8

def TWu (s : Nat) : Nat := (s + s * (s + 1)) * (2 * siB ((s + 1) * s + s + 1) s (Mu s) s + 2) + 2

/-- **the value bound of the slot list at size s.** -/
def Wsl (s : Nat) : Nat := WbU s + (s + ((6 * s + 2) + (SB s s + (PMu s + (TWu s + 14)))))

theorem wb_le (s : Nat) : WbU s <= Wsl s := Nat.le_add_right (WbU s) _

theorem s_le (s : Nat) : s <= Wsl s :=
  Nat.le_trans (Nat.le_add_right s ((6 * s + 2) + (SB s s + (PMu s + (TWu s + 14))))) (Nat.le_add_left _ (WbU s))

theorem six_le (s : Nat) : 6 * s + 2 <= Wsl s :=
  Nat.le_trans (Nat.le_add_right (6 * s + 2) (SB s s + (PMu s + (TWu s + 14))))
    (Nat.le_trans (Nat.le_add_left _ s) (Nat.le_add_left _ (WbU s)))

theorem sb_le (s : Nat) : SB s s <= Wsl s :=
  Nat.le_trans (Nat.le_add_right (SB s s) (PMu s + (TWu s + 14)))
    (Nat.le_trans (Nat.le_add_left _ (6 * s + 2)) (Nat.le_trans (Nat.le_add_left _ s) (Nat.le_add_left _ (WbU s))))

theorem pm_le (s : Nat) : PMu s <= Wsl s :=
  Nat.le_trans (Nat.le_add_right (PMu s) (TWu s + 14))
    (Nat.le_trans (Nat.le_add_left _ (SB s s)) (Nat.le_trans (Nat.le_add_left _ (6 * s + 2)) (Nat.le_trans (Nat.le_add_left _ s) (Nat.le_add_left _ (WbU s)))))

theorem tw_le (s : Nat) : TWu s <= Wsl s :=
  Nat.le_trans (Nat.le_add_right (TWu s) 14) (Nat.le_trans (Nat.le_add_left _ (PMu s))
    (Nat.le_trans (Nat.le_add_left _ (SB s s)) (Nat.le_trans (Nat.le_add_left _ (6 * s + 2)) (Nat.le_trans (Nat.le_add_left _ s) (Nat.le_add_left _ (WbU s))))))

theorem mu_le (s : Nat) : 6 * Mu s + 2 <= Wsl s := by
  have h : 6 * Mu s + 2 <= PMu s :=
    Nat.le_trans (Nat.le_add_right (6 * Mu s + 2) (6 * Mu s + 2))
      (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ 8))
  exact Nat.le_trans h (pm_le s)

/-- **the slot-list term is bounded by Wsl s when every parameter is at most s.** -/
theorem vb_toSlotsU (r : Env G) (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (n K A Z : Nat) (R : Tm G .nat)
    (psL : Tm G (.list .nat)) (f : AF) (G1 D : Nat)
    (hf : QA (litL (G := G) (facL fac 0 (Mt + 1))) r fac n G1 K A D Z f) (hG : 3 <= G1)
    (Mx : Nat) (hmx : ModsOK (fun m => m <= Mx) f) (hmt : ModsOK (fun m => m <= Mt) f)
    (P1 : Nat) (hP1 : forall y : Nat, List.Mem y (den psL r) -> y <= P1) (hfac0 : fac 0 = [])
    (bits : Tm G (.list .bool)) (hb : den bits r = encA f []) (nt : Tm G .nat) (hn : den nt r = n)
    (Rv : Nat) (hRv : den R r = Rv) (ps : List Nat) (hpsv : den psL r = ps)
    (s : Nat) (hs6 : 6 <= s) (hns : n <= s) (hKs : K <= s) (hAs : A <= s) (hDs : D <= s) (hZs : Z <= s)
    (hMxs : Mx <= s) (hRs : Rv <= s) (hpl : ps.length <= s) (hP1s : P1 <= s) (hG1s : G1 <= s)
    (htk : (tkA f []).length <= s) (henc : (encA f []).length <= s)
    (htcs : (cV (vc (.list (.list (.prod .nat .nat))) (facL fac 0 (Mt + 1)))).length <= s)
    (hR : VB s R r) (hps : VB s psL r) (hbv : VB s bits r) (hnt : VB s nt r) :
    VB (Wsl s) (toSlotsT nt R psL fac Mt bits) r := by
  have hsW : s <= Wsl s := s_le s
  have h6W : 6 * s + 2 <= Wsl s := six_le s
  have h38 : 6 * 6 + 2 <= 6 * s + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hs6) 2
  have h8 : 8 <= Wsl s := Nat.le_trans (Nat.le_trans (Nat.le_add_left 8 30) h38) h6W
  have h14 : 14 <= Wsl s := Nat.le_trans (Nat.le_trans (Nat.le_add_left 14 24) h38) h6W
  have hZA : Z * (A + 1) <= s * (s + 1) := Nat.mul_le_mul hZs (Nat.add_le_add_right hAs 1)
  have hpl' : ps.length <= (List.replicate s (0 : Nat)).length := by rw [len_repN]; exact hpl
  have hWb : WbF (tkA f []).length (cF G1 K A D Z n Mx (den R r) (den psL r))
      (MF G1 A D Z n Mx (den R r) P1 (den psL r)) (BsF n A Z Mx) (Z * (A + 1)) <= Wsl s := by
    rw [hRv, hpsv]
    have hw0 : WbF (tkA f []).length (cF G1 K A D Z n Mx Rv ps) (MF G1 A D Z n Mx Rv P1 ps) (BsF n A Z Mx) (Z * (A + 1)) <= WbU s :=
      Found.Pnp3468.WbF_mono _ _ _ _ _ _ _ _ _ _ htk
      (Found.Pnp3468.cF_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG1s hKs hAs hDs hZs hns hMxs hRs hpl')
      (Found.Pnp3468.MF_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG1s hAs hDs hZs hns hMxs hRs hP1s hpl')
      (Found.Pnp3468.BsF_mono _ _ _ _ _ _ _ _ hns hAs hZs hMxs) hZA
    exact Nat.le_trans hw0 (wb_le s)
  have hnM : n + (n + Z * (A + 1)) <= Mu s := Nat.add_le_add hns (Nat.add_le_add hns hZA)
  have hM : 6 * Mu s + 2 <= Wsl s := mu_le s
  have hTW : (n + Z * (A + 1)) * (2 * siB ((Rv + 1) * D + ps.length + 1) G1 (n + (n + Z * (A + 1))) K + 2) + 2 <= Wsl s := by
    refine Nat.le_trans ?_ (tw_le s)
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add hns hZA) (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Found.Pnp3468.siB_mono4 _ _ _ _ _ _ _ _
        (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hRs 1) hDs) hpl) 1)
        hG1s hnM hKs)) 2)) 2
  exact Found.Pnp3466.vb_toSlotsQ r fac Mt n K A Z R psL f G1 D hf hG Mx hmx hmt P1 hP1 hfac0 (Wsl s) hWb
    (Found.Pnp3248.vb_mono s _ hsW R r hR) (Found.Pnp3248.vb_mono s _ hsW psL r hps) (Nat.le_trans htcs hsW)
    bits hb (Found.Pnp3248.vb_mono s _ hsW bits r hbv) s h8 h14 h6W hs6 henc
    (Nat.le_trans (Found.Pnp3468.SB_mono2 s s _ s (Nat.le_refl s) henc) (sb_le s))
    nt (Found.Pnp3248.vb_mono s _ hsW nt r hnt) hn Rv hRv ps hpsv (Mu s) hM (pm_le s) hnM hTW

end Found.Pnp3470

#print axioms Found.Pnp3470.len_repN
#print axioms Found.Pnp3470.wb_le
#print axioms Found.Pnp3470.s_le
#print axioms Found.Pnp3470.six_le
#print axioms Found.Pnp3470.sb_le
#print axioms Found.Pnp3470.pm_le
#print axioms Found.Pnp3470.tw_le
#print axioms Found.Pnp3470.mu_le
#print axioms Found.Pnp3470.vb_toSlotsU
