/-
  T330 piece 3452. found/Pnp3452 -- chain 3, step 18t-11h-20x(c5d-3): the value bound of the slot compiler term.
  The default value of the compiler term has code 14 (vb_dflt). Putting together the token run with fixed parameters
  (cr_runP, Pnp3443), the constant certificate table (vb_litL, row0_fac, Pnp3445) and the tokenizer (vb_revToks,
  Pnp3451): for a formula f with bit code bits, QA for the table, moduli at most Mx, fac 0 = [], ps entries at most
  P1, the table code at most W, at most B bits with B <= Mb, 6 <= Mb, SB Mb B <= W, 6 Mb + 2 <= W, 14 <= W and
  WbF <= W, the compiler term crT has value bound W (vb_crT).
    * vb_dflt, vb_crT.
  CIC dependence: none.
-/
import found.Pnp3451
import found.Pnp3165
namespace Found.Pnp3452
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (revT)
open Found.Pnp3001 (VB)
open Found.Pnp3023 (tkA)
open Found.Pnp3031 (toksT den_toks)
open Found.Pnp3336 (crTy)
open Found.Pnp3338 (litL facL crT)
open Found.Pnp3398 (QA)
open Found.Pnp3443 (WbF cF MF BsF)
open Found.Pnp3450 (SB)
open Found.Pnp815 (AF)
open Found.Pnp821 (encA)
open LibAccPrimeList (ModsOK)

variable {G : List Ty}

theorem vb_dflt (W : Nat) (h : 14 <= W) (r : Env G) : VB W ((Tm.pair .nil (Tm.pair .nil .zero) : Tm G crTy)) r :=
  ⟨Nat.le_trans (Nat.le_of_eq rfl) h, Nat.le_trans (Nat.le_add_left 2 12) h,
    Nat.le_trans (Nat.le_add_left 8 6) h, Nat.le_trans (Nat.le_add_left 2 12) h, Nat.le_trans (Nat.le_add_left 2 12) h⟩

/-- **the value bound of the slot compiler term.** -/
theorem vb_crT (r : Env G) (fac : Nat -> List (Nat × Nat)) (Mt : Nat) (n K A Z : Nat) (R : Tm G .nat)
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
    (hlen : (den (revT bits) r).length <= B) :
    VB W (crT R psL fac Mt bits) r :=
  Found.Pnp3165.vb_hd W _ _ r (vb_dflt W h14 r)
    (Found.Pnp3443.cr_runP _ r fac n K A Z R psL f G1 D hf hG Mx hmx P1 hP1
      ((Found.Pnp3445.row0_fac fac Mt r).trans hfac0) W hWb hR hps (Found.Pnp3445.vb_litL W r _ htc)
      (toksT bits) (den_toks bits r f hb) (Found.Pnp3451.vb_revToks W Mb B h8 hMb h6 hBM hSB bits r hbv hlen))

end Found.Pnp3452

#print axioms Found.Pnp3452.vb_dflt
#print axioms Found.Pnp3452.vb_crT
