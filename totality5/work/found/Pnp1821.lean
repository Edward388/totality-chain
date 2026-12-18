/-
  T330 piece 1821. found/Pnp1821 -- a claim slot reads the high chunk of the claimed node (route (a)-2,
  PNP_MAP note 91 progress 478, completeness step H9d1e24-1): when the claim pointer C i of register i
  is the claim cell pointer ps (2 i + e) of the claim check (Cof, Pnp1471), a checked claim cell is the
  honest cell clmB V (lastB p n) (clm_cell, Pnp1816), its fixC decoding is sdec V (lastB p n)
  (fixC_sdec, Pnp1709) and, the claimed node cn (lastB p n) being below 2^V, the decoded key has value
  cn (lastB p n) (binV_sdec). Reading the high start slot of register i through that key then gives the
  honest high chunk skHi of the true window start at the claimed node (slot_cells, Pnp1820). This is
  the triple (F, fixC F = some s, h) that HR of honI_item3 (Pnp1712) asks for at each of the two claims.

  clm_slot.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1816
import found.Pnp1820
import found.Pnp1709

namespace Found.Pnp1821

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1471 (Cof)
open Found.Pnp1286 (LCk)
open Found.Pnp1357 (fixC)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skHi)
open Found.Pnp1709 (sdec cn)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)

theorem clm_slot (xs : List (List Bool)) (k W V : Nat) (ps : Nat -> List Bool) (Cl Hh : Nat -> List Bool)
    (j i e : Nat) (p : Nat -> Bool) (n : Nat)
    (hC : Cl i = ps (2 * i + e))
    (hf : Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (ps (2 * i + e)) (bitsW W j))) (V + 1) [])) = true)
    (hl : forall w', LCk p n (Cof xs k W (V + 1) ps j i e).1 (Cof xs k W (V + 1) ps j i e).2 w')
    (hcn : cn (Found.Pnp692.lastB p n) < pw 2 V)
    (psK : Nat -> List Bool) (s Wc K Lp B : Nat)
    (mw : Nat) (xw : List (List Bool)) (pg : List IIns) (b : Nat) (c : Cfg) (hi : i < K)
    (hK : psK i = bin Lp (i * B)) (hHh : Hh i = bin Lp (i * B + s)) (hfit : i * B + s + Wc < p2 Lp)
    (h1 : 1 <= pw 2 s)
    (hB : beta mw xw pg b (pw 2 s) c i (cn (Found.Pnp692.lastB p n)) < pw 2 (s + Wc))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s Wc Wc) (cn (Found.Pnp692.lastB p n)) =
      Found.Pnp1254.skT mw xw pg b (pw 2 s) c K (cn (Found.Pnp692.lastB p n))) :
    rdL xs k (binV (rA (Cl i) (bitsW W j))) (V + 1) [] = clmB V (Found.Pnp692.lastB p n) /\
      fixC (clmB V (Found.Pnp692.lastB p n)) = some (sdec V (Found.Pnp692.lastB p n)) /\
      rdL xs k (binV (rA (Hh i) (sdec V (Found.Pnp692.lastB p n)))) Wc [] =
        skHi s Wc (beta mw xw pg b (pw 2 s) c i (cn (Found.Pnp692.lastB p n))) := by
  refine ⟨?_, Found.Pnp1709.fixC_sdec V _, ?_⟩
  · rw [hC]; exact Found.Pnp1816.clm_cell xs k W V ps j i e p n hf hl
  · rw [hHh]
    exact (Found.Pnp1820.slot_cells xs k psK s Wc K Lp B mw xw pg b c (cn (Found.Pnp692.lastB p n)) i
      (sdec V (Found.Pnp692.lastB p n)) hi hK hfit (Found.Pnp1709.binV_sdec V _ hcn) h1 hB hH).2.1

end Found.Pnp1821

#print axioms Found.Pnp1821.clm_slot
