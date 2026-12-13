/-
  T330 piece 1471. found/Pnp1471 -- the claims read off the witness (route (a)-2, PNP_MAP note 91
  progress 105, (vi)): Cof j r e is the decC of the claim table entry of block j at slot 2 r + e,
  addressed by the fixed-width bits bitsW W j. For a block number field jv of width W the address
  bits are jv itself (bitsW_binV of Pnp1469), so item_covw of Pnp1468 applies with C = Cof and
  m = 2 kc: covw_cof.

  Cof, slot_lt, covw_cof.
    * Cof; slot_lt, covw_cof.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1469

namespace Found.Pnp1471

open Found.Pnp774 (binV)
open Found.Pnp1279 (CovW)
open Found.Pnp1287 (prP)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1466 (jAny wOf decC)
open Found.Pnp1468 (item_covw)
open Found.Pnp1469 (bitsW_binV)

/-- The claims read off the claim table of the witness. -/
def Cof (xs : List (List Bool)) (k W Wc : Nat) (ps : Nat -> List Bool) (j r e : Nat) : Prod Bool Nat :=
  decC (rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) Wc [])

theorem slot_lt (kc r e : Nat) (hr : r < kc) (he : e < 2) : 2 * r + e < 2 * kc := by
  have a : 2 * r + e < 2 * r + 2 := Nat.add_lt_add_left he (2 * r)
  have b : 2 * r + 2 = 2 * (r + 1) := rfl
  exact Nat.lt_of_lt_of_le a (b ▸ Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hr))

theorem covw_cof {α : Type} (xs : List (List Bool)) (k W rI Wc nJ cnt T Q0 : Nat) (pj qs : List Bool)
    (ps : Nat -> List Bool) (jv : List Bool) (val : Nat -> α) (kc : Nat)
    (hok : ItemOK xs k W rI Wc nJ cnt (2 * kc) pj qs ps jv) (hW : W + rI = itemL W T) (hq : binV qs = Q0 + 1 * W)
    (hl : jv.length = W) :
    CovW (prP kc (Cof xs k W Wc ps)) (jAny xs k (binV pj) W nJ)
      (wOf (fun i => binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0)) val cnt) (binV jv) :=
  item_covw xs k W rI Wc nJ cnt (2 * kc) T Q0 pj qs ps jv val kc (Cof xs k W Wc ps) (fun r e => 2 * r + e) hok hW hq
    (fun r e hr he => slot_lt kc r e hr he)
    (fun r e => by show decC (rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W (binV jv)))) Wc []) = _; rw [← hl, bitsW_binV])

end Found.Pnp1471

#print axioms Found.Pnp1471.slot_lt
#print axioms Found.Pnp1471.covw_cof
