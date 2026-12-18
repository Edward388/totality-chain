/-
  T330 piece 1801. found/Pnp1801 -- a claim cell with the flag on names the true last contact (route
  (a)-2, PNP_MAP note 91 progress 457, completeness step H9d1e10): the claims Cof (Pnp1471) are the
  claim cells decoded as (flag, node) (decC, Pnp1466). When the claim cell of register slot 2 r + e at
  node j is true :: l, the claim is (true, binV l) (cof_on); when the claim passes the last contact
  check LCk for every w' (the hypothesis hall of the soundness frame), the last block before n whose
  predicate p holds is binV l (clm_last, through lck_iff of Pnp1286). With the flag off the claim says
  that no such block exists (clm_none).

  cof_on, cof_off, clm_last, clm_none.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1471
import found.Pnp1286

namespace Found.Pnp1801

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1471 (Cof)
open Found.Pnp1286 (LCk lck_iff)

theorem cof_on (xs : List (List Bool)) (k W Wc : Nat) (ps : Nat -> List Bool) (j r e : Nat) (l : List Bool)
    (h : rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) Wc [] = true :: l) :
    Cof xs k W Wc ps j r e = (true, binV l) := by
  show Found.Pnp1466.decC (rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) Wc []) = _
  rw [h]; rfl

theorem cof_off (xs : List (List Bool)) (k W Wc : Nat) (ps : Nat -> List Bool) (j r e : Nat) (l : List Bool)
    (h : rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) Wc [] = false :: l) :
    (Cof xs k W Wc ps j r e).1 = false := by
  show (Found.Pnp1466.decC (rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) Wc [])).1 = _
  rw [h]; rfl

theorem clm_last (xs : List (List Bool)) (k W Wc : Nat) (ps : Nat -> List Bool) (j r e : Nat) (l : List Bool)
    (p : Nat -> Bool) (n : Nat)
    (h : rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) Wc [] = true :: l)
    (hl : forall w', LCk p n (Cof xs k W Wc ps j r e).1 (Cof xs k W Wc ps j r e).2 w') :
    Found.Pnp692.lastB p n = some (binV l) := by
  rw [cof_on xs k W Wc ps j r e l h] at hl
  exact (lck_iff p n true (binV l)).mp hl

theorem clm_none (xs : List (List Bool)) (k W Wc : Nat) (ps : Nat -> List Bool) (j r e : Nat) (l : List Bool)
    (p : Nat -> Bool) (n : Nat)
    (h : rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) Wc [] = false :: l)
    (hl : forall w', LCk p n (Cof xs k W Wc ps j r e).1 (Cof xs k W Wc ps j r e).2 w') :
    Found.Pnp692.lastB p n = none := by
  have e1 := cof_off xs k W Wc ps j r e l h
  have q := (lck_iff p n (Cof xs k W Wc ps j r e).1 (Cof xs k W Wc ps j r e).2).mp hl
  rw [e1] at q
  exact q

end Found.Pnp1801

#print axioms Found.Pnp1801.cof_on
#print axioms Found.Pnp1801.cof_off
#print axioms Found.Pnp1801.clm_last
#print axioms Found.Pnp1801.clm_none
