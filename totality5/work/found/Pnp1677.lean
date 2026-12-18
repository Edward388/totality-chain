/-
  T330 piece 1677. found/Pnp1677 -- the record checks of an honest item pass (route (a)-2, PNP_MAP
  note 91 progress 326, completeness step H6i): when the table cells read by record i give the values
  of recs_all (Pnp1676) -- claim cells F0 i, F1 i decoding to sources s0 i, s1 i, the source high chunks
  h0v i, h1v i, the window high chunk hiv i, low part lowv i, length lbv i -- the item fields of record
  i read back as recs at 8 i + j, the three checks hold (RecOk) and the read check okRC passes, then
  allA (Pnp1431) of the first T records is true (allA_of), through wacc_of (Pnp1660), accR_comp and
  allA_comp (Pnp1657).

  acc_of, allA_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1657
import found.Pnp1660
import found.Pnp1676

namespace Found.Pnp1677

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (okRC)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA accR)
open Found.Pnp1653 (nthL)
open Found.Pnp1676 (RecOk)

theorem acc_of (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool)
    (recs : List (List Bool)) (F0 F1 s0 s1 h0v h1v hiv lowv lbv : List Bool) (i : Nat)
    (eC0 : rdL xs k (binV (rA (C0 i) jv)) W [] = F0) (eC1 : rdL xs k (binV (rA (C1 i) jv)) W [] = F1)
    (d0 : fixC F0 = some s0) (d1 : fixC F1 = some s1)
    (eH0 : rdL xs k (binV (rA (Hh i) s0)) W [] = h0v) (eH1 : rdL xs k (binV (rA (Hh i) s1)) W [] = h1v)
    (eP1 : rdL xs k (binV (rA (P1 i) jv)) W [] = hiv) (eK0 : rdL xs k (binV (rA (K0 i) jv)) s [] = lowv)
    (eP2 : rdL xs k (binV (rA (P2 i) jv)) W [] = lbv)
    (R : forall j, j < 8 -> fN xs k (P + 8 * W * i) W j = nthL recs (8 * i + j))
    (ok : RecOk F0 F1 h0v hiv h1v lowv lbv (fun j => nthL recs (8 * i + j)))
    (hr : okRC xs k W (C0 i) (C1 i) (Ps i) jv = true) :
    accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh i = true := by
  have lt : forall j, Nat.ble (j + 1) 8 = true -> j < 8 := fun j e => Nat.le_of_ble_eq_true e
  obtain ⟨a, b, c⟩ := ok
  apply Found.Pnp1657.accR_comp xs k s W jv P C0 C1 Ps K0 P1 P2 Hh i _ hr
  apply Found.Pnp1660.wacc_of xs k s W jv _ (K0 i) (P1 i) (P2 i) (C0 i) (C1 i) (Hh i) s0 s1
    (by rw [eC0]; exact d0) (by rw [eC1]; exact d1)
  · rw [eC0, R 4 (lt 4 rfl), eH0, eP1, eK0, R 0 (lt 0 rfl)]; exact a
  · rw [R 3 (lt 3 rfl), eC1, R 5 (lt 5 rfl), eP1, eH1, eK0, R 2 (lt 2 rfl)]; exact b
  · rw [eK0, R 1 (lt 1 rfl), R 3 (lt 3 rfl), R 6 (lt 6 rfl), R 7 (lt 7 rfl), eP2]; exact c

/-- The record checks of an honest item pass. -/
theorem allA_of (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool)
    (recs : List (List Bool)) (F0 F1 s0 s1 h0v h1v hiv lowv lbv : Nat -> List Bool) (T : Nat)
    (H : forall i, i < T ->
      rdL xs k (binV (rA (C0 i) jv)) W [] = F0 i /\ rdL xs k (binV (rA (C1 i) jv)) W [] = F1 i /\
      fixC (F0 i) = some (s0 i) /\ fixC (F1 i) = some (s1 i) /\
      rdL xs k (binV (rA (Hh i) (s0 i))) W [] = h0v i /\ rdL xs k (binV (rA (Hh i) (s1 i))) W [] = h1v i /\
      rdL xs k (binV (rA (P1 i) jv)) W [] = hiv i /\ rdL xs k (binV (rA (K0 i) jv)) s [] = lowv i /\
      rdL xs k (binV (rA (P2 i) jv)) W [] = lbv i /\
      (forall j, j < 8 -> fN xs k (P + 8 * W * i) W j = nthL recs (8 * i + j)) /\
      RecOk (F0 i) (F1 i) (h0v i) (hiv i) (h1v i) (lowv i) (lbv i) (fun j => nthL recs (8 * i + j)) /\
      okRC xs k W (C0 i) (C1 i) (Ps i) jv = true) :
    allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T = true :=
  Found.Pnp1657.allA_comp xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T (fun i hi => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := H i hi
    exact acc_of xs k s W jv P C0 C1 Ps K0 P1 P2 Hh recs _ _ _ _ _ _ _ _ _ i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)

end Found.Pnp1677

#print axioms Found.Pnp1677.acc_of
#print axioms Found.Pnp1677.allA_of
