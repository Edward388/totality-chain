/-
  T330 piece 1829. found/Pnp1829 -- the claim cell checks of honI_tabV from the checker answer (route
  (a)-2, PNP_MAP note 91 progress 486, completeness step H9d1e25-5a): the soundness step has the record
  answer allA ... T = true (Pnp1431) and fixC witnesses for both claim cells of every register (hfix,
  Pnp1528). The record answer passes every record i < T (allA_at, Pnp1433), and a passed record has its
  read check okRC (ok_of_allA, the second half of accR). A fixC witness makes optB of the fixC read true
  (opt_of_fix). These are the hypotheses hok and hf0, hf1 of honI_tabV (Pnp1828).

  ok_of_allA, opt_of_fix.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1433
import found.Pnp1359

namespace Found.Pnp1829

set_option autoImplicit false

open Found.Pnp1431 (allA accR)
open Found.Pnp1359 (okRC optB)
open Found.Pnp1357 (fixC)

theorem ok_of_allA (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat)
    (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) (T : Nat)
    (h : allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T = true) :
    forall i, i < T -> okRC xs k W (C0 i) (C1 i) (Ps i) jv = true :=
  fun i hi => Found.Pnp1431.and_r _ _ (Found.Pnp1433.allA_at xs k s W jv P C0 C1 Ps K0 P1 P2 Hh T h i hi)

theorem opt_of_fix (x : List Bool) (h : Exists fun f => fixC x = some f) : optB (fixC x) = true := by
  cases h with
  | intro f hf => rw [hf]; rfl

end Found.Pnp1829

#print axioms Found.Pnp1829.ok_of_allA
#print axioms Found.Pnp1829.opt_of_fix
