/-
  T330 piece 1874. found/Pnp1874 -- the claim and record conjuncts of the table fact from the goal check
  (route (a)-2, PNP_MAP note 91 progress 534, completeness step H9d1e25-8o): the goal check of block v
  (goal_tvS, Pnp1548) has its node field Q of value v, the claim cells of both slots of every register
  r < T decoding (hfix), and the record answer allA over T records true (hacc), whose record i ends with
  okRC at the node field (accR, Pnp1431; allA_at, Pnp1433). With the node field equal to the node bits
  (fN_bits, Pnp1872), these give the two claim-cell conjuncts and the okRC conjunct of TF v (Pnp1870)
  (clm_goal).

  optB_some, clm_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1872
import found.Pnp1433
import found.Pnp1516

namespace Found.Pnp1874

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (optB okRC)

theorem optB_some (o : Option (List Bool)) (h : Exists fun f => o = some f) : optB o = true := by
  obtain ⟨f, e⟩ := h
  rw [e]; rfl

theorem clm_goal (xs : List (List Bool)) (k s W Q v T : Nat) (P : Nat)
    (Wps C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool)
    (hj : binV (fN xs k Q W 0) = v)
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q W 0))) W []) = some f)
    (hacc : Found.Pnp1431.allA xs k s W (fN xs k Q W 0) P C0 C1 Ps K0 P1 P2 Hh T = true) :
    (forall i, i < T -> optB (fixC (rdL xs k (binV (rA (Wps (2 * i + 0)) (bitsW W v))) W [])) = true) /\
    (forall i, i < T -> optB (fixC (rdL xs k (binV (rA (Wps (2 * i + 1)) (bitsW W v))) W [])) = true) /\
    (forall i, i < T -> okRC xs k W (C0 i) (C1 i) (Ps i) (bitsW W v) = true) := by
  have bw := Found.Pnp1872.fN_bits xs k Q W v hj
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [<- bw]; exact optB_some _ (hfix i hi 0 (Nat.zero_lt_succ 1))
  · rw [<- bw]; exact optB_some _ (hfix i hi 1 (Nat.lt_succ_self 1))
  · rw [<- bw]
    exact Found.Pnp1516.andT_r _ _ (Found.Pnp1433.allA_at xs k s W (fN xs k Q W 0) P C0 C1 Ps K0 P1 P2 Hh T hacc i hi)

end Found.Pnp1874

#print axioms Found.Pnp1874.optB_some
#print axioms Found.Pnp1874.clm_goal
