/-
  T330 piece 3321. found/Pnp3321 -- H67 route (i), MagU piece U3c-6c-2: the goodness test with varying-width seeds
  reads off the round bound. On an input z whose table has length pow2 (mz z), whose seed list seedsB (Pnp3314) has
  at least Kz z + 1 entries and selects the round seeds g m with long enough words, and whose round count jl is
  positive, gZB (Pnp3318) is true exactly when the points chosen by the loop leave at most one consistent code
  (gZB_iff). The proof writes the loop start of the layout zI (hst_zI, Pnp3265) and applies good_allBits (Pnp3299).
    * gZB_iff.
  CIC dependence: none.
-/
import found.Pnp3318
import found.Pnp3299
namespace Found.Pnp3321
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits)
open Found.Pnp614 (cList)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)

theorem gZB_iff (g : Nat -> List (List Bool)) (c : Nat) (jl : List Bool -> Nat) (Az Adz wz wdz az Kz : List Bool -> Nat)
    (sf Tz : List Bool -> List Bool) (nz Lz lz hz : List Bool -> Nat) (rz : List Bool -> List Bool) (mz : List Bool -> Nat)
    (z : List Bool) (hT : pow2 (mz z) = (Tz z).length)
    (hMg : Kz z + 1 <= (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []).length)
    (hsel : forall i, i < Kz z + 1 -> Found.Pnp3160.selS (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) i = cList (fun x => x) (g i))
    (hgl : forall i, i < Kz z + 1 -> forall w, List.Mem w (g i) -> i * (lz z * Lz z + 1) <= w.length)
    (hj : 0 < jl (Found.Pnp3265.zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z)))) :
    Exists fun d => Exists fun pts' => allBits (mz z) = d :: pts' /\
      (Found.Pnp3318.gZB jl Az Adz wz wdz az Kz sf Tz nz Lz lz hz rz mz z = true <->
        Found.Pnp2641.Ec (fun q => Found.Pnp3127.nthD (Tz z) (Found.Owf295.val q)) (Found.Pnp2665.RW (nz z) (Lz z) (Lz z))
          (iterP (fun ps => amin (Found.Pnp2685.ctrH (nz z) (Lz z) (lz z) (Kz z + 1) c (hz z)
            (fun q => Found.Pnp3127.nthD (Tz z) (Found.Owf295.val q)) g ps) d (allBits (mz z))) (jl (Found.Pnp3265.zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z)))) []) <= 1) := by
  have e0 := Found.Pnp3265.hst_zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))
  show Exists fun d => Exists fun pts' => allBits (mz z) = d :: pts' /\
      (Found.Pnp3263.goodT (Found.Pnp3291.gInF (Found.Pnp3294.lastQ
        (Found.Owf215.iterL (Found.Pnp3067.stepR (Found.Pnp3105.Fr2 Found.Pnp3166.QF (Found.Pnp3108.ptL (P := .list .bool) (fun z => z))))
          (jl (Found.Pnp3265.zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z)))) (Found.Pnp3265.x0Z (Found.Pnp3265.zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))))))) = true <-> _)
  rw [e0]
  cases hJ : jl (Found.Pnp3265.zI (Kz z + 1) (Tz z) (nz z) (Lz z) (lz z) (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (allBits (mz z))) with
  | zero => rw [hJ] at hj; exact absurd hj (Nat.lt_irrefl 0)
  | succ j =>
    obtain ⟨d, pts', e, _, hiff⟩ := Found.Pnp3299.good_allBits g (nz z) (Lz z) (lz z) (Kz z + 1) c (hz z) (Found.Pnp3314.seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Kz z + 1) (sf z) []) (rz z) (Tz z)
      (mz z) hT hMg hsel hgl j
    exact ⟨d, pts', e, hiff⟩

end Found.Pnp3321

#print axioms Found.Pnp3321.gZB_iff
