/-
  T330 generated piece Sn3563 (gen_seedless.py from found/Nc3563, seedless count of Pnp3613/Pnp3614). found/Sn3563 -- H67 route (i), step 8f-5b-4k: the final phase computes the final query of the gap argument.
  Starting from a round state whose pair list is pairsOf f ps and whose current point is zs k, the prep map hPf of
  Pnp3562, the string scan hFs of Pnp3557 over the table bits srcF k f, and the final query map fq of Pnp3559 give
  the honest PrefL input pIn n L (Qps f (ps ++ [firstD f (toV L u) d (allBits k)])) [] L of the gap argument
  (Pnp2810), where u = srch (Pq n L f ps) L [] is the prefix search result and d is any point of length k (end_query).
    * end_state, end_query.
  CIC dependence: none.
-/
import found.Sl3562
import found.Sn3455
import found.Sl3440
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3563
set_option autoImplicit false
open Found.Pnp8 (allBits)
open Found.Pnp3366 (foldS)
open Found.Sl3436 (stT)
open Found.Pnp3379 (cSP)
open Found.Pnp3555 (scF resP resB)
open Found.Sl3558 (encSt)
open Found.Sl3559 (qF fq)
open Found.Sl3562 (hPf hPf_gap)

/-- **the end state of the final phase.** -/
theorem end_state (dd : List Bool) (b : Bool) (c : Nat) (by_ it t : List Bool) (n L l hh : Nat) (f : List Bool -> Bool)
    (ps : List (List Bool)) :
    foldS (Found.Sl3557.hFs dd) (hPf (b :: stT c by_ (Found.Pnp625.zs dd.length) (cSP n L l hh (Found.Pnp2673.pairsOf f ps)) it t))
        (Found.Sn3455.srcF dd.length f) =
      encSt (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])
        (qF n L (Found.Pnp2673.pairsOf f ps).length (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ps)))
        (scF (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) dd (false, [], false, false)
          (Found.Pnp2632.pairsOf f (allBits dd.length)),
         (Found.Sl3556.foldY (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) dd
           Found.Pnp3384.nxR ((false, [], false, false), Found.Pnp2269.nthL (allBits dd.length) 0)
           ((allBits dd.length).map f)).2) := by
  rw [hPf_gap, <- Found.Sl3440.nth0_zs]
  exact Found.Sl3558.scan_res dd L _ _ (by rw [Found.Pnp2759.srch_len]; exact Nat.zero_add L) f dd.length [] false false

/-- **the final query is the gap argument's.** -/
theorem end_query (dd : List Bool) (b : Bool) (c : Nat) (by_ it t : List Bool) (n L l hh : Nat) (f : List Bool -> Bool)
    (ps : List (List Bool)) :
    fq dd (false :: foldS (Found.Sl3557.hFs dd)
        (hPf (b :: stT c by_ (Found.Pnp625.zs dd.length) (cSP n L l hh (Found.Pnp2673.pairsOf f ps)) it t))
        (Found.Sn3455.srcF dd.length f)) =
      Found.Pnp2761.pIn n L (Found.Pnp2762.Qps f (ps ++ [Found.Pnp2640.firstD f
        (Found.Pnp2665.toV L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L [])) dd (allBits dd.length)])) [] L := by
  rw [end_state, Found.Sl3559.fq_qps dd _ n L f ps _
    (Found.Sl3558.scan_bit dd L (Found.Pnp2759.srch (Found.Pnp2762.Pq n L f ps) L []) f [] false false)]
  rw [Found.Sl3558.scan_first]

end Found.Sn3563

#print axioms Found.Sn3563.end_state
#print axioms Found.Sn3563.end_query
