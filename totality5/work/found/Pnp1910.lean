/-
  T330 piece 1910. found/Pnp1910 -- the block data agree with the fixed data up to the block (route
  (a)-2, PNP_MAP note 91 progress 579, completeness step H9d1e25-10f): the checker of goal block jj on
  its honest string xs uses the claimed predecessors prP of its claims, the local rule F2 on xs with
  the table skeleton of xs, the goal list and the table values of xs. The induction frame uses the
  predecessors prH of the table skeleton of the y copy xsY, F2 on the witness-free list xs0 with that
  skeleton, and the goal list and table values of xsY. When xs and xsY agree below Y, the table cells
  of the nodes up to jj + 1, the table pointers and the goal list lie below Y, and xs and xs0 agree on
  the strings the program reads, the two sets of data agree at every node u <= jj (agn_blk, AgN of
  Pnp1909): predecessors by prP_eq (Pnp1287), prH_congr (Pnp1752) and skH_agr (Pnp1902); the rule by
  F2_xs (Pnp1906) and F2_congrH (Pnp1905); the goal list by jAny_agrF (Pnp1901); the table values by
  tv_agr (Pnp1880) and skH_agr.

  agn_blk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1909
import found.Pnp1901
import found.Pnp1902
import found.Pnp1905
import found.Pnp1906

namespace Found.Pnp1910

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT cPos)
open Found.Pnp1466 (jAny)
open Found.Pnp1471 (Cof)
open Found.Pnp1287 (prP)
open Found.Pnp741 (prH)
open Found.Pnp1261 (F2)

theorem agn_blk (xs xsY xs0 : List (List Bool)) (k Y m b s K W : Nat) (Pg : List IIns) (c : Cfg)
    (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (nJ jj : Nat)
    (hA : Found.Pnp1880.AgB xs xsY k Y) (hR : Found.Pnp1860.RdK Pg xs xs0)
    (hall : forall j r e w', r < K -> e < 2 ->
      Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) (skH s K (tbT xs k psK s W W)) r e (j + 1)) (j + 1)
        (Cof xs k W W Wps (j + 1) r e).1 (Cof xs k W W Wps (j + 1) r e).2 w')
    (hT : forall v, v <= jj + 1 -> forall r, r < K -> cPos psK v r + s + W + W <= Y)
    (hP : forall r, r < K -> Found.Pnp1880.Bd Y W (Ps r)) (hps : Found.Pnp1880.Bd Y W ps)
    (hJY : binV pj + nJ * W <= Y) :
    forall u, u <= jj -> Found.Pnp1909.AgN
      (prP K (Cof xs k W W Wps)) (prH (pw 2 s) K (skH s K (tbT xsY k psK s W W)))
      (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s W W))) (F2 m xs0 Pg b (pw 2 s) c K (skH s K (tbT xsY k psK s W W)))
      (jAny xs k (binV pj) W nJ) (jAny xsY k (binV pj) W nJ)
      (Found.Pnp1479.tv xs k W K Ps (Found.Pnp1502.pcTab xs k W ps) (fun u => skH s K (tbT xs k psK s W W) (u + 1)))
      (Found.Pnp1479.tv xsY k W K Ps (Found.Pnp1502.pcTab xsY k W ps) (fun u => skH s K (tbT xsY k psK s W W) (u + 1))) u := by
  intro u hu
  have hsk : forall v, v <= jj + 1 -> skH s K (tbT xs k psK s W W) v = skH s K (tbT xsY k psK s W W) v :=
    fun v hv => Found.Pnp1902.skH_agr xs xsY k Y hA psK s K W W v (hT v hv)
  have hsk' : forall v, v <= u -> skH s K (tbT xs k psK s W W) v = skH s K (tbT xsY k psK s W W) v :=
    fun v hv => hsk v (Nat.le_trans hv (Nat.le_trans hu (Nat.le_succ jj)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Found.Pnp1287.prP_eq (pw 2 s) K (skH s K (tbT xs k psK s W W)) (Cof xs k W W Wps) hall u]
    exact Found.Pnp1752.prH_congr (pw 2 s) K _ _ u hsk'
  · rw [Found.Pnp1901.jAny_agrF xs xsY k Y hA (binV pj) W nJ hJY]
  · rw [Found.Pnp1880.tv_agr xs xsY k Y hA W K Ps ps _ hP hps u]
    show ((Found.Pnp1502.pcTab xsY k W ps u, Found.Pnp743.gLL (Found.Pnp1479.tvF xsY k W Ps u) K),
        skH s K (tbT xs k psK s W W) (u + 1)) =
      ((Found.Pnp1502.pcTab xsY k W ps u, Found.Pnp743.gLL (Found.Pnp1479.tvF xsY k W Ps u) K),
        skH s K (tbT xsY k psK s W W) (u + 1))
    rw [hsk (u + 1) (Nat.succ_le_succ hu)]
  · intro vals
    rw [Found.Pnp1906.F2_xs m xs xs0 Pg b (pw 2 s) c hR K _ u vals]
    exact Found.Pnp1905.F2_congrH m xs0 Pg b (pw 2 s) c K _ _ u vals hsk'

end Found.Pnp1910

#print axioms Found.Pnp1910.agn_blk
