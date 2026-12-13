/-
  T330 piece 1416. found/Pnp1416 -- the source start from the skeleton table (route (a)-2, step
  (viii), PNP_MAP note 91 progress 80): with the skeleton decoded from the tape table (H = skH s K
  (tbT ...), Pnp1415), when segment d of register r < K has the last toucher w' and the checker reads
  the cell of w' and r (the chunks low', hi' at cPos psK w' r), the segment start of the source is the
  segment start of binV low' + 2^|low'| binV hi' (hst_tb, from hst_of of Pnp1384 and tbT_H); this is
  the hypothesis hst0 / hst1 of fldZ_win (Pnp1410), with |low'| = s).

  hst_tb.
    * hst_tb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1415

namespace Found.Pnp1416

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1289 (rdL)
open Found.Pnp1320 (srcV srcK)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (cPos tbT tbT_H)

theorem hst_tb (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh L K sz w r d w' : Nat) (hr : r < K)
    (hs : srcV sz (skH s K (tbT xs k psK s wh L)) w r d = some w') :
    srcK sz (skH s K (tbT xs k psK s wh L)) w r d =
      segI sz (binV (rdL xs k (cPos psK w' r) s []) +
        pw 2 (rdL xs k (cPos psK w' r) s []).length * binV (rdL xs k (cPos psK w' r + s) wh [])) * sz := by
  have t := tbT_H xs k psK s wh L K w' r hr
  rw [<- t.1]
  exact Found.Pnp1384.hst_of sz _ w r d w' _ _ hs (Found.Pnp1387.pair_eta _).symm

end Found.Pnp1416

#print axioms Found.Pnp1416.hst_tb
