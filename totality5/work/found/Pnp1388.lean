/-
  T330 piece 1388. found/Pnp1388 -- the honest skeleton is its own decoded table (route (a)-2, step
  (viii), PNP_MAP note 91 progress 74): skL f k depends only on f below k (skL_congr), so when every
  node list H w is skL f_w k (as for the honest skeleton skT of Pnp1254) with starts below 2^wd and
  lengths below 2^L, decoding the honest table tbH gives exactly H w (hon_skH); hence the decoded
  skeleton skH can stand for H in the Sigma_2 form (Pnp1288.ppst_cert) without any transfer lemma).

  skL_congr, hon_skH.
    * skL_congr, hon_skH.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1387

namespace Found.Pnp1388

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp740 (nthP skL nthP_skL)
open Found.Pnp1387 (skH tbH)

theorem skL_congr (f g : Nat -> Prod Nat Nat) : forall k, (forall r, r < k -> f r = g r) -> skL f k = skL g k
  | 0, _ => rfl
  | k + 1, h => by
    show skL f k ++ [f k] = skL g k ++ [g k]
    rw [skL_congr f g k (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

/-- Decoding the honest table of a skeleton made by skL gives the skeleton. -/
theorem hon_skH (s wd L k : Nat) (H : Nat -> List (Prod Nat Nat)) (f : Nat -> Nat -> Prod Nat Nat)
    (hH : forall w, H w = skL (f w) k) (hs : s <= wd)
    (hlo : forall w r, r < k -> (f w r).1 < pw 2 wd) (hle : forall w r, r < k -> (f w r).2 < pw 2 L) (w : Nat) :
    skH s k (tbH s wd L H) w = H w := by
  rw [hH w]
  apply skL_congr
  intro r hr
  have e : nthP (H w) r = f w r := by rw [hH w]; exact nthP_skL _ k r hr
  have c := Found.Pnp1387.hon_cell s wd L k H w r hr hs (by rw [e]; exact hlo w r hr) (by rw [e]; exact hle w r hr)
  rw [<- e, <- c.1, Found.Pnp1387.skH_cell s k _ w r hr]

end Found.Pnp1388

#print axioms Found.Pnp1388.skL_congr
#print axioms Found.Pnp1388.hon_skH
