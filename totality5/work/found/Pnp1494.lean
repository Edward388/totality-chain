/-
  T330 piece 1494. found/Pnp1494 -- the skeleton cell of the goal block (route (a)-2, PNP_MAP
  note 91 progress 121): the second conjunct of Qc (Pnp1285) asks H (j + 1) = v.2 for the value v
  of node j. For j + 1 off the J list the value is F2 (Pnp1261), whose second component is the
  normal form skN (Pnp750) of the bottom of the window plus the length the run leaves in each
  register (valW_sk). The skeleton table skH (Pnp1387) is itself an skL list, so the two agree as
  soon as, entry by entry, the recorded bottom plus the window size is that length and the recorded
  height is the window size (skH_skN); sk_next puts the two together, so the skeleton cell of the
  goal block follows from the entries of the table alone.

  add_sub_l, skH_skN, valW_sk, sk_next.
    * skH_skN, valW_sk, sk_next.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1493
import found.Pnp1387
import found.Pnp750
import found.Pnp520

namespace Found.Pnp1494

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp740 (nthP skL)
open Found.Pnp750 (skN skL_congr)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw)
open Found.Pnp1283 (valW)
open Found.Pnp1387 (Cell skH)
open Found.Pnp746 (winCfg)
open Found.Pnp520 (add_sub')

/-- Cancelling the left summand of a sum. -/
theorem add_sub_l (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm a b]
  exact add_sub' b a

/-- The skeleton table of a block is the normal form of the heights recorded in it. -/
theorem skH_skN (s K sz : Nat) (tb : Nat -> Nat -> Cell) (hgt : Nat -> Nat) (w : Nat)
    (h1 : forall r, r < K -> binV (tb w r).1 + pw 2 s * binV (tb w r).2.1 + sz = hgt r)
    (h2 : forall r, r < K -> binV (tb w r).2.2 = sz) :
    skH s K tb w = skN sz hgt K :=
  skL_congr _ _ K (fun r hr => by
    show (binV (tb w r).1 + pw 2 s * binV (tb w r).2.1, binV (tb w r).2.2) =
      (hgt r - sz, hgt r - (hgt r - sz))
    rw [<- h1 r hr, add_sub', add_sub_l, h2 r hr])

/-- The second component of the value of a node off the J list. -/
theorem valW_sk (d : V2) (pr : Nat -> List Nat) (J : Nat -> Bool) (t : Nat -> V2)
    (w : List (Prod Nat V2)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat)
    (c : Cfg) (k : Nat) (H : Nat -> List (Prod Nat Nat)) (j : Nat) (hJ : J (j + 1) = false) :
    (valW d pr (F2 mw xw p bb sz c k H) J t w (j + 1)).2 =
      skN sz (fun r => (nthP (H (j + 1)) r).1 +
        ((irunW mw xw p bb (winCfg c sz H
          (mapFst (look (vw d J t w) (pr (j + 1)))) (j + 1))).regs r).length) k := by
  show (match J (j + 1) with
      | true => t (j + 1)
      | false => F2 mw xw p bb sz c k H (j + 1) (look (vw d J t w) (pr (j + 1)))).2 = _
  rw [hJ]
  show (F2 mw xw p bb sz c k H (j + 1) (look (vw d J t w) (pr (j + 1)))).2 = _
  rfl

/-- The skeleton cell of the goal block: the table entry of the next block is the second
component of the value of this block. -/
theorem sk_next (d : V2) (pr : Nat -> List Nat) (J : Nat -> Bool) (t : Nat -> V2)
    (w : List (Prod Nat V2)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb s : Nat)
    (c : Cfg) (k K : Nat) (tb : Nat -> Nat -> Cell) (sz : Nat) (j : Nat) (hJ : J (j + 1) = false)
    (hK : K = k)
    (h1 : forall r, r < K ->
      binV (tb (j + 2) r).1 + pw 2 s * binV (tb (j + 2) r).2.1 + sz =
        (nthP (skH s K tb (j + 1)) r).1 +
          ((irunW mw xw p bb (winCfg c sz (skH s K tb)
            (mapFst (look (vw d J t w) (pr (j + 1)))) (j + 1))).regs r).length)
    (h2 : forall r, r < K -> binV (tb (j + 2) r).2.2 = sz) :
    skH s K tb (j + 2) =
      (valW d pr (F2 mw xw p bb sz c k (skH s K tb)) J t w (j + 1)).2 := by
  rw [valW_sk d pr J t w mw xw p bb sz c k (skH s K tb) j hJ, <- hK]
  exact skH_skN s K sz tb _ (j + 2) h1 h2

end Found.Pnp1494

#print axioms Found.Pnp1494.add_sub_l
#print axioms Found.Pnp1494.skH_skN
#print axioms Found.Pnp1494.valW_sk
#print axioms Found.Pnp1494.sk_next
