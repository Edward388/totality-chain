/-
  T330 piece 1474. found/Pnp1474 -- the consistent list read off an accepted witness (route (a)-2,
  PNP_MAP note 91 progress 106, soundness (S)): from the conclusions of the check run c1_run
  (Pnp1464) -- the item block numbers increase, no item block is on the J list, every item passes
  the cover check ItemOK -- and the universal last-toucher clause LCk for the claims read off the
  witness (Cof, Pnp1471), the recursive value list wRec over the item blocks (Pnp1472) is a
  consistent list for the claim predecessor lists and the J function of the witness (cons_c1).
  The values of wRec are recomputed, so no value field of the witness is decoded here.

  blkI, len_ent, cons_c1.
    * blkI; cons_c1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1473
import found.Pnp1471
import found.Pnp1465

namespace Found.Pnp1474

open Found.Pnp774 (binV)
open Found.Pnp1279 (CovW Cons)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP)
open Found.Pnp1289 (rdL)
open Found.Pnp1339 (len_rdL)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1446 (jE)
open Found.Pnp1454 (ent)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1465 (ent_fN)
open Found.Pnp1466 (jAny)
open Found.Pnp1469 (jany_false)
open Found.Pnp1471 (Cof covw_cof)
open Found.Pnp1472 (wRec vR)
open Found.Pnp1473 (cons_recL)

/-- The block number of item i of the witness item list starting at Q0 + W. -/
def blkI (xs : List (List Bool)) (k W T Q0 : Nat) (i : Nat) : Nat :=
  binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0)

theorem len_ent (xs : List (List Bool)) (k Q0 W rI T i : Nat) (h : W + rI = itemL W T) :
    (ent xs k (Q0 + 1 * W) W rI i).length = W := by
  rw [ent_fN xs k Q0 W rI T i h]
  exact len_rdL xs k (Q0 + 1 * W + i * itemL W T + 0 * W) W

/-- The recursive value list over the items of an accepted witness is consistent. -/
theorem cons_c1 {α : Type} (d : α) (xs : List (List Bool)) (k W rI Wc T Q0 nJ kc n : Nat) (pj qs : List Bool)
    (ps : Nat -> List Bool) (p : Nat -> Nat -> Nat -> Nat -> Bool) (F : Nat -> List α -> α) (g : Nat -> α)
    (hW : W + rI = itemL W T) (hq : binV qs = Q0 + 1 * W)
    (hord : forall i, i + 1 < n -> blkI xs k W T Q0 i < blkI xs k W T Q0 (i + 1))
    (hJn : forall i, i < n -> forall e, e < nJ -> binV (jE xs k (binV pj) W e) ≠ blkI xs k W T Q0 i)
    (hok : forall i, i < n -> ItemOK xs k W rI Wc nJ n (2 * kc) pj qs ps (ent xs k (Q0 + 1 * W) W rI i))
    (hL : forall i, i < n -> forall r e, r < kc -> e < 2 ->
      LCk (p (blkI xs k W T Q0 i) r e) (blkI xs k W T Q0 i)
        (Cof xs k W Wc ps (blkI xs k W T Q0 i) r e).1 (Cof xs k W Wc ps (blkI xs k W T Q0 i) r e).2 0) :
    Cons d (prP kc (Cof xs k W Wc ps)) F (jAny xs k (binV pj) W nJ) g
      (wRec d (prP kc (Cof xs k W Wc ps)) F (jAny xs k (binV pj) W nJ) g (blkI xs k W T Q0) n) :=
  cons_recL d kc (Cof xs k W Wc ps) p F (jAny xs k (binV pj) W nJ) g (blkI xs k W T Q0) n hord hL
    (fun i hi => jany_false xs k (binV pj) W nJ _ (hJn i hi))
    (fun i hi => by
      have c := covw_cof xs k W rI Wc nJ n T Q0 pj qs ps (ent xs k (Q0 + 1 * W) W rI i)
        (vR d (prP kc (Cof xs k W Wc ps)) F (jAny xs k (binV pj) W nJ) g (blkI xs k W T Q0)) kc
        (hok i hi) hW hq (len_ent xs k Q0 W rI T i hW)
      rw [ent_fN xs k Q0 W rI T i hW] at c
      exact c)

end Found.Pnp1474

#print axioms Found.Pnp1474.len_ent
#print axioms Found.Pnp1474.cons_c1
