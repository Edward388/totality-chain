/-
  T330 piece 1612. found/Pnp1612 -- the cover hypothesis hcov from the cover checks (route (a)-2,
  PNP_MAP note 91 progress 252): the item node list wOf (Pnp1466) only reads its key function below
  its length (wOf_congr). With the item positions Q0 + 1 (2 h) + i itemL (2 h) T, every item passing
  the cover check ItemOK of the item loop (c1_runP3o, Pnp1605), and the node field of item i equal to
  jf i + 1, the block jf i + 1 is covered by the item node list with keys jf i + 1 for the claim
  predecessor lists prP kc (Cof (2 h) (2 h) Wps) and the J test jAny (covw_cof, Pnp1471): this is the
  hypothesis hcov of pad_c1F (Pnp1611) with J = jAny.

  wOf_congr, hcov_c1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1474
import found.Pnp1465

namespace Found.Pnp1612

open Found.Pnp774 (binV)
open Found.Pnp1279 (CovW)
open Found.Pnp1287 (prP)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1454 (ent)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1465 (ent_fN)
open Found.Pnp1466 (jAny wOf)
open Found.Pnp1471 (Cof covw_cof)

theorem wOf_congr {α : Type} (f g : Nat -> Nat) (val : Nat -> α) :
    forall n, (forall i, i < n -> f i = g i) -> wOf f val n = wOf g val n
  | 0, _ => rfl
  | n + 1, h => by
    show wOf f val n ++ [(f n, val n)] = wOf g val n ++ [(g n, val n)]
    rw [wOf_congr f g val n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem hcov_c1 {α : Type} (xs : List (List Bool)) (k h rI nJ T Q0 n kc : Nat) (pj qs : List Bool)
    (Wps : Nat -> List Bool) (val : Nat -> α) (jf : Nat -> Nat)
    (hW : 2 * h + rI = itemL (2 * h) T) (hq : binV qs = Q0 + 1 * (2 * h))
    (hok : forall i, i < n -> ItemOK xs k (2 * h) rI (2 * h) nJ n (2 * kc) pj qs Wps (ent xs k (Q0 + 1 * (2 * h)) (2 * h) rI i))
    (hj : forall i, i < n -> binV (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) = jf i + 1) :
    forall i, i < n -> CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (jAny xs k (binV pj) (2 * h) nJ)
      (wOf (fun i => jf i + 1) val n) (jf i + 1) := by
  intro i hi
  have c := covw_cof xs k (2 * h) rI (2 * h) nJ n T Q0 pj qs Wps (ent xs k (Q0 + 1 * (2 * h)) (2 * h) rI i) val kc
    (hok i hi) hW hq (Found.Pnp1474.len_ent xs k Q0 (2 * h) rI T i hW)
  rw [ent_fN xs k Q0 (2 * h) rI T i hW, hj i hi,
    wOf_congr (fun i => binV (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0)) (fun i => jf i + 1) val n hj] at c
  exact c

end Found.Pnp1612

#print axioms Found.Pnp1612.wOf_congr
#print axioms Found.Pnp1612.hcov_c1
