/-
  T330 piece 1468. found/Pnp1468 -- a listed block is covered (route (a)-2, PNP_MAP note 91 progress
  103, (iv)): from ItemOK of Pnp1462 for an item's block number jv, with W + rI = itemL W T, the item
  list position binV qs = Q0 + W and each claim C (binV jv) r e (r < k, e < 2) the decC of the claim
  entry at slot dI r e < m, the block is covered in the sense of Pnp1279: every predecessor of
  binV jv in prP k C that is off the J test jAny has an entry in the item node list wOf.

  item_covw.
    * item_covw.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1467

namespace Found.Pnp1468

open Found.Pnp774 (binV)
open Found.Pnp1279 (CovW lk)
open Found.Pnp1287 (prP)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1446 (jE)
open Found.Pnp1454 (ent)
open Found.Pnp1456 (memL cov1)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1465 (item_mem ent_fN)
open Found.Pnp1466 (jAny wOf decC jany_of lk_wOf)
open Found.Pnp1467 (prp_mem)

theorem item_covw {α : Type} (xs : List (List Bool)) (k W rI Wc nJ cnt m T Q0 : Nat) (pj qs : List Bool)
    (ps : Nat -> List Bool) (jv : List Bool) (val : Nat -> α) (kc : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (dI : Nat -> Nat -> Nat)
    (hok : ItemOK xs k W rI Wc nJ cnt m pj qs ps jv) (hW : W + rI = itemL W T) (hq : binV qs = Q0 + 1 * W)
    (hd : forall r e, r < kc -> e < 2 -> dI r e < m)
    (hC : forall r e, C (binV jv) r e = decC (rdL xs k (binV (rA (ps (dI r e)) jv)) Wc [])) :
    CovW (prP kc C) (jAny xs k (binV pj) W nJ)
      (wOf (fun i => binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0)) val cnt) (binV jv) := by
  intro u hu hJ
  have inJ : forall c, memL xs k (binV pj) W 0 nJ c -> binV c = u -> False := fun c hc e => by
    have t := jany_of xs k (binV pj) W nJ c hc
    rw [e, hJ] at t; exact Bool.noConfusion t
  have inW : forall c, memL xs k (binV qs) W rI cnt c -> binV c = u ->
      Exists fun a => lk (wOf (fun i => binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0)) val cnt) u = some a :=
    fun c hc e => by
      obtain ⟨i, hi, ei⟩ := item_mem xs k Q0 W rI T cnt qs c hW hq hc
      exact lk_wOf _ val u cnt ⟨i, hi, ei.trans e⟩
  obtain ⟨hp, hcl⟩ := hok
  generalize hb : binV jv = b at hu hC
  cases b with
  | zero => exact nomatch hu
  | succ j =>
    cases prp_mem kc C j _ _ (fun r e => rdL xs k (binV (rA (ps (dI r e)) jv)) Wc []) hC
      (fun r e hr he => hcl (dI r e) (hd r e hr he)) u hu with
    | inr cl =>
      obtain ⟨c, hc, eu⟩ := cl
      cases hc with
      | inl a => exact absurd (inJ c a eu.symm) (fun h => h)
      | inr b => exact inW c b eu.symm
    | inl ej =>
      cases hp with
      | inl z => rw [hb] at z; exact Nat.noConfusion z
      | inr s =>
        cases s with
        | inl sJ =>
          obtain ⟨i, hi, ei⟩ := sJ
          rw [hb] at ei
          exact absurd (inJ (ent xs k (binV pj) W 0 i) ⟨i, hi, rfl⟩ ((Nat.succ.inj ei).symm.trans ej.symm)) (fun h => h)
        | inr sI =>
          obtain ⟨i, hi, ei⟩ := sI
          rw [hb] at ei
          exact inW (ent xs k (binV qs) W rI i) ⟨i, hi, rfl⟩ ((Nat.succ.inj ei).symm.trans ej.symm)

end Found.Pnp1468

#print axioms Found.Pnp1468.item_covw
