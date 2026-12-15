/-
  T330 piece 1489. found/Pnp1489 -- the hypothesis hlck of Pnp1486.item_ent from the universal
  claim check (route (a)-2, PNP_MAP note 91 progress 116): the Sigma_2 form of Pnp1288.ppst_cert
  carries the conjunct "for all j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1)
  (C (j + 1) r e).1 (C (j + 1) r e).2 w'". With sz = pw 2 s, H = the skeleton table skH s K (tbT ..)
  and C = the claim table Cof read off the witness, it gives hlck for every record r < T <= k
  (hlck_all). item_entC is Pnp1486.item_ent with both remaining hypotheses supplied: hc by the cover
  condition of block j + 1 (Pnp1488.hc_cof) and hlck by hlck_all.

  hlck_all, item_entC.
    * hlck_all, item_entC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1488

namespace Found.Pnp1489

open Found.Pnp774 (binV)
open Found.Pnp752 (V2)
open Found.Pnp1179 (pw)
open Found.Pnp1279 (lk CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1429 (EntOk)
open Found.Pnp1430 (fN)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)

/-- The universal claim check of the Sigma_2 form gives hlck for the records r < T <= k. -/
theorem hlck_all (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (Wps : Nat -> List Bool)
    (kc T : Nat) (hT : T <= kc)
    (hall : forall j r e w', r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (j : Nat) :
    forall r, r < T -> forall dd, dd < 2 -> forall w',
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r dd (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 w' :=
  fun r hr dd hd w' => hall j r dd w' (Nat.lt_of_lt_of_le hr hT) hd

/-- Pnp1486.item_ent with hc from the cover condition of block j + 1 and hlck from the universal check. -/
theorem item_entC (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool)
    (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= nk) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hcov : CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J w (j + 1))
    (hall : forall j r e w', r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true) :
    forall r, r < T -> forall dd, dd < 2 ->
      EntOk xs k (2 * h) s K psK (Found.Pnp1486.iVals xs k h nk Ps pcT skT d J w kc Wps j) nk
        (Wps (2 * r + dd)) (Ps r) (fN xs k Q (2 * h) 0) r dd (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1
        (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 :=
  Found.Pnp1486.item_ent xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn Q j hj hW
    (Found.Pnp1488.hc_cof xs k (2 * h) (2 * h) Wps kc T hTc J w j hcov)
    (hlck_all xs k h s K psK Wps kc T hTc hall j) hfix hza

end Found.Pnp1489

#print axioms Found.Pnp1489.hlck_all
#print axioms Found.Pnp1489.item_entC
