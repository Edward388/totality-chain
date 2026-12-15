/-
  T330 piece 1486. found/Pnp1486 -- the record conditions of one item (route (a)-2, PNP_MAP note 91
  progress 114): for the item whose node field is jv = fN xs k Q W 0 (binV jv = j + 1), Pnp1483.ent_lck
  gives the record condition EntOk of every slot r < T and both directions dd < 2, with one value list
  vals (it depends only on the node j + 1, not on r or dd) and with the zero node hypothesis supplied by
  the zero node checks of Pnp1485 (zall_sound). item_ent0 / item_ent1 are the two families in the form
  of the hypotheses e0 / e1 of Pnp1439.item_sound (C0 r = Wps (2 r + 0), C1 r = Wps (2 r + 1)).

  iVals; item_ent, item_ent0, item_ent1.
    * item_ent, item_ent0, item_ent1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1485

namespace Found.Pnp1486

open Found.Pnp774 (binV)
open Found.Pnp690 (look)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1279 (lk vw)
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

/-- The value list of the item at node j + 1. -/
def iVals (xs : List (List Bool)) (k h nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2)) (kc : Nat)
    (Wps : Nat -> List Bool) (j : Nat) : List Found.Pnp743.Val :=
  mapFst (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))

theorem item_ent (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool)
    (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= nk) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hc : forall r, r < T -> forall dd, dd < 2 -> (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 = true ->
      J (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = true \/
        Exists fun a => lk w (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = some a)
    (hlck : forall r, r < T -> forall dd, dd < 2 -> forall w',
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r dd (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true) :
    forall r, r < T -> forall dd, dd < 2 ->
      EntOk xs k (2 * h) s K psK (iVals xs k h nk Ps pcT skT d J w kc Wps j) nk
        (Wps (2 * r + dd)) (Ps r) (fN xs k Q (2 * h) 0) r dd (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1
        (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 := by
  intro r hr dd hd
  have hz := Found.Pnp1485.zall_sound xs k (2 * h) T Ps hza r hr
  have hjl : (fN xs k Q (2 * h) 0).length = 2 * h := Found.Pnp1339.len_rdL xs k _ _
  exact Found.Pnp1483.ent_lck xs k h s K psK nk Ps pcT skT d J w hw kc Wps j r dd
    (Nat.lt_of_lt_of_le hr hTc) hd (Nat.lt_of_lt_of_le hr hTn) (fN xs k Q (2 * h) 0) hj hjl hW
    (hc r hr dd hd) (hlck r hr dd hd) (hfix r hr dd hd) hz

/-- The family e0 of Pnp1439.item_sound. -/
theorem item_ent0 (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool)
    (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= nk) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hc : forall r, r < T -> forall dd, dd < 2 -> (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 = true ->
      J (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = true \/
        Exists fun a => lk w (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = some a)
    (hlck : forall r, r < T -> forall dd, dd < 2 -> forall w',
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r dd (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true) :
    forall r, r < T ->
      EntOk xs k (2 * h) s K psK (iVals xs k h nk Ps pcT skT d J w kc Wps j) nk
        ((fun r => Wps (2 * r + 0)) r) (Ps r) (fN xs k Q (2 * h) 0) r 0
        ((fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1) r)
        ((fun r => (rdL xs k (binV (rA (Wps (2 * r + 0)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail) r)
        ((fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2) r) :=
  fun r hr => item_ent xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn Q j hj hW hc hlck hfix hza r hr 0
    (Nat.zero_lt_succ 1)

/-- The family e1 of Pnp1439.item_sound. -/
theorem item_ent1 (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool)
    (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= nk) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hc : forall r, r < T -> forall dd, dd < 2 -> (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 = true ->
      J (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = true \/
        Exists fun a => lk w (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = some a)
    (hlck : forall r, r < T -> forall dd, dd < 2 -> forall w',
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r dd (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true) :
    forall r, r < T ->
      EntOk xs k (2 * h) s K psK (iVals xs k h nk Ps pcT skT d J w kc Wps j) nk
        ((fun r => Wps (2 * r + 1)) r) (Ps r) (fN xs k Q (2 * h) 0) r 1
        ((fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).1) r)
        ((fun r => (rdL xs k (binV (rA (Wps (2 * r + 1)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail) r)
        ((fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).2) r) :=
  fun r hr => item_ent xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn Q j hj hW hc hlck hfix hza r hr 1
    (Nat.lt_succ_self 1)

end Found.Pnp1486

#print axioms Found.Pnp1486.item_ent
#print axioms Found.Pnp1486.item_ent0
#print axioms Found.Pnp1486.item_ent1
