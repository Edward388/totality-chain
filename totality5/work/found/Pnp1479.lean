/-
  T330 piece 1479. found/Pnp1479 -- the table values meet the record condition (route (a)-2,
  PNP_MAP note 91 progress 109): the own cells of a node u are read at the pointer rA ps u of the
  node number, for every node alike. Take as the value of node u the table value tv u, whose output
  list for register r is the decode of the own cells of u under the slot bits Ps r (tvF). If the J
  values g are the table values and every entry of the item list w carries the table value of its
  node, then a claimed predecessor (flag on, node u) that is on J or listed in w sits at position
  r + r + d + 1 of the value list with the table value of u (vals_at of Pnp1477), and the own cells
  read with the claimed node bits L (width W, binV L = u) are its output list with no padding: the
  "on" part of the record condition EntOk (Pnp1429) holds (on_tv).

  tvF, tv; vw_tv, on_tv.
    * tv; on_tv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1478

namespace Found.Pnp1479

open Found.Pnp774 (binV)
open Found.Pnp690 (look)
open Found.Pnp741 (nthA dflt)
open Found.Pnp743 (Val v0 gLL)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1279 (lk vw lk_mem)
open Found.Pnp1286 (clm)
open Found.Pnp1287 (prP)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (appO nN)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp1477 (vals_at)

/-- The output list of register r of node u read off the own cell table. -/
def tvF (xs : List (List Bool)) (k W : Nat) (Ps : Nat -> List Bool) (u : Nat) (r : Nat) : List (Option Bool) :=
  decC (ownO xs k W (Ps r) (bitsW W u))

/-- The table value of node u (pc and next skeleton given by pcT and skT). -/
def tv (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (u : Nat) : V2 :=
  ((pcT u, gLL (tvF xs k W Ps u) nk), skT u)

theorem vw_tv (d : V2) (J : Nat -> Bool) (t : Nat -> V2) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = t e.1) (u : Nat) (hc : J u = true \/ Exists fun a => lk w u = some a) :
    vw d J t w u = t u := by
  unfold vw
  cases hJ : J u with
  | true => rfl
  | false =>
    cases hc with
    | inl h => rw [hJ] at h; exact Bool.noConfusion h
    | inr h =>
      obtain ⟨a, ha⟩ := h
      rw [ha]
      exact hw (u, a) (lk_mem w u a ha)

theorem app_nil0 : forall l : List (Option Bool), appO l (nN 0) = l
  | [] => rfl
  | c :: l => congrArg (List.cons c) (app_nil0 l)

/-- The "on" part of the record condition holds for the table values. -/
theorem on_tv (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k W nk Ps pcT skT e.1)
    (kc : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r dd : Nat) (hr : r < kc) (hd : dd < 2)
    (hfl : (C (j + 1) r dd).1 = true)
    (hc : J (C (j + 1) r dd).2 = true \/ Exists fun a => lk w (C (j + 1) r dd).2 = some a)
    (L : List Bool) (hL : L.length = W) (hu : binV L = (C (j + 1) r dd).2) :
    Exists fun pc => Exists fun f : Nat -> List (Option Bool) =>
      nthA v0 (mapFst (look (vw d J (tv xs k W nk Ps pcT skT) w) (prP kc C (j + 1)))) (r + r + dd + 1) = (pc, gLL f nk) /\
      Exists fun k' => decC (ownO xs k W (Ps r) L) = appO (f r) (nN k') := by
  refine ⟨pcT (C (j + 1) r dd).2, tvF xs k W Ps (C (j + 1) r dd).2, ?_, 0, ?_⟩
  · rw [vals_at _ kc C j r dd hr hd]
    have e : dflt (clm (C (j + 1) r dd).1 (C (j + 1) r dd).2) j = (C (j + 1) r dd).2 := by rw [hfl]; rfl
    rw [e, vw_tv d J _ w hw _ hc]
    rfl
  · rw [app_nil0]
    show decC (ownO xs k W (Ps r) L) = decC (ownO xs k W (Ps r) (bitsW W (C (j + 1) r dd).2))
    rw [← hu, ← hL, bitsW_binV]

end Found.Pnp1479

#print axioms Found.Pnp1479.vw_tv
#print axioms Found.Pnp1479.app_nil0
#print axioms Found.Pnp1479.on_tv
