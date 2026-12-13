/-
  T330 piece 1482. found/Pnp1482 -- the record condition from the claim table (route (a)-2, PNP_MAP
  note 91 progress 110 (1)): take the claim table C of the witness (Pnp1471.Cof, cell width W) and
  for record r, segment dd of the item with block field jv (width W, binV jv = j + 1) take the flag and
  the node bits from the claim cell itself: fl :: L is the cell, u = binV L (cons_cell). Then the
  fields cell and nd of EntOk (Pnp1429) hold by construction, on holds for the table values
  (Pnp1481.on_tvC) when a set flag names a node covered by J or the item list, and only the fields cl
  (the claim means the last toucher, from the universal checks) and off (an unset flag reads the zero
  node) stay as hypotheses (ent_tv). The cell read at the item's block field is the cell of C at
  j + 1 (cell_eq: both pointers have the same value).

  pos_val, cons_cell, cell_eq, ent_tv.
    * cell_eq, ent_tv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1481
import found.Pnp1471
import found.Pnp1429

namespace Found.Pnp1482

open Found.Pnp774 (binV)
open Found.Pnp690 (look)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1279 (lk vw)
open Found.Pnp1286 (clm)
open Found.Pnp1287 (prP)
open Found.Pnp1289 (rdL rb)
open Found.Pnp1294 (rA)
open Found.Pnp1320 (srcV)
open Found.Pnp1352 (zB)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1429 (EntOk)
open Found.Pnp1466 (decC)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)

theorem pos_val (ps a b : List Bool) (h : binV a = binV b) : binV (rA ps a) = binV (rA ps b) := by
  rw [Found.Pnp1343.binV_rA ps a, Found.Pnp1343.binV_rA ps b, h]

theorem cons_cell : forall l : List Bool, 1 <= l.length -> l = (decC l).1 :: l.tail /\ (decC l).2 = binV l.tail
  | [], h => absurd h (Nat.not_succ_le_zero 0)
  | _ :: _, _ => ⟨rfl, rfl⟩

/-- The cell read at the item's block field is the claim cell of C at j + 1. -/
theorem cell_eq (xs : List (List Bool)) (k W : Nat) (Wps : Nat -> List Bool) (j r dd : Nat) (jv : List Bool)
    (hj : binV jv = j + 1) (hjl : jv.length = W) :
    Cof xs k W W Wps (j + 1) r dd = decC (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) W []) := by
  have b : binV (bitsW W (j + 1)) = binV jv := by
    rw [binV_bitsW W (j + 1) (by rw [← hj, ← hjl]; exact Found.Pnp1373.binV_lt jv), hj]
  show decC (rdL xs k (binV (rA (Wps (2 * r + dd)) (bitsW W (j + 1)))) W []) = _
  rw [pos_val _ _ _ b]

/-- The record condition for the table values, with only the claim meaning and the zero node left. -/
theorem ent_tv (xs : List (List Bool)) (k W s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool)
    (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k W nk Ps pcT skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (j r dd : Nat) (hr : r < kc) (hd : dd < 2) (hrk : r < nk)
    (jv : List Bool) (hj : binV jv = j + 1) (hjl : jv.length = W) (hW : 1 <= W)
    (hc : (Cof xs k W W Wps (j + 1) r dd).1 = true ->
      J (Cof xs k W W Wps (j + 1) r dd).2 = true \/ Exists fun a => lk w (Cof xs k W W Wps (j + 1) r dd).2 = some a)
    (hcl : clm (Cof xs k W W Wps (j + 1) r dd).1 (Cof xs k W W Wps (j + 1) r dd).2 =
      srcV (pw 2 s) (skH s K (tbT xs k psK s W W)) (binV jv) r dd)
    (hoff : (Cof xs k W W Wps (j + 1) r dd).1 = false -> Exists fun h => Exists fun m => W = 2 * h /\
      (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) W []).tail = zB m /\
      forall i, i < 2 * h -> rb xs k (binV (rA (Ps r) []) + i) = false) :
    EntOk xs k W s K psK (mapFst (look (vw d J (tv xs k W nk Ps pcT skT) w) (prP kc (Cof xs k W W Wps) (j + 1)))) nk
      (Wps (2 * r + dd)) (Ps r) jv r dd (Cof xs k W W Wps (j + 1) r dd).1
      (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) W []).tail (Cof xs k W W Wps (j + 1) r dd).2 := by
  have ce := cell_eq xs k W Wps j r dd jv hj hjl
  have hlen : 1 <= (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) W []).length := by
    rw [Found.Pnp1339.len_rdL]; exact hW
  obtain ⟨c1, c2⟩ := cons_cell _ hlen
  refine ⟨?_, hcl, ?_, ?_, hoff⟩
  · rw [ce]; exact c1
  · intro f hf hfl
    rw [hfl] at hf
    cases hf
    rw [ce]; exact c2.symm
  · intro hfl
    have hL : ((Cof xs k W W Wps (j + 1) r dd).1 :: (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) W []).tail).length = W := by
      rw [ce, ← c1, Found.Pnp1339.len_rdL]
    have hu : binV (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) W []).tail = (Cof xs k W W Wps (j + 1) r dd).2 := by
      rw [ce]; exact c2.symm
    obtain ⟨pc, f, h1, h2⟩ := Found.Pnp1481.on_tvC xs k W nk Ps pcT skT d J w hw kc (Cof xs k W W Wps) j r dd hr hd hfl
      (hc hfl) _ _ hL hu
    exact ⟨pc, f, hrk, h1, h2⟩

end Found.Pnp1482

#print axioms Found.Pnp1482.pos_val
#print axioms Found.Pnp1482.cons_cell
#print axioms Found.Pnp1482.cell_eq
#print axioms Found.Pnp1482.ent_tv
