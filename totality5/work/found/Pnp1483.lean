/-
  T330 piece 1483. found/Pnp1483 -- the claim meaning and the zero node of the record condition
  (route (a)-2, PNP_MAP note 91 progress 111): the universal last-toucher checks of Pnp1288 (LCk for
  every w') say by Pnp1286.lck_iff that the claim is the last block before j + 1 touching the
  segment, which is srcV of Pnp1320 at the node j + 1 (cl_lck). A passed record check reads the claim
  cell with fixC; with the flag off this forces the node bits to be 0 bits (zb_allF, off_fix), so with
  an even cell width W = 2 h and node 0 whose own cells are 0 bits the field off of EntOk holds.
  ent_lck: the record condition of Pnp1482.ent_tv with cl and off replaced by these checks.

  cl_lck, zb_allF, off_fix, ent_lck.
    * cl_lck, off_fix, ent_lck.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1482

namespace Found.Pnp1483

open Found.Pnp774 (binV)
open Found.Pnp690 (look)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1279 (lk vw)
open Found.Pnp1286 (clm LCk lck_iff)
open Found.Pnp1287 (prP tp)
open Found.Pnp1289 (rdL rb)
open Found.Pnp1294 (rA)
open Found.Pnp1320 (srcV)
open Found.Pnp1352 (zB)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1429 (EntOk)
open Found.Pnp1466 (decC)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)

/-- The universal last-toucher checks give the claim meaning. -/
theorem cl_lck (sz : Nat) (H : Nat -> List (Prod Nat Nat)) (j r d : Nat) (fl : Bool) (u : Nat)
    (h : forall w', LCk (tp sz H r d (j + 1)) (j + 1) fl u w') :
    clm fl u = srcV sz H (j + 1) r d :=
  ((lck_iff (tp sz H r d (j + 1)) (j + 1) fl u).mp h).symm

theorem zb_allF : forall L : List Bool, allF L = true -> L = zB L.length
  | [], _ => rfl
  | false :: L, h => congrArg (List.cons false) (zb_allF L h)
  | true :: _, h => Bool.noConfusion h

/-- With the flag off, a passed fixC read forces the node bits to be 0 bits. -/
theorem off_fix (L : List Bool) (f : List Bool) (h : fixC (false :: L) = some f) : L = zB L.length := by
  apply zb_allF
  cases ha : allF L with
  | true => rfl
  | false =>
    have e : fixC (false :: L) = none := by
      show (match allF L with | true => some [] | false => none) = none
      rw [ha]
    rw [e] at h
    cases h

/-- The record condition from the universal checks, a passed fixC read and a zero node 0. -/
theorem ent_lck (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool)
    (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (j r dd : Nat) (hr : r < kc) (hd : dd < 2) (hrk : r < nk)
    (jv : List Bool) (hj : binV jv = j + 1) (hjl : jv.length = 2 * h) (hW : 1 <= 2 * h)
    (hc : (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 = true ->
      J (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = true \/
        Exists fun a => lk w (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 = some a)
    (hlck : forall w', LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r dd (j + 1)) (j + 1)
      (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 w')
    (hfix : Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) (2 * h) []) = some f)
    (hz : forall i, i < 2 * h -> rb xs k (binV (rA (Ps r) []) + i) = false) :
    EntOk xs k (2 * h) s K psK
      (mapFst (look (vw d J (tv xs k (2 * h) nk Ps pcT skT) w) (prP kc (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))) nk
      (Wps (2 * r + dd)) (Ps r) jv r dd (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1
      (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) (2 * h) []).tail (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 := by
  have hcl0 := cl_lck (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) j r dd _ _ hlck
  have hcl : clm (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r dd).2 =
      srcV (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (binV jv) r dd := by
    rw [hj]; exact hcl0
  refine Found.Pnp1482.ent_tv xs k (2 * h) s K psK nk Ps pcT skT d J w hw kc Wps j r dd hr hd hrk jv hj hjl hW hc hcl
    (fun hfl => ?_)
  have ce := Found.Pnp1482.cell_eq xs k (2 * h) Wps j r dd jv hj hjl
  have hlen : 1 <= (rdL xs k (binV (rA (Wps (2 * r + dd)) jv)) (2 * h) []).length := by
    rw [Found.Pnp1339.len_rdL]; exact hW
  obtain ⟨c1, _⟩ := Found.Pnp1482.cons_cell _ hlen
  rw [← ce, hfl] at c1
  obtain ⟨f, hf⟩ := hfix
  rw [c1] at hf
  exact ⟨h, _, rfl, off_fix _ f hf, hz⟩

end Found.Pnp1483

#print axioms Found.Pnp1483.cl_lck
#print axioms Found.Pnp1483.zb_allF
#print axioms Found.Pnp1483.off_fix
#print axioms Found.Pnp1483.ent_lck
