/-
  T330 generated piece Sl3591 (gen_seedless.py from found/Pnp3591, seedless count of Pnp3613/Pnp3614). found/Sl3591 -- H67 route (i), step 8f-6m: the scan step with the default point read from the state.
  The scan step hFs dd of Pnp3557 compares the current point with the fixed default point dd, so a program for it
  depends on dd and hence on the input length. hFsZ does the same step but compares the current point y with the
  all-zero point zs |y| of its own length (computed by Pnp625.zsF). On every state whose current point has length k,
  hFsZ is hFs (zs k) (hFsZ_eq), and hFsZ is computed on every string (cf_hFsZ). So one program for hFsZ computes
  hFs (zs k) on the domain ScanIn k of such states, for every k at once (comp_scanZ), and the scan meets the step
  conditions of the final phase on that domain (scan_goodD, as Pnp3564.scan_good with the domain kept).
    * ScanIn, eqDZ, newDZ, hFsZ, hFsZ_eq, cf_hFsZ, comp_scanZ, scan_goodD.
  CIC dependence: none.
-/
import found.Sl3564
import found.Pnp625
import found.Pnp3352
import found.Pnp3614
namespace Found.Sl3591
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_id)
open Found.Owf274 (cf_cons2)
open Found.Pnp241 (selE)
open Found.Pnp1010 (cf_sel)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp3384 (nxR cf_nxR)
open Found.Sl3385 (fS cf_fS)
open Found.Owf305 (bitv)
open Found.Sl3557 (stF hFs vtF eqV newF newP newB eqD newD)
open Found.Sl3558 (encSt)
open Found.Pnp3366 (GoodF)
open Found.Pnp3352 (CompRMD)
open Found.Pnp20 (Ins)
open Found.Pnp625 (zs zsF)

/-- the scan states whose current point has length k. -/
def ScanIn (k : Nat) (z : List Bool) : Prop := (fS 1 z).length = k

/-- one if the current point is the all-zero point of its length. -/
def eqDZ (z : List Bool) : List Bool := tr (bitv (Found.Owf1.beqL (fS 1 z) (zsF (fS 1 z))))
def newDZ (z : List Bool) : List Bool := selE (fS 5 z) (tk 1 z) (eqDZ z).length 0

/-- **the scan step with the default point read from the state.** -/
def hFsZ (z : List Bool) : List Bool :=
  enc (fS 0 z) (enc (nxR (fS 1 z)) (enc (newF z) (enc (newP z) (enc (newB z) (enc (newDZ z) (enc (fS 6 z) []))))))

/-- **on states whose point has length k it is the scan step for the default point zs k.** -/
theorem hFsZ_eq (k : Nat) (z : List Bool) (h : ScanIn k z) : hFsZ z = hFs (zs k) z := by
  have e : zsF (fS 1 z) = zs k := by rw [Found.Pnp625.zsF_val]; exact congrArg zs h
  have ed : eqDZ z = eqD (zs k) z := by
    show tr (bitv (Found.Owf1.beqL (fS 1 z) (zsF (fS 1 z)))) = tr (bitv (Found.Owf1.beqL (fS 1 z) (zs k)))
    rw [e]
  have en : newDZ z = newD (zs k) z := by
    show selE (fS 5 z) (tk 1 z) (eqDZ z).length 0 = selE (fS 5 z) (tk 1 z) (eqD (zs k) z).length 0
    rw [ed]
  show enc (fS 0 z) (enc (nxR (fS 1 z)) (enc (newF z) (enc (newP z) (enc (newB z) (enc (newDZ z) (enc (fS 6 z) [])))))) =
    enc (fS 0 z) (enc (nxR (fS 1 z)) (enc (newF z) (enc (newP z) (enc (newB z) (enc (newD (zs k) z) (enc (fS 6 z) []))))))
  rw [en]

/-- **the uniform scan step is computed on every string.** -/
theorem cf_hFsZ : CompF (fun _ => True) hFsZ := by
  have m := fun (i : Nat) => cf_fS i
  have c0 : CompF (fun _ => True) (fun _ => tr 0) := Found.Pnp271.cf_const _ (tr 0)
  have cT : CompF (fun _ => True) (fun z => tk 1 z) := Found.Pnp2445.cf_tkK 1 _ (cf_id _)
  have cV : CompF (fun _ => True) (vtF) :=
    cf_comp (fun _ => True) (fun _ => True) (fun z => enc (fS 1 z) (fS 0 z)) Found.Pnp2623.evG
      (cf_cons2 _ _ _ (m 1) (m 0)) Found.Pnp2623.cf_evG (fun _ _ => True.intro)
  have cE : CompF (fun _ => True) eqV := Found.Owf310.cf_eq2 _ vtF (fun z => tk 1 z) cV cT
  have cZ : CompF (fun _ => True) (fun z => zsF (fS 1 z)) :=
    cf_comp (fun _ => True) (fun _ => True) (fS 1) zsF (m 1) Found.Pnp625.cf_zsF (fun _ _ => True.intro)
  have cD : CompF (fun _ => True) eqDZ := Found.Owf310.cf_eq2 _ (fS 1) (fun z => zsF (fS 1 z)) (m 1) cZ
  have cEl := cf_lenOf _ eqV cE
  have cF2 := cf_lenOf _ (fS 2) (m 2)
  have cNF : CompF (fun _ => True) newF :=
    cf_sel _ (fun z => selE (tr 1) [] (eqV z).length 0) (fS 2) (fun z => (fS 2 z).length) (fun _ => 0)
      (cf_sel _ (fun _ => tr 1) (fun _ => []) (fun z => (eqV z).length) (fun _ => 0) (Found.Pnp271.cf_const _ (tr 1))
        (Found.Pnp271.cf_const _ []) cEl c0) (m 2) cF2 c0
  have cNP : CompF (fun _ => True) newP :=
    cf_sel _ (fun z => selE (fS 1 z) (fS 3 z) (eqV z).length 0) (fS 3) (fun z => (fS 2 z).length) (fun _ => 0)
      (cf_sel _ (fS 1) (fS 3) (fun z => (eqV z).length) (fun _ => 0) (m 1) (m 3) cEl c0) (m 3) cF2 c0
  have cNB : CompF (fun _ => True) newB :=
    cf_sel _ (fun z => selE (tk 1 z) (fS 4 z) (eqV z).length 0) (fS 4) (fun z => (fS 2 z).length) (fun _ => 0)
      (cf_sel _ (fun z => tk 1 z) (fS 4) (fun z => (eqV z).length) (fun _ => 0) cT (m 4) cEl c0) (m 4) cF2 c0
  have cND : CompF (fun _ => True) newDZ :=
    cf_sel _ (fS 5) (fun z => tk 1 z) (fun z => (eqDZ z).length) (fun _ => 0) (m 5) cT (cf_lenOf _ _ cD) c0
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  exact cf_cons2 _ _ _ (m 0) (cf_cons2 _ _ _ (Found.Pnp3127.cf_c (fS 1) nxR (m 1) cf_nxR)
    (cf_cons2 _ _ _ cNF (cf_cons2 _ _ _ cNP (cf_cons2 _ _ _ cNB (cf_cons2 _ _ _ cND (cf_cons2 _ _ _ (m 6) cN))))))

/-- **one program for the uniform step computes the scan step for zs k on the states of length k.** -/
theorem comp_scanZ (FF : List Ins) (e : Found.Pnp3.PE) (c : CompRMD (fun _ => True) FF e hFsZ) (k : Nat) :
    CompRMD (ScanIn k) FF e (hFs (zs k)) := fun z hz =>
  match c z True.intro with
  | Exists.intro N (Exists.intro y (And.intro hN (And.intro hr (And.intro hin hy)))) =>
    Exists.intro N (Exists.intro y (And.intro hN (And.intro hr (And.intro hin (hy.trans (hFsZ_eq k z hz))))))

/-- **the scan meets the step conditions of the final phase on the domain ScanIn k.** -/
theorem scan_goodD (dd u Q : List Bool) (L k : Nat) (e : Found.Pnp3.PE) (mF LF : Nat) (hu : u.length = L)
    (hL : Found.Sl3564.bS u Q k <= LF) (hm : Found.Pnp3.pe e (Found.Sl3564.bS u Q k + 1) <= mF) :
    forall (bs : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)),
      t.2.length = k -> t.1.2.1.length <= k -> GoodF (ScanIn k) e (hFs dd) mF LF (encSt u Q t) bs
  | [], _, _, _ => True.intro
  | b :: bs, t, hy, hp => by
    have eq : hFs dd (b :: encSt u Q t) = encSt u Q (Found.Sl3556.scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b) :=
      Found.Sl3557.hFs_val dd L b u t.2 t.1.2.1 t.1.1 t.1.2.2.1 t.1.2.2.2 Q hu
    have hy' : (Found.Sl3556.scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b).2.length = k := by
      show (Found.Pnp3384.nxR t.2).length = k
      rw [Found.Sl3389.len_nxR]; exact hy
    have hp' : (Found.Sl3556.scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b).1.2.1.length <= k :=
      Found.Sl3564.scS_p (Found.Pnp2665.toV L u) dd k t.1 t.2 b hp hy
    have hv := Found.Sl3564.lenE u Q k t hy hp
    have hS : ScanIn k (b :: encSt u Q t) := by
      show (fS 1 (b :: stF u t.2 (tr (bitv t.1.1)) t.1.2.1 [t.1.2.2.1] [t.1.2.2.2] Q)).length = k
      rw [(Found.Sl3557.fS_stF b u t.2 (tr (bitv t.1.1)) t.1.2.1 [t.1.2.2.1] [t.1.2.2.2] Q).2.1]
      exact hy
    refine ⟨hS, Nat.le_trans (Found.Pnp3.pe_mono _ _ (Nat.succ_le_succ hv) e) hm, Nat.le_trans hv hL, ?_, ?_⟩
    · rw [eq]; exact Nat.le_trans (Found.Sl3564.lenE u Q k _ hy' hp') hL
    · rw [eq]; exact scan_goodD dd u Q L k e mF LF hu hL hm bs _ hy' hp'

end Found.Sl3591

#print axioms Found.Sl3591.hFsZ_eq
#print axioms Found.Sl3591.cf_hFsZ
#print axioms Found.Sl3591.comp_scanZ
#print axioms Found.Sl3591.scan_goodD
