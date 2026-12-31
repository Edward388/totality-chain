/-
  T330 piece 3376. found/Pnp3376 -- H67 route (i), near-linear decider, step (c4b): the yes-count over the seeds.
  Under NPinP (a theorem hypothesis, never an axiom) the threshold answer of a small input is one program as a bit
  (cf_bitS). A seed item x is a small input without the threshold (a context and the coded words); bldS glues the
  threshold c and the item back together (bld_val). Mapping the bit program over the items with the list map of
  Pnp1001 and counting the ones (popc) is one program on coded item lists whose items have the small shape
  (cf_cntS with rm_cntS), and its value is the unary count of the items whose threshold answer is yes (cntS_val). The
  inputs hold only the threshold, the contexts and the seed words, not the table.
    * bit_cond, cf_bit_thr, cf_bitS, bldS, cf_bldS, bld_val, hE, DE, cf_hE, d0S, CcS, hd0S, cntS, cf_cntS, rm_cntS, cntS_val.
  CIC dependence: none.
-/
import found.Pnp3374
import found.Pnp2952
namespace Found.Pnp3376
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Owf304 (popc cf_popc)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR RM mapR_val cf_mapR)
open Found.Pnp3035 (NPinP)
open Found.Pnp3037 (ansH mapB)
open Found.Pnp3117 (qx thrQ)
open Found.Pnp3122 (ctx)
open Found.Pnp3374 (DS qsS hhS cf_qsS cf_hhS rm_qsS)

theorem bit_cond (b : Bool) : cond b [true] [false] = [b] := by
  cases b with
  | true => rfl
  | false => rfl

/-- **the threshold answer of a small input as one bit, by one program under NPinP.** -/
theorem cf_bit_thr (hp : NPinP) (P : List Bool -> Prop) (qs : List Bool -> List Bool) (hhF : List Bool -> Nat)
    (Bh : Found.Pnp3.PE) (cqs : CompF P qs) (chh : CompF P (fun z => tr (hhF z)))
    (hRM : forall z, P z -> RM Found.Pnp267.T (fun _ => True) (ansH qx) Bh (qs z)) :
    CompF P (fun z => [thrQ qs hhF z]) := by
  have cA : CompF P (fun z => mapR (ansH qx) [] (qs z)) :=
    cf_comp P _ qs _ cqs (Found.Pnp3037.cf_ansM hp qx Found.Pnp3117.cf_qx Bh) hRM
  have cC : CompF P (fun z => tr (popc (mapR (ansH qx) [] (qs z)))) :=
    cf_comp P (fun _ => True) _ _ cA (cf_popc _) (fun _ _ => True.intro)
  exact cf_ext P _ _ (Found.Pnp1010.cf_sel P (fun _ => [true]) (fun _ => [false]) hhF
      (fun z => popc (mapR (ansH qx) [] (qs z)))
      (Found.Pnp271.cf_const P _) (Found.Pnp271.cf_const P _) chh cC)
    (fun z _ => by
      have e1 : thrQ qs hhF z = Nat.ble (hhF z) (popc (mapR (ansH qx) [] (qs z))) := rfl
      show [thrQ qs hhF z] = Found.Pnp241.selE [true] [false] (hhF z) (popc (mapR (ansH qx) [] (qs z)))
      rw [e1, <- bit_cond]
      exact Found.Pnp3117.cond_sel _ _ _ _)

theorem cf_bitS (hp : NPinP) : CompF DS (fun z => [thrQ qsS hhS z]) :=
  cf_bit_thr hp DS qsS hhS (.c 1) cf_qsS cf_hhS rm_qsS

/-- glue the threshold and a seed item. -/
def bldS (e : List Bool) : List Bool := enc (fET e) (fET (sET e))

theorem cf_bldS : CompF (fun _ => True) bldS :=
  cf_cons2 (fun _ => True) _ _ cf_fET (Found.Pnp3127.cf_c sET fET cf_sET cf_fET)

theorem bld_val (c x : List Bool) : bldS (enc c (enc x [])) = enc c x := by
  unfold bldS
  rw [fET_enc, sET_enc, fET_enc]

/-- the bit of one seed item. -/
def hE (e : List Bool) : List Bool := [thrQ qsS hhS (bldS e)]

/-- the items whose glued input is small. -/
def DE (e : List Bool) : Prop := DS (bldS e)

theorem cf_hE (hp : NPinP) : CompF DE hE :=
  cf_comp DE DS bldS (fun z => [thrQ qsS hhS z]) (cf_mono _ _ bldS cf_bldS (fun _ _ => True.intro)) (cf_bitS hp)
    (fun _ h => h)

/-- the default item. -/
def d0S : List Bool := enc (ctx [] [] [] [] [] (tr 0)) (enc (cList (fun x => x) []) [])

/-- the contexts of the seed map: a unary threshold. -/
def CcS (c : List Bool) : Prop := Exists fun hh : Nat => c = tr hh

theorem hd0S (c : List Bool) (hc : CcS c) : DE (enc c (enc d0S [])) := by
  have ⟨hh, e⟩ := hc
  subst e
  show DS (bldS (enc (tr hh) (enc d0S [])))
  rw [bld_val]
  exact ⟨hh, [], [], [], [], [], 0, [], rfl⟩

/-- the unary count of yes items. -/
def cntS (w : List Bool) : List Bool := tr (popc (mapR hE d0S w))

/-- **the yes-count over the seed items is one program under NPinP.** -/
theorem cf_cntS (hp : NPinP) (Bh : Found.Pnp3.PE) : CompF (RM DE CcS hE Bh) cntS :=
  cf_comp (RM DE CcS hE Bh) (fun _ => True) (mapR hE d0S) (fun v => tr (popc v))
    (cf_mapR hE d0S DE CcS Bh (cf_hE hp) (Found.Pnp271.cf_const _ d0S) hd0S) (cf_popc _) (fun _ _ => True.intro)

theorem rm_cntS (hh : Nat) (xs : List (List Bool))
    (hx : forall x, List.Mem x xs -> Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 =>
      Exists fun K : Nat => Exists fun ws : List (List Bool) =>
        x = enc (ctx a1 a2 a3 a4 a5 (tr K)) (enc (cList (fun y => y) ws) [])) :
    RM DE CcS hE (.c 1) (enc (tr hh) (enc (cList (fun y => y) xs) [])) := by
  refine ⟨tr hh, xs, rfl, ⟨hh, rfl⟩, fun x hm => ?_, fun _ _ => Nat.le_refl 1⟩
  have ⟨a1, a2, a3, a4, a5, K, ws, e⟩ := hx x hm
  show DS (bldS (enc (tr hh) (enc x [])))
  rw [bld_val, e]
  exact ⟨hh, a1, a2, a3, a4, a5, K, ws, rfl⟩

/-- **the value: the number of items whose threshold answer is yes.** -/
theorem cntS_val (hh : Nat) (xs : List (List Bool)) :
    cntS (enc (tr hh) (enc (cList (fun y => y) xs) [])) =
      tr (popc (mapB (fun x => thrQ qsS hhS (enc (tr hh) x)) xs)) := by
  unfold cntS
  rw [mapR_val]
  have e : Found.Pnp1001.catM (fun x => hE (enc (tr hh) (enc x []))) xs =
      Found.Pnp1001.catM (fun x => [thrQ qsS hhS (enc (tr hh) x)]) xs :=
    Found.Pnp2952.catM_congr _ _ (fun x => by
      show [thrQ qsS hhS (bldS (enc (tr hh) (enc x [])))] = _
      rw [bld_val]) xs
  rw [e, Found.Pnp3037.catM_one]

end Found.Pnp3376

#print axioms Found.Pnp3376.bit_cond
#print axioms Found.Pnp3376.cf_bit_thr
#print axioms Found.Pnp3376.cf_bitS
#print axioms Found.Pnp3376.cf_bldS
#print axioms Found.Pnp3376.bld_val
#print axioms Found.Pnp3376.cf_hE
#print axioms Found.Pnp3376.hd0S
#print axioms Found.Pnp3376.cf_cntS
#print axioms Found.Pnp3376.rm_cntS
#print axioms Found.Pnp3376.cntS_val
