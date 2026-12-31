/-
  T330 piece 3377. found/Pnp3377 -- H67 route (i), near-linear decider, step (c4c): the yes-count from a shared context.
  Across the seeds of one candidate the context parts a1 .. a4 of Pnp3122 (which hold the pair list) are shared and only
  the seed index part tr m, the split point tr K and the words change. So the map context is
  cS hh a1 a2 a3 a4 = enc (tr hh) (enc a1 (enc a2 (enc a3 (enc a4 [])))) and a seed item is
  sI tm tK cl = enc tm (enc tK (enc cl [])). bld2 rebuilds the small input of Pnp3374 from the two by the field projections fldT of Pnp2181
  (cf_bld2, bld2_val). Mapping the bit program of Pnp3376 over the items is one program under NPinP (a theorem hypothesis,
  never an axiom) on coded item lists with this context (cf_cnt2, rm_cnt2), and its value is the unary count of the items
  whose threshold answer is yes (cnt2_val).
    * cf_pp, cS, sI, bld2, cf_bld2, bld2_val, hE2, DE2, cf_hE2, d02, Cc2, hd02, cnt2, cf_cnt2,
      rm_cnt2, cnt2_val.
  CIC dependence: none.
-/
import found.Pnp3376
namespace Found.Pnp3377
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext cf_id)
open Found.Owf274 (cf_cons2)
open Found.Owf304 (popc cf_popc)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET fldT cf_fldT fldT_enc0 fldT_encS)
open Found.Pnp1001 (mapR RM mapR_val cf_mapR)
open Found.Pnp3035 (NPinP)
open Found.Pnp3037 (mapB)
open Found.Pnp3117 (thrQ)
open Found.Pnp3122 (ctx)
open Found.Pnp3374 (DS qsS hhS)
open Found.Pnp3376 (cf_bitS)

/-- the shared map context. -/
def cS (hh : Nat) (a1 a2 a3 a4 : List Bool) : List Bool := enc (tr hh) (enc a1 (enc a2 (enc a3 (enc a4 []))))

/-- a seed item. -/
def sI (tm tK cl : List Bool) : List Bool := enc tm (enc tK (enc cl []))

/-- rebuild the small input from the context and the item. -/
def bld2 (e : List Bool) : List Bool :=
  enc (fldT 0 (fldT 0 e)) (enc (enc (fldT 1 (fldT 0 e)) (enc (fldT 2 (fldT 0 e)) (enc (fldT 3 (fldT 0 e)) (enc (fldT 4 (fldT 0 e))
    (enc (fldT 0 (fldT 1 e)) (enc (fldT 1 (fldT 1 e)) [])))))) (enc (fldT 2 (fldT 1 e)) []))

theorem cf_pp (i j : Nat) : CompF (fun _ => True) (fun e => fldT i (fldT j e)) := Found.Pnp3127.cf_c (fldT j) (fldT i) (cf_fldT j) (cf_fldT i)

theorem cf_bld2 : CompF (fun _ => True) bld2 := by
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  exact cf_cons2 _ _ _ (cf_pp 0 0) (cf_cons2 _ _ _
    (cf_cons2 _ _ _ (cf_pp 1 0) (cf_cons2 _ _ _ (cf_pp 2 0) (cf_cons2 _ _ _ (cf_pp 3 0) (cf_cons2 _ _ _ (cf_pp 4 0)
      (cf_cons2 _ _ _ (cf_pp 0 1) (cf_cons2 _ _ _ (cf_pp 1 1) cN))))))
    (cf_cons2 _ _ _ (cf_pp 2 1) cN))

theorem bld2_val (hh : Nat) (a1 a2 a3 a4 tm tK cl : List Bool) :
    bld2 (enc (cS hh a1 a2 a3 a4) (enc (sI tm tK cl) [])) =
      enc (tr hh) (enc (ctx a1 a2 a3 a4 tm tK) (enc cl [])) := by
  have c0 : fldT 0 (enc (cS hh a1 a2 a3 a4) (enc (sI tm tK cl) [])) = cS hh a1 a2 a3 a4 := fldT_enc0 _ _
  have c1 : fldT 1 (enc (cS hh a1 a2 a3 a4) (enc (sI tm tK cl) [])) = sI tm tK cl := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have h0 : fldT 0 (cS hh a1 a2 a3 a4) = tr hh := fldT_enc0 _ _
  have h1 : fldT 1 (cS hh a1 a2 a3 a4) = a1 := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have h2 : fldT 2 (cS hh a1 a2 a3 a4) = a2 := (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))
  have h3 : fldT 3 (cS hh a1 a2 a3 a4) = a3 := (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)))
  have h4 : fldT 4 (cS hh a1 a2 a3 a4) = a4 :=
    (fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))))
  have g0 : fldT 0 (sI tm tK cl) = tm := fldT_enc0 _ _
  have g1 : fldT 1 (sI tm tK cl) = tK := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have g2 : fldT 2 (sI tm tK cl) = cl := (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))
  unfold bld2
  rw [c0, c1, h0, h1, h2, h3, h4, g0, g1, g2]
  rfl

/-- the bit of one seed item. -/
def hE2 (e : List Bool) : List Bool := [thrQ qsS hhS (bld2 e)]

def DE2 (e : List Bool) : Prop := DS (bld2 e)

theorem cf_hE2 (hp : NPinP) : CompF DE2 hE2 :=
  cf_comp DE2 DS bld2 (fun z => [thrQ qsS hhS z]) (cf_mono _ _ bld2 cf_bld2 (fun _ _ => True.intro)) (cf_bitS hp)
    (fun _ h => h)

/-- the default item. -/
def d02 : List Bool := sI [] (tr 0) []

/-- the contexts of the seed map. -/
def Cc2 (c : List Bool) : Prop :=
  Exists fun hh : Nat => Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => c = cS hh a1 a2 a3 a4

theorem hd02 (c : List Bool) (hc : Cc2 c) : DE2 (enc c (enc d02 [])) := by
  have ⟨hh, a1, a2, a3, a4, e⟩ := hc
  subst e
  show DS (bld2 (enc (cS hh a1 a2 a3 a4) (enc (sI [] (tr 0) []) [])))
  rw [bld2_val]
  exact ⟨hh, a1, a2, a3, a4, [], 0, [], rfl⟩

/-- the unary count of yes items. -/
def cnt2 (w : List Bool) : List Bool := tr (popc (mapR hE2 d02 w))

/-- **the yes-count over the seed items with a shared context is one program under NPinP.** -/
theorem cf_cnt2 (hp : NPinP) (Bh : Found.Pnp3.PE) : CompF (RM DE2 Cc2 hE2 Bh) cnt2 :=
  cf_comp (RM DE2 Cc2 hE2 Bh) (fun _ => True) (mapR hE2 d02) (fun v => tr (popc v))
    (cf_mapR hE2 d02 DE2 Cc2 Bh (cf_hE2 hp) (Found.Pnp271.cf_const _ d02) hd02) (cf_popc _) (fun _ _ => True.intro)

theorem rm_cnt2 (hh : Nat) (a1 a2 a3 a4 : List Bool) (xs : List (List Bool))
    (hx : forall x, List.Mem x xs -> Exists fun m : Nat => Exists fun K : Nat => Exists fun ws : List (List Bool) =>
      x = sI (tr m) (tr K) (cList (fun y => y) ws)) :
    RM DE2 Cc2 hE2 (.c 1) (enc (cS hh a1 a2 a3 a4) (enc (cList (fun y => y) xs) [])) := by
  refine ⟨cS hh a1 a2 a3 a4, xs, rfl, ⟨hh, a1, a2, a3, a4, rfl⟩, fun x hm => ?_, fun _ _ => Nat.le_refl 1⟩
  have ⟨m, K, ws, e⟩ := hx x hm
  show DS (bld2 (enc (cS hh a1 a2 a3 a4) (enc x [])))
  rw [e, bld2_val]
  exact ⟨hh, a1, a2, a3, a4, tr m, K, ws, rfl⟩

/-- **the value: the number of seed items whose threshold answer is yes.** -/
theorem cnt2_val (hh : Nat) (a1 a2 a3 a4 : List Bool) (xs : List (List Bool)) :
    cnt2 (enc (cS hh a1 a2 a3 a4) (enc (cList (fun y => y) xs) [])) =
      tr (popc (mapB (fun x => thrQ qsS hhS (bld2 (enc (cS hh a1 a2 a3 a4) (enc x [])))) xs)) := by
  unfold cnt2
  rw [mapR_val]
  show tr (popc (Found.Pnp1001.catM (fun x => [thrQ qsS hhS (bld2 (enc (cS hh a1 a2 a3 a4) (enc x [])))]) xs)) = _
  rw [Found.Pnp3037.catM_one (fun x => thrQ qsS hhS (bld2 (enc (cS hh a1 a2 a3 a4) (enc x []))))]

end Found.Pnp3377

#print axioms Found.Pnp3377.cf_pp
#print axioms Found.Pnp3377.cf_bld2
#print axioms Found.Pnp3377.bld2_val
#print axioms Found.Pnp3377.cf_hE2
#print axioms Found.Pnp3377.hd02
#print axioms Found.Pnp3377.cf_cnt2
#print axioms Found.Pnp3377.rm_cnt2
#print axioms Found.Pnp3377.cnt2_val
