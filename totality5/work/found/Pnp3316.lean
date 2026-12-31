/-
  T330 piece 3316. found/Pnp3316 -- H67 route (i), MagU piece U3c-6b-2: the varying-width seed cutter is one program.
  States dB A Ad w wd a r acc = enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc))))) carry the
  block length A, its decrement Ad, the word length w, its decrement wd, the word count a, the rest r of the seed bits
  and the code acc of the seeds cut so far. One step bStep cuts one block (chunkA of Pnp3283), puts it in front of acc
  and lowers A and w (bStep_val, with Pnp2189.dp_trS: dp k (tr n) = tr (n - k)); i steps give seedsB of Pnp3314 (iter_b). Every
  state met has length at most 8x^2 + 14x + 12 when the six numbers and |s| are at most x (stB_len), so the code of
  seedsB A Ad w wd a R s [] is one program (cf_seedsB).
    * dB, SB, dB_0, dB_1, dB_2, dB_3, dB_4, dB_5, dB_6, le_dB2, le_dB4, le_dB5, bStep, cf_bStep,
      bStep_val, nsubN, restB, iter_b, nsub_le, len_restB, len_seedsCB, BDB, stB_ar, stB_len, cf_seedsB.
  CIC dependence: none.
-/
import found.Pnp3314
import found.Pnp2189
namespace Found.Pnp3316
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp3 (PE pe)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf215 (iterL)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp271 (cf_const)
open Found.Pnp614 (cList)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3283 (chunkA len_chunkA cf_chunk)
open Found.Pnp3285 (cS1 cF1 le_snd)
open Found.Pnp3314 (seedsB)

def dB (A Ad w wd a : Nat) (r acc : List Bool) : List Bool :=
  enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc)))))

def SB (st : List Bool) : Prop :=
  Exists fun A : Nat => Exists fun Ad : Nat => Exists fun w : Nat => Exists fun wd : Nat => Exists fun a : Nat =>
    Exists fun r : List Bool => Exists fun acc : List Bool => st = dB A Ad w wd a r acc

section
variable (A Ad w wd a : Nat) (r acc : List Bool)
theorem dB_0 : fET (dB A Ad w wd a r acc) = tr A := fET_enc _ _
theorem dB_1 : fET (sET (dB A Ad w wd a r acc)) = tr Ad := by
  show fET (sET (enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc))))))) = tr Ad
  rw [sET_enc, fET_enc]
theorem dB_2 : fET (sET (sET (dB A Ad w wd a r acc))) = tr w := by
  show fET (sET (sET (enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc)))))))) = tr w
  rw [sET_enc, sET_enc, fET_enc]
theorem dB_3 : fET (sET (sET (sET (dB A Ad w wd a r acc)))) = tr wd := by
  show fET (sET (sET (sET (enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc))))))))) = tr wd
  rw [sET_enc, sET_enc, sET_enc, fET_enc]
theorem dB_4 : fET (sET (sET (sET (sET (dB A Ad w wd a r acc))))) = tr a := by
  show fET (sET (sET (sET (sET (enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc)))))))))) = tr a
  rw [sET_enc, sET_enc, sET_enc, sET_enc, fET_enc]
theorem dB_5 : fET (sET (sET (sET (sET (sET (dB A Ad w wd a r acc)))))) = r := by
  show fET (sET (sET (sET (sET (sET (enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc))))))))))) = r
  rw [sET_enc, sET_enc, sET_enc, sET_enc, sET_enc, fET_enc]
theorem dB_6 : sET (sET (sET (sET (sET (sET (dB A Ad w wd a r acc)))))) = acc := by
  show sET (sET (sET (sET (sET (sET (enc (tr A) (enc (tr Ad) (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc))))))))))) = acc
  rw [sET_enc, sET_enc, sET_enc, sET_enc, sET_enc, sET_enc]

theorem le_dB2 : (enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc)))).length <= (dB A Ad w wd a r acc).length :=
  Nat.le_trans (le_snd (tr Ad) _) (le_snd (tr A) _)

theorem le_dB4 : (enc (tr a) (enc r acc)).length <= (dB A Ad w wd a r acc).length :=
  Nat.le_trans (Nat.le_trans (le_snd (tr wd) _) (le_snd (tr w) _)) (le_dB2 A Ad w wd a r acc)

theorem le_dB5 : r.length <= (dB A Ad w wd a r acc).length :=
  Nat.le_trans (Nat.le_trans (Found.Pnp983.le_enc r acc) (le_snd (tr a) _)) (le_dB4 A Ad w wd a r acc)
end

/-- one block, then lower the block length and the word length. -/
def bStep (st : List Bool) : List Bool :=
  enc (dp (fET (sET st)).length (fET st)) (enc (fET (sET st))
    (enc (dp (fET (sET (sET (sET st)))).length (fET (sET (sET st)))) (enc (fET (sET (sET (sET st))))
      (enc (fET (sET (sET (sET (sET st))))) (enc (dp (fET st).length (fET (sET (sET (sET (sET (sET st)))))))
        (enc (chunkA (fET (sET (sET st))).length (fET (sET (sET (sET (sET st))))).length
          (tk (fET st).length (fET (sET (sET (sET (sET (sET st))))))) []) (sET (sET (sET (sET (sET (sET st))))))))))))

theorem cf_bStep : CompF SB bStep := by
  have cI : CompF SB (fun st => st) := Found.Owf219.cf_id SB
  have s1 := cS1 SB _ cI
  have s2 := cS1 SB _ s1
  have s3 := cS1 SB _ s2
  have s4 := cS1 SB _ s3
  have s5 := cS1 SB _ s4
  have s6 := cS1 SB _ s5
  have c0 : CompF SB fET := cF1 SB _ cI
  have c1 : CompF SB (fun st => fET (sET st)) := cF1 SB _ s1
  have c2 : CompF SB (fun st => fET (sET (sET st))) := cF1 SB _ s2
  have c3 : CompF SB (fun st => fET (sET (sET (sET st)))) := cF1 SB _ s3
  have c4 : CompF SB (fun st => fET (sET (sET (sET (sET st))))) := cF1 SB _ s4
  have c5 : CompF SB (fun st => fET (sET (sET (sET (sET (sET st)))))) := cF1 SB _ s5
  have k0 : forall st, SB st -> fET st = tr (fET st).length := fun st hs =>
    match hs with | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by rw [e, dB_0, tr_len]
  have k1 : forall st, SB st -> fET (sET st) = tr (fET (sET st)).length := fun st hs =>
    match hs with | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by rw [e, dB_1, tr_len]
  have k3 : forall st, SB st -> fET (sET (sET (sET st))) = tr (fET (sET (sET (sET st)))).length := fun st hs =>
    match hs with | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by rw [e, dB_3, tr_len]
  have cA := cf_dp2 SB (fun st => fET (sET st)) fET c1 c0 (fun st => (fET (sET st)).length) k1
  have cW := cf_dp2 SB (fun st => fET (sET (sET (sET st)))) (fun st => fET (sET (sET st))) c3 c2
    (fun st => (fET (sET (sET (sET st)))).length) k3
  have cD := cf_dp2 SB fET (fun st => fET (sET (sET (sET (sET (sET st)))))) c0 c5 (fun st => (fET st).length) k0
  have cT := cf_tk2 SB fET (fun st => fET (sET (sET (sET (sET (sET st)))))) c0 c5 (fun st => (fET st).length) k0
  have cC := cf_chunk SB (fun st => fET (sET (sET st))) (fun st => tk (fET st).length (fET (sET (sET (sET (sET (sET st)))))))
    (fun st => fET (sET (sET (sET (sET st))))) (fun st => (fET (sET (sET st))).length)
    (fun st => (fET (sET (sET (sET (sET st))))).length) c2 cT c4
    (fun st hs => match hs with | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by rw [e, dB_2, tr_len])
    (fun st hs => match hs with | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by rw [e, dB_4, tr_len])
    (fun st hs => match hs with
      | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by
        rw [e, dB_2, tr_len]
        have h := Found.Pnp983.le_enc (tr w) (enc (tr wd) (enc (tr a) (enc r acc)))
        rw [tr_len] at h
        exact Nat.le_trans h (le_dB2 A Ad w wd a r acc))
    (fun st hs => match hs with
      | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by
        rw [e, dB_0, dB_5, tr_len]
        have q := Found.Owf159.tkdp_len A r
        have h1 : (tk A r).length <= r.length := by rw [<- q]; exact Nat.le_add_right _ _
        exact Nat.le_trans h1 (le_dB5 A Ad w wd a r acc))
    (fun st hs => match hs with
      | ⟨A, Ad, w, wd, a, r, acc, e⟩ => by
        rw [e, dB_4, tr_len]
        have h := Found.Pnp983.le_enc (tr a) (enc r acc)
        rw [tr_len] at h
        exact Nat.le_trans h (le_dB4 A Ad w wd a r acc))
  exact cf_cons2 SB _ _ cA (cf_cons2 SB _ _ c1 (cf_cons2 SB _ _ cW (cf_cons2 SB _ _ c3 (cf_cons2 SB _ _ c4
    (cf_cons2 SB _ _ cD (cf_cons2 SB _ _ cC s6))))))

theorem bStep_val (A Ad w wd a : Nat) (r acc : List Bool) :
    bStep (dB A Ad w wd a r acc) = dB (A - Ad) Ad (w - wd) wd a (dp A r) (enc (chunkA w a (tk A r) []) acc) := by
  show enc (dp (fET (sET (dB A Ad w wd a r acc))).length (fET (dB A Ad w wd a r acc))) (enc (fET (sET (dB A Ad w wd a r acc)))
    (enc (dp (fET (sET (sET (sET (dB A Ad w wd a r acc))))).length (fET (sET (sET (dB A Ad w wd a r acc))))) (enc (fET (sET (sET (sET (dB A Ad w wd a r acc)))))
      (enc (fET (sET (sET (sET (sET (dB A Ad w wd a r acc)))))) (enc (dp (fET (dB A Ad w wd a r acc)).length (fET (sET (sET (sET (sET (sET (dB A Ad w wd a r acc))))))))
        (enc (chunkA (fET (sET (sET (dB A Ad w wd a r acc)))).length (fET (sET (sET (sET (sET (dB A Ad w wd a r acc)))))).length
          (tk (fET (dB A Ad w wd a r acc)).length (fET (sET (sET (sET (sET (sET (dB A Ad w wd a r acc)))))))) []) (sET (sET (sET (sET (sET (sET (dB A Ad w wd a r acc))))))))))))) = _
  rw [dB_0, dB_1, dB_2, dB_3, dB_4, dB_5, dB_6, tr_len, tr_len, tr_len, tr_len, tr_len, Found.Pnp2189.dp_trS, Found.Pnp2189.dp_trS]
  rfl

def nsubN (A Ad : Nat) : Nat -> Nat
  | 0 => A
  | i + 1 => nsubN (A - Ad) Ad i

def restB (A Ad : Nat) : Nat -> List Bool -> List Bool
  | 0, r => r
  | i + 1, r => restB (A - Ad) Ad i (dp A r)

/-- **i blocks.** -/
theorem iter_b (Ad wd a : Nat) : forall (i A w : Nat) (r : List Bool) (l : List (List Bool)),
    iterL bStep i (dB A Ad w wd a r (cList (fun x => x) l)) =
      dB (nsubN A Ad i) Ad (nsubN w wd i) wd a (restB A Ad i r) (cList (fun x => x) (seedsB A Ad w wd a i r l))
  | 0, _, _, _, _ => rfl
  | i + 1, A, w, r, l => by
    show iterL bStep i (bStep (dB A Ad w wd a r (cList (fun x => x) l))) = _
    rw [bStep_val]
    exact iter_b Ad wd a i (A - Ad) (w - wd) (dp A r) (chunkA w a (tk A r) [] :: l)

theorem nsub_le (Ad : Nat) : forall (i A : Nat), nsubN A Ad i <= A
  | 0, A => Nat.le_refl A
  | i + 1, A => Nat.le_trans (nsub_le Ad i (A - Ad)) (Found.Pnp2189.sub_le' A Ad)

theorem len_restB (Ad : Nat) : forall (i A : Nat) (r : List Bool), (restB A Ad i r).length <= r.length
  | 0, _, _ => Nat.le_refl _
  | i + 1, A, r => Nat.le_trans (len_restB Ad i (A - Ad) (dp A r)) (by
      have q := Found.Owf159.tkdp_len A r
      rw [<- q]
      exact Nat.le_add_left _ _)

theorem len_seedsCB (Ad wd a : Nat) : forall (i A w : Nat) (r : List Bool) (l : List (List Bool)),
    (cList (fun x => x) (seedsB A Ad w wd a i r l)).length <= (cList (fun x => x) l).length + i * (4 * r.length + 4 * a + 2)
  | 0, _, _, _, l => Nat.le_add_right _ _
  | i + 1, A, w, r, l => by
    show (cList (fun x => x) (seedsB (A - Ad) Ad (w - wd) wd a i (dp A r) (chunkA w a (tk A r) [] :: l))).length <=
      (cList (fun x => x) l).length + (i + 1) * (4 * r.length + 4 * a + 2)
    have h := len_seedsCB Ad wd a i (A - Ad) (w - wd) (dp A r) (chunkA w a (tk A r) [] :: l)
    have q := Found.Owf159.tkdp_len A r
    have hd : (dp A r).length <= r.length := by rw [<- q]; exact Nat.le_add_left _ _
    have ht : (tk A r).length <= r.length := by rw [<- q]; exact Nat.le_add_right _ _
    have hc : (chunkA w a (tk A r) []).length <= 2 * r.length + 2 * a := by
      have h0 := len_chunkA w a (tk A r) []
      exact Nat.le_trans h0 (by
        show 0 + 2 * (tk A r).length + 2 * a <= 2 * r.length + 2 * a
        rw [Nat.zero_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht) _)
    have h1 : (cList (fun x => x) (chunkA w a (tk A r) [] :: l)).length <=
        (cList (fun x => x) l).length + (4 * r.length + 4 * a + 2) := by
      show (enc (chunkA w a (tk A r) []) (cList (fun x => x) l)).length <= _
      rw [enc_len]
      have e : (cList (fun x => x) l).length + (4 * r.length + 4 * a + 2) =
          (2 * r.length + 2 * a) + (2 * r.length + 2 * a) + 2 + (cList (fun x => x) l).length := by lib_nat
      rw [e]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hc hc) 2) _
    have h2 : i * (4 * (dp A r).length + 4 * a + 2) <= i * (4 * r.length + 4 * a + 2) :=
      Nat.mul_le_mul_left i (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hd) _) 2)
    have e2 : (cList (fun x => x) l).length + (i + 1) * (4 * r.length + 4 * a + 2) =
        ((cList (fun x => x) l).length + (4 * r.length + 4 * a + 2)) + i * (4 * r.length + 4 * a + 2) := by lib_nat
    rw [e2]
    exact Nat.le_trans h (Nat.add_le_add h1 h2)

/-- the trajectory polynomial 8x^2 + 14x + 12. -/
def BDB : PE := .add (.mul (.mul (.c 8) .x) .x) (.add (.mul (.c 14) .x) (.c 12))

theorem stB_ar (A Ad w wd a b c i x : Nat) (hA : A <= x) (hAd : Ad <= x) (hw : w <= x) (hwd : wd <= x) (ha : a <= x)
    (hb : b <= x) (hc : c <= x) (hi : i <= x) :
    A + A + 2 + (Ad + Ad + 2 + (w + w + 2 + (wd + wd + 2 + (a + a + 2 + (b + b + 2 + (0 + i * (4 * c + 4 * a + 2))))))) <=
      8 * x * x + (14 * x + 12) := by
  have m : i * (4 * c + 4 * a + 2) <= x * (4 * x + 4 * x + 2) :=
    Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 hc) (Nat.mul_le_mul_left 4 ha)) 2)
  have e : 8 * x * x + (14 * x + 12) = x + x + 2 + (x + x + 2 + (x + x + 2 + (x + x + 2 + (x + x + 2 + (x + x + 2 +
      (0 + x * (4 * x + 4 * x + 2))))))) := by
    lib_nat
  rw [e]
  have f : forall (u v : Nat), u <= x -> v <= x -> u + u + 2 + v <= x + x + 2 + v := fun u _ hu _ =>
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hu hu) 2) _
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left m 0) _) _) _) _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hA hA) 2) _) ?_
  refine Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hAd hAd) 2) _) ?_) _
  refine Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hw hw) 2) _) ?_) _
  refine Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hwd hwd) 2) _) ?_) _
  refine Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) _) ?_) _
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hb hb) 2) _) _

/-- **every state is a block state and short.** -/
theorem stB_len (A Ad w wd a R x : Nat) (s : List Bool) (hA : A <= x) (hAd : Ad <= x) (hw : w <= x) (hwd : wd <= x)
    (ha : a <= x) (hR : R <= x) (hs : s.length <= x) (i : Nat) (hi : i <= R) :
    SB (iterL bStep i (dB A Ad w wd a s [])) /\ (iterL bStep i (dB A Ad w wd a s [])).length <= pe BDB x := by
  have it := iter_b Ad wd a i A w s []
  have e0 : dB A Ad w wd a s [] = dB A Ad w wd a s (cList (fun x => x) ([] : List (List Bool))) := rfl
  rw [e0, it]
  refine ⟨⟨_, Ad, _, wd, a, _, _, rfl⟩, ?_⟩
  show (enc (tr (nsubN A Ad i)) (enc (tr Ad) (enc (tr (nsubN w wd i)) (enc (tr wd) (enc (tr a) (enc (restB A Ad i s)
    (cList (fun x => x) (seedsB A Ad w wd a i s [])))))))).length <= 8 * x * x + (14 * x + 12)
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len, tr_len, tr_len]
  have h1 := len_seedsCB Ad wd a i A w s []
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left h1 _) _) _) _) _) _)
    (stB_ar (nsubN A Ad i) Ad (nsubN w wd i) wd a (restB A Ad i s).length s.length i x
      (Nat.le_trans (nsub_le Ad i A) hA) hAd (Nat.le_trans (nsub_le wd i w) hw) hwd ha
      (Nat.le_trans (len_restB Ad i A s) hs) hs (Nat.le_trans hi hR))

/-- **the varying-width seed list of all rounds is one program.** -/
theorem cf_seedsB (R : List Bool -> Prop) (Af Adf wf wdf af Rf sf : List Bool -> List Bool)
    (Az Adz wz wdz az Rz : List Bool -> Nat)
    (cA : CompF R Af) (cAd : CompF R Adf) (cw : CompF R wf) (cwd : CompF R wdf) (ca : CompF R af) (cR : CompF R Rf)
    (cs : CompF R sf)
    (hA : forall z, R z -> Af z = tr (Az z)) (hAd : forall z, R z -> Adf z = tr (Adz z)) (hw : forall z, R z -> wf z = tr (wz z))
    (hwd : forall z, R z -> wdf z = tr (wdz z)) (ha : forall z, R z -> af z = tr (az z)) (hR : forall z, R z -> Rf z = tr (Rz z))
    (bA : forall z, R z -> Az z <= z.length) (bAd : forall z, R z -> Adz z <= z.length) (bw : forall z, R z -> wz z <= z.length)
    (bwd : forall z, R z -> wdz z <= z.length) (ba : forall z, R z -> az z <= z.length)
    (bR : forall z, R z -> Rz z <= z.length) (bs : forall z, R z -> (sf z).length <= z.length) :
    CompF R (fun z => cList (fun x => x) (seedsB (Az z) (Adz z) (wz z) (wdz z) (az z) (Rz z) (sf z) [])) := by
  have c0 : CompF R (fun z => enc (Af z) (enc (Adf z) (enc (wf z) (enc (wdf z) (enc (af z) (enc (sf z) [])))))) :=
    cf_cons2 R _ _ cA (cf_cons2 R _ _ cAd (cf_cons2 R _ _ cw (cf_cons2 R _ _ cwd (cf_cons2 R _ _ ca
      (cf_cons2 R _ _ cs (cf_const R []))))))
  have cI : CompF R (fun z => iterL bStep (Rz z) (enc (Af z) (enc (Adf z) (enc (wf z) (enc (wdf z) (enc (af z) (enc (sf z) []))))))) :=
    Found.Owf229.cf_iterG R SB bStep _ Rf Rz cf_bStep c0 cR hR BDB
      (fun z hz i hi => by
        rw [hA z hz, hAd z hz, hw z hz, hwd z hz, ha z hz]
        exact stB_len (Az z) (Adz z) (wz z) (wdz z) (az z) (Rz z) z.length (sf z) (bA z hz) (bAd z hz) (bw z hz) (bwd z hz)
          (ba z hz) (bR z hz) (bs z hz) i (Nat.le_of_lt hi))
  have cO := cS1 R _ (cS1 R _ (cS1 R _ (cS1 R _ (cS1 R _ (cS1 R _ cI)))))
  exact cf_ext R _ _ cO (fun z hz => by
    rw [hA z hz, hAd z hz, hw z hz, hwd z hz, ha z hz]
    have e0 : enc (tr (Az z)) (enc (tr (Adz z)) (enc (tr (wz z)) (enc (tr (wdz z)) (enc (tr (az z)) (enc (sf z) []))))) =
        dB (Az z) (Adz z) (wz z) (wdz z) (az z) (sf z) (cList (fun x => x) ([] : List (List Bool))) := rfl
    rw [e0, iter_b, dB_6])

end Found.Pnp3316

#print axioms Found.Pnp3316.dB_0
#print axioms Found.Pnp3316.dB_1
#print axioms Found.Pnp3316.dB_2
#print axioms Found.Pnp3316.dB_3
#print axioms Found.Pnp3316.dB_4
#print axioms Found.Pnp3316.dB_5
#print axioms Found.Pnp3316.dB_6
#print axioms Found.Pnp3316.le_dB2
#print axioms Found.Pnp3316.le_dB4
#print axioms Found.Pnp3316.le_dB5
#print axioms Found.Pnp3316.cf_bStep
#print axioms Found.Pnp3316.bStep_val
#print axioms Found.Pnp3316.iter_b
#print axioms Found.Pnp3316.nsub_le
#print axioms Found.Pnp3316.len_restB
#print axioms Found.Pnp3316.len_seedsCB
#print axioms Found.Pnp3316.stB_ar
#print axioms Found.Pnp3316.stB_len
#print axioms Found.Pnp3316.cf_seedsB
