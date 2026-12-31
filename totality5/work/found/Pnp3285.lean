/-
  T330 piece 3285. found/Pnp3285 -- H67 route (i), MagU piece U3c-3: the seed list of all rounds from seed bits.
  seedsA A w a R r acc cuts R blocks of length A off r; each block is cut into a words of length w (chunkA of Pnp3283)
  and put in front of acc. Every entry of the result is a word-list code (seedsA_cl), and the result has R more entries
  than acc (len_seedsA). On states dS A w a r acc = enc (tr A) (enc (tr w) (enc (tr a) (enc r acc))) the step dStep
  does one block (dStep_val, iter_d); every state has length at most 8|z|^2 + 10|z| + 8 when A, w, a, R, |r| <= |z|
  (stD_len), so the code of seedsA A w a R s [] is one program (cf_seeds).
    * AllCL, allCL_cons, seedsA, seedsA_cl, len_seedsA, dS, SD, dS_A, dS_w, dS_a, dS_r, dS_acc, le_snd, dStep,
      cf_dStep, dStep_val, iter_d, len_seedsC, BD, stD_ar, stD_len, cf_seeds.
  CIC dependence: none.
-/
import found.Pnp3283
import found.Pnp983
namespace Found.Pnp3285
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
open Found.Pnp3160 (selS)
open Found.Pnp3283 (chunkA chunk_cl len_chunkA cf_chunk)

/-- every entry is a word-list code. -/
def AllCL (l : List (List Bool)) : Prop :=
  forall m, m < l.length -> Exists fun ws : List (List Bool) => selS l m = cList (fun x => x) ws

theorem allCL_cons (x : List Bool) (l : List (List Bool)) (hx : Exists fun ws : List (List Bool) => x = cList (fun x => x) ws)
    (hl : AllCL l) : AllCL (x :: l) := fun m hm =>
  match m with
  | 0 => hx
  | k + 1 => hl k (Nat.lt_of_succ_lt_succ hm)

/-- R blocks of length A, each cut into a words of length w, put in front of acc. -/
def seedsA (A w a : Nat) : Nat -> List Bool -> List (List Bool) -> List (List Bool)
  | 0, _, acc => acc
  | R + 1, r, acc => seedsA A w a R (dp A r) (chunkA w a (tk A r) [] :: acc)

theorem seedsA_cl (A w a : Nat) : forall (R : Nat) (r : List Bool) (acc : List (List Bool)), AllCL acc ->
    AllCL (seedsA A w a R r acc)
  | 0, _, _, h => h
  | R + 1, r, acc, h => seedsA_cl A w a R (dp A r) _ (allCL_cons _ acc (chunk_cl w a (tk A r) []) h)

theorem len_seedsA (A w a : Nat) : forall (R : Nat) (r : List Bool) (acc : List (List Bool)),
    (seedsA A w a R r acc).length = R + acc.length
  | 0, _, acc => (Nat.zero_add _).symm
  | R + 1, r, acc => by
    show (seedsA A w a R (dp A r) (chunkA w a (tk A r) [] :: acc)).length = R + 1 + acc.length
    rw [len_seedsA A w a R (dp A r)]
    show R + (acc.length + 1) = R + 1 + acc.length
    rw [Nat.add_comm acc.length 1, Nat.add_assoc]

def dS (A w a : Nat) (r acc : List Bool) : List Bool := enc (tr A) (enc (tr w) (enc (tr a) (enc r acc)))

def SD (st : List Bool) : Prop :=
  Exists fun A : Nat => Exists fun w : Nat => Exists fun a : Nat => Exists fun r : List Bool =>
    Exists fun acc : List Bool => st = dS A w a r acc

section
variable (A w a : Nat) (r acc : List Bool)
theorem dS_A : fET (dS A w a r acc) = tr A := fET_enc _ _
theorem dS_w : fET (sET (dS A w a r acc)) = tr w := by
  show fET (sET (enc (tr A) (enc (tr w) (enc (tr a) (enc r acc))))) = tr w
  rw [sET_enc, fET_enc]
theorem dS_a : fET (sET (sET (dS A w a r acc))) = tr a := by
  show fET (sET (sET (enc (tr A) (enc (tr w) (enc (tr a) (enc r acc)))))) = tr a
  rw [sET_enc, sET_enc, fET_enc]
theorem dS_r : fET (sET (sET (sET (dS A w a r acc)))) = r := by
  show fET (sET (sET (sET (enc (tr A) (enc (tr w) (enc (tr a) (enc r acc))))))) = r
  rw [sET_enc, sET_enc, sET_enc, fET_enc]
theorem dS_acc : sET (sET (sET (sET (dS A w a r acc)))) = acc := by
  show sET (sET (sET (sET (enc (tr A) (enc (tr w) (enc (tr a) (enc r acc))))))) = acc
  rw [sET_enc, sET_enc, sET_enc, sET_enc]
end

theorem le_snd (x y : List Bool) : y.length <= (enc x y).length := by
  rw [enc_len]
  exact Nat.le_add_left _ _

def gR (st : List Bool) : List Bool := fET (sET (sET (sET st)))

/-- one block. -/
def dStep (st : List Bool) : List Bool :=
  enc (fET st) (enc (fET (sET st)) (enc (fET (sET (sET st))) (enc (dp (fET st).length (gR st))
    (enc (chunkA (fET (sET st)).length (fET (sET (sET st))).length (tk (fET st).length (gR st)) [])
      (sET (sET (sET (sET st))))))))

theorem cS1 (P : List Bool -> Prop) (f : List Bool -> List Bool) (c : CompF P f) : CompF P (fun st => sET (f st)) :=
  cf_comp P (fun _ => True) f sET c cf_sET (fun _ _ => True.intro)

theorem cF1 (P : List Bool -> Prop) (f : List Bool -> List Bool) (c : CompF P f) : CompF P (fun st => fET (f st)) :=
  cf_comp P (fun _ => True) f fET c cf_fET (fun _ _ => True.intro)

theorem cf_dStep : CompF SD dStep := by
  have cI : CompF SD (fun st => st) := Found.Owf219.cf_id SD
  have cA : CompF SD fET := cF1 SD _ cI
  have cW : CompF SD (fun st => fET (sET st)) := cF1 SD _ (cS1 SD _ cI)
  have cAa : CompF SD (fun st => fET (sET (sET st))) := cF1 SD _ (cS1 SD _ (cS1 SD _ cI))
  have cR : CompF SD gR := cF1 SD _ (cS1 SD _ (cS1 SD _ (cS1 SD _ cI)))
  have cAc : CompF SD (fun st => sET (sET (sET (sET st)))) := cS1 SD _ (cS1 SD _ (cS1 SD _ (cS1 SD _ cI)))
  have hk : forall st, SD st -> fET st = tr (fET st).length := fun st hs =>
    match hs with
    | ⟨A, w, a, r, acc, e⟩ => by rw [e, dS_A, tr_len]
  have cD := cf_dp2 SD fET gR cA cR (fun st => (fET st).length) hk
  have cT := cf_tk2 SD fET gR cA cR (fun st => (fET st).length) hk
  have cC := cf_chunk SD (fun st => fET (sET st)) (fun st => tk (fET st).length (gR st)) (fun st => fET (sET (sET st)))
    (fun st => (fET (sET st)).length) (fun st => (fET (sET (sET st))).length) cW cT cAa
    (fun st hs => match hs with | ⟨A, w, a, r, acc, e⟩ => by rw [e, dS_w, tr_len])
    (fun st hs => match hs with | ⟨A, w, a, r, acc, e⟩ => by rw [e, dS_a, tr_len])
    (fun st hs => match hs with
      | ⟨A, w, a, r, acc, e⟩ => by
        rw [e, dS_w, tr_len]
        show w <= (enc (tr A) (enc (tr w) (enc (tr a) (enc r acc)))).length
        have h := Found.Pnp983.le_enc (tr w) (enc (tr a) (enc r acc))
        rw [tr_len] at h
        exact Nat.le_trans h (le_snd _ _))
    (fun st hs => match hs with
      | ⟨A, w, a, r, acc, e⟩ => by
        rw [e]
        show (tk (fET (dS A w a r acc)).length (gR (dS A w a r acc))).length <= (dS A w a r acc).length
        have h1 : (tk (fET (dS A w a r acc)).length (gR (dS A w a r acc))).length <= (gR (dS A w a r acc)).length := by
          have q := Found.Owf159.tkdp_len (fET (dS A w a r acc)).length (gR (dS A w a r acc))
          rw [<- q]
          exact Nat.le_add_right _ _
        have h2 : (gR (dS A w a r acc)).length <= (dS A w a r acc).length := by
          show (fET (sET (sET (sET (dS A w a r acc))))).length <= (enc (tr A) (enc (tr w) (enc (tr a) (enc r acc)))).length
          rw [dS_r]
          exact Nat.le_trans (Found.Pnp983.le_enc r acc) (Nat.le_trans (le_snd _ _) (Nat.le_trans (le_snd _ _) (le_snd _ _)))
        exact Nat.le_trans h1 h2)
    (fun st hs => match hs with
      | ⟨A, w, a, r, acc, e⟩ => by
        rw [e, dS_a, tr_len]
        show a <= (enc (tr A) (enc (tr w) (enc (tr a) (enc r acc)))).length
        have h := Found.Pnp983.le_enc (tr a) (enc r acc)
        rw [tr_len] at h
        exact Nat.le_trans h (Nat.le_trans (le_snd _ _) (le_snd _ _)))
  exact cf_cons2 SD _ _ cA (cf_cons2 SD _ _ cW (cf_cons2 SD _ _ cAa (cf_cons2 SD _ _ cD (cf_cons2 SD _ _ cC cAc))))

theorem dStep_val (A w a : Nat) (r acc : List Bool) :
    dStep (dS A w a r acc) = dS A w a (dp A r) (enc (chunkA w a (tk A r) []) acc) := by
  show enc (fET (dS A w a r acc)) (enc (fET (sET (dS A w a r acc))) (enc (fET (sET (sET (dS A w a r acc))))
    (enc (dp (fET (dS A w a r acc)).length (gR (dS A w a r acc)))
      (enc (chunkA (fET (sET (dS A w a r acc))).length (fET (sET (sET (dS A w a r acc)))).length
        (tk (fET (dS A w a r acc)).length (gR (dS A w a r acc))) []) (sET (sET (sET (sET (dS A w a r acc))))))))) = _
  have hr : gR (dS A w a r acc) = r := dS_r A w a r acc
  rw [dS_A, dS_w, dS_a, hr, dS_acc, tr_len, tr_len, tr_len]
  rfl

/-- **i blocks.** -/
theorem iter_d (A w a : Nat) : forall (i : Nat) (r : List Bool) (l : List (List Bool)),
    iterL dStep i (dS A w a r (cList (fun x => x) l)) =
      dS A w a (Found.Pnp3283.restA A i r) (cList (fun x => x) (seedsA A w a i r l))
  | 0, _, _ => rfl
  | i + 1, r, l => by
    show iterL dStep i (dStep (dS A w a r (cList (fun x => x) l))) =
      dS A w a (Found.Pnp3283.restA A i (dp A r)) (cList (fun x => x) (seedsA A w a i (dp A r) (chunkA w a (tk A r) [] :: l)))
    rw [dStep_val]
    exact iter_d A w a i (dp A r) (chunkA w a (tk A r) [] :: l)

theorem len_seedsC (A w a : Nat) : forall (i : Nat) (r : List Bool) (l : List (List Bool)),
    (cList (fun x => x) (seedsA A w a i r l)).length <= (cList (fun x => x) l).length + i * (4 * r.length + 4 * a + 2)
  | 0, _, l => Nat.le_add_right _ _
  | i + 1, r, l => by
    show (cList (fun x => x) (seedsA A w a i (dp A r) (chunkA w a (tk A r) [] :: l))).length <=
      (cList (fun x => x) l).length + (i + 1) * (4 * r.length + 4 * a + 2)
    have h := len_seedsC A w a i (dp A r) (chunkA w a (tk A r) [] :: l)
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

/-- the trajectory polynomial 8x^2 + 10x + 8. -/
def BD : PE := .add (.mul (.mul (.c 8) .x) .x) (.add (.mul (.c 10) .x) (.c 8))

theorem stD_ar (A w a b c i x : Nat) (hA : A <= x) (hw : w <= x) (ha : a <= x) (hb : b <= x) (hc : c <= x) (hi : i <= x) :
    A + A + 2 + (w + w + 2 + (a + a + 2 + (b + b + 2 + (0 + i * (4 * c + 4 * a + 2))))) <= 8 * x * x + (10 * x + 8) := by
  have m : i * (4 * c + 4 * a + 2) <= x * (4 * x + 4 * x + 2) :=
    Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 4 hc) (Nat.mul_le_mul_left 4 ha)) 2)
  have e : 8 * x * x + (10 * x + 8) = x + x + 2 + (x + x + 2 + (x + x + 2 + (x + x + 2 + (0 + x * (4 * x + 4 * x + 2))))) := by
    lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hA hA) 2) (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add hw hw) 2) (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add hb hb) 2) (Nat.add_le_add_left m 0))))

/-- **every state is a block state and short.** -/
theorem stD_len (A w a R x : Nat) (s : List Bool) (hA : A <= x) (hw : w <= x) (ha : a <= x) (hR : R <= x)
    (hs : s.length <= x) (i : Nat) (hi : i <= R) :
    SD (iterL dStep i (dS A w a s [])) /\ (iterL dStep i (dS A w a s [])).length <= pe BD x := by
  have it := iter_d A w a i s []
  have e0 : dS A w a s [] = dS A w a s (cList (fun x => x) ([] : List (List Bool))) := rfl
  rw [e0, it]
  refine ⟨⟨A, w, a, _, _, rfl⟩, ?_⟩
  show (enc (tr A) (enc (tr w) (enc (tr a) (enc (Found.Pnp3283.restA A i s)
    (cList (fun x => x) (seedsA A w a i s [])))))).length <= 8 * x * x + (10 * x + 8)
  rw [enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len]
  have h1 := len_seedsC A w a i s []
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h1 _) _) _) _)
    (stD_ar A w a (Found.Pnp3283.restA A i s).length s.length i x hA hw ha
      (Nat.le_trans (Found.Pnp3283.len_restA A i s) hs) hs (Nat.le_trans hi hR))

/-- **the seed list of all rounds is one program.** -/
theorem cf_seeds (R : List Bool -> Prop) (Af wf af Rf sf : List Bool -> List Bool) (Az wz az Rz : List Bool -> Nat)
    (cA : CompF R Af) (cw : CompF R wf) (ca : CompF R af) (cR : CompF R Rf) (cs : CompF R sf)
    (hA : forall z, R z -> Af z = tr (Az z)) (hw : forall z, R z -> wf z = tr (wz z)) (ha : forall z, R z -> af z = tr (az z))
    (hR : forall z, R z -> Rf z = tr (Rz z))
    (bA : forall z, R z -> Az z <= z.length) (bw : forall z, R z -> wz z <= z.length) (ba : forall z, R z -> az z <= z.length)
    (bR : forall z, R z -> Rz z <= z.length) (bs : forall z, R z -> (sf z).length <= z.length) :
    CompF R (fun z => cList (fun x => x) (seedsA (Az z) (wz z) (az z) (Rz z) (sf z) [])) := by
  have c0 : CompF R (fun z => enc (Af z) (enc (wf z) (enc (af z) (enc (sf z) [])))) :=
    cf_cons2 R _ _ cA (cf_cons2 R _ _ cw (cf_cons2 R _ _ ca (cf_cons2 R _ _ cs (cf_const R []))))
  have cI : CompF R (fun z => iterL dStep (Rz z) (enc (Af z) (enc (wf z) (enc (af z) (enc (sf z) []))))) :=
    Found.Owf229.cf_iterG R SD dStep _ Rf Rz cf_dStep c0 cR hR BD
      (fun z hz i hi => by
        rw [hA z hz, hw z hz, ha z hz]
        exact stD_len (Az z) (wz z) (az z) (Rz z) z.length (sf z) (bA z hz) (bw z hz) (ba z hz) (bR z hz) (bs z hz) i
          (Nat.le_of_lt hi))
  have cO : CompF R (fun z => sET (sET (sET (sET (iterL dStep (Rz z) (enc (Af z) (enc (wf z) (enc (af z) (enc (sf z) []))))))))) :=
    cS1 R _ (cS1 R _ (cS1 R _ (cS1 R _ cI)))
  exact cf_ext R _ _ cO (fun z hz => by
    rw [hA z hz, hw z hz, ha z hz]
    have e0 : enc (tr (Az z)) (enc (tr (wz z)) (enc (tr (az z)) (enc (sf z) []))) =
        dS (Az z) (wz z) (az z) (sf z) (cList (fun x => x) ([] : List (List Bool))) := rfl
    rw [e0, iter_d, dS_acc])

end Found.Pnp3285

#print axioms Found.Pnp3285.allCL_cons
#print axioms Found.Pnp3285.seedsA_cl
#print axioms Found.Pnp3285.len_seedsA
#print axioms Found.Pnp3285.dS_A
#print axioms Found.Pnp3285.dS_w
#print axioms Found.Pnp3285.dS_a
#print axioms Found.Pnp3285.dS_r
#print axioms Found.Pnp3285.dS_acc
#print axioms Found.Pnp3285.le_snd
#print axioms Found.Pnp3285.cS1
#print axioms Found.Pnp3285.cF1
#print axioms Found.Pnp3285.cf_dStep
#print axioms Found.Pnp3285.dStep_val
#print axioms Found.Pnp3285.iter_d
#print axioms Found.Pnp3285.len_seedsC
#print axioms Found.Pnp3285.stD_ar
#print axioms Found.Pnp3285.stD_len
#print axioms Found.Pnp3285.cf_seeds
