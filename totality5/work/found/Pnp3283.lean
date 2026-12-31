/-
  T330 piece 3283. found/Pnp3283 -- H67 route (i), MagU piece U3c-2: cutting the seed bits into words. chunkA w N r acc
  takes N words of length w off the front of r, putting each in front of acc; restA w N r is what is left. On states
  cS w r acc = enc (tr w) (enc r acc) the step cStep does one cut (cStep_val), i steps give
  cS w (restA w i r) (chunkA w i r acc) (iter_c), and starting from a word-list code the result is again a word-list
  code (chunk_cl). Every state has length at most 8|z| + 4 when w, N, |r| <= |z| (stC_len), so chunkA w N s [] is one
  program (cf_chunk).
    * chunkA, restA, cS, SC, cStep, cf_cStep, cStep_val, iter_c, chunk_cl, len_chunkA, len_restA, BC, stC_len,
      cf_chunk.
  CIC dependence: none.
-/
import found.Pnp3281
import found.Pnp3254
import found.Owf159
namespace Found.Pnp3283
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp3 (PE pe)
open Found.Owf37 (tk dp tk_dp)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf215 (iterL)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Pnp271 (cf_const)
open Found.Pnp614 (cList)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)

/-- N words of length w taken off the front of r, each put in front of acc. -/
def chunkA (w : Nat) : Nat -> List Bool -> List Bool -> List Bool
  | 0, _, acc => acc
  | N + 1, r, acc => chunkA w N (dp w r) (enc (tk w r) acc)

/-- what is left after N cuts. -/
def restA (w : Nat) : Nat -> List Bool -> List Bool
  | 0, r => r
  | N + 1, r => restA w N (dp w r)

def cS (w : Nat) (r acc : List Bool) : List Bool := enc (tr w) (enc r acc)

def SC (st : List Bool) : Prop :=
  Exists fun w : Nat => Exists fun r : List Bool => Exists fun acc : List Bool => st = cS w r acc

/-- one cut. -/
def cStep (st : List Bool) : List Bool :=
  enc (fET st) (enc (dp (fET st).length (fET (sET st))) (enc (tk (fET st).length (fET (sET st))) (sET (sET st))))

theorem cf_cStep : CompF SC cStep := by
  have cF : CompF SC fET := cf_mono _ SC fET cf_fET (fun _ _ => True.intro)
  have cS2 : CompF SC sET := cf_mono _ SC sET cf_sET (fun _ _ => True.intro)
  have cFS : CompF SC (fun st => fET (sET st)) := cf_comp SC (fun _ => True) sET fET cS2 cf_fET (fun _ _ => True.intro)
  have cSS : CompF SC (fun st => sET (sET st)) := cf_comp SC (fun _ => True) sET sET cS2 cf_sET (fun _ _ => True.intro)
  have hk : forall st, SC st -> fET st = tr (fET st).length := fun st hs =>
    match hs with
    | ⟨w, r, acc, e⟩ => by rw [e]; show fET (enc (tr w) (enc r acc)) = tr (fET (enc (tr w) (enc r acc))).length; rw [fET_enc, tr_len]
  have cD := cf_dp2 SC fET (fun st => fET (sET st)) cF cFS (fun st => (fET st).length) hk
  have cT := cf_tk2 SC fET (fun st => fET (sET st)) cF cFS (fun st => (fET st).length) hk
  exact cf_cons2 SC _ _ cF (cf_cons2 SC _ _ cD (cf_cons2 SC _ _ cT cSS))

theorem cStep_val (w : Nat) (r acc : List Bool) : cStep (cS w r acc) = cS w (dp w r) (enc (tk w r) acc) := by
  show enc (fET (enc (tr w) (enc r acc))) (enc (dp (fET (enc (tr w) (enc r acc))).length (fET (sET (enc (tr w) (enc r acc)))))
    (enc (tk (fET (enc (tr w) (enc r acc))).length (fET (sET (enc (tr w) (enc r acc))))) (sET (sET (enc (tr w) (enc r acc)))))) = _
  rw [fET_enc, sET_enc, fET_enc, sET_enc, tr_len]
  rfl

/-- **i cuts.** -/
theorem iter_c (w : Nat) : forall (i : Nat) (r acc : List Bool),
    iterL cStep i (cS w r acc) = cS w (restA w i r) (chunkA w i r acc)
  | 0, _, _ => rfl
  | i + 1, r, acc => by
    show iterL cStep i (cStep (cS w r acc)) = cS w (restA w i (dp w r)) (chunkA w i (dp w r) (enc (tk w r) acc))
    rw [cStep_val]
    exact iter_c w i (dp w r) (enc (tk w r) acc)

/-- **the result is a word-list code.** -/
theorem chunk_cl (w : Nat) : forall (N : Nat) (r : List Bool) (ws : List (List Bool)),
    Exists fun ws' : List (List Bool) => chunkA w N r (cList (fun x => x) ws) = cList (fun x => x) ws'
  | 0, _, ws => ⟨ws, rfl⟩
  | N + 1, r, ws => chunk_cl w N (dp w r) (tk w r :: ws)

theorem len_chunkA (w : Nat) : forall (i : Nat) (r acc : List Bool),
    (chunkA w i r acc).length <= acc.length + 2 * r.length + 2 * i
  | 0, _, acc => Nat.le_add_right _ _
  | i + 1, r, acc => by
    show (chunkA w i (dp w r) (enc (tk w r) acc)).length <= acc.length + 2 * r.length + 2 * (i + 1)
    have h := len_chunkA w i (dp w r) (enc (tk w r) acc)
    rw [enc_len] at h
    have e := Found.Owf159.tkdp_len w r
    have q : (tk w r).length + (tk w r).length + 2 + acc.length + 2 * (dp w r).length + 2 * i =
        acc.length + 2 * ((tk w r).length + (dp w r).length) + 2 * (i + 1) := by lib_nat
    rw [q, e] at h
    exact h

theorem len_restA (w : Nat) : forall (i : Nat) (r : List Bool), (restA w i r).length <= r.length
  | 0, _ => Nat.le_refl _
  | i + 1, r => Nat.le_trans (len_restA w i (dp w r)) (by
      have e := Found.Owf159.tkdp_len w r
      rw [<- e]
      exact Nat.le_add_left _ _)

/-- the trajectory polynomial 8x + 4. -/
def BC : PE := .add (.mul (.c 8) .x) (.c 4)

theorem stC_ar (w a b i x : Nat) (hw : w <= x) (ha : a <= x) (hb : b <= x) (hi : i <= x) :
    w + w + 2 + (a + a + 2 + (0 + 2 * b + 2 * i)) <= 8 * x + 4 := by
  have e : 8 * x + 4 = x + x + 2 + (x + x + 2 + (0 + 2 * x + 2 * x)) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hw hw) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2)
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hb) 0) (Nat.mul_le_mul_left 2 hi)))

/-- **every state is short and a cut state.** -/
theorem stC_len (w N x : Nat) (r : List Bool) (hw : w <= x) (hr : r.length <= x) (hN : N <= x) (i : Nat) (hi : i <= N) :
    SC (iterL cStep i (cS w r [])) /\ (iterL cStep i (cS w r [])).length <= pe BC x := by
  rw [iter_c w i r []]
  refine ⟨⟨w, _, _, rfl⟩, ?_⟩
  show (enc (tr w) (enc (restA w i r) (chunkA w i r []))).length <= 8 * x + 4
  rw [enc_len, enc_len, tr_len]
  have h1 := len_chunkA w i r []
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left h1 _) _)
    (stC_ar w (restA w i r).length r.length i x hw (Nat.le_trans (len_restA w i r) hr) hr (Nat.le_trans hi hN))

/-- **cutting the seed bits is one program.** -/
theorem cf_chunk (R : List Bool -> Prop) (wf sf Nf : List Bool -> List Bool) (wz Nz : List Bool -> Nat)
    (cw : CompF R wf) (cs : CompF R sf) (cN : CompF R Nf)
    (hw : forall z, R z -> wf z = tr (wz z)) (hN : forall z, R z -> Nf z = tr (Nz z))
    (bw : forall z, R z -> wz z <= z.length) (bs : forall z, R z -> (sf z).length <= z.length)
    (bN : forall z, R z -> Nz z <= z.length) :
    CompF R (fun z => chunkA (wz z) (Nz z) (sf z) []) := by
  have c0 : CompF R (fun z => enc (wf z) (enc (sf z) [])) := cf_cons2 R _ _ cw (cf_cons2 R _ _ cs (cf_const R []))
  have cI : CompF R (fun z => iterL cStep (Nz z) (enc (wf z) (enc (sf z) []))) :=
    Found.Owf229.cf_iterG R SC cStep (fun z => enc (wf z) (enc (sf z) [])) Nf Nz cf_cStep c0 cN hN BC
      (fun z hz i hi => by
        rw [hw z hz]
        exact stC_len (wz z) (Nz z) z.length (sf z) (bw z hz) (bs z hz) (bN z hz) i (Nat.le_of_lt hi))
  have cO : CompF R (fun z => sET (sET (iterL cStep (Nz z) (enc (wf z) (enc (sf z) []))))) :=
    cf_comp R (fun _ => True) (fun z => iterL cStep (Nz z) (enc (wf z) (enc (sf z) []))) (fun y => sET (sET y)) cI
      (cf_comp (fun _ => True) (fun _ => True) sET sET cf_sET cf_sET (fun _ _ => True.intro)) (fun _ _ => True.intro)
  exact cf_ext R _ _ cO (fun z hz => by
    rw [hw z hz]
    show chunkA (wz z) (Nz z) (sf z) [] = sET (sET (iterL cStep (Nz z) (cS (wz z) (sf z) [])))
    rw [iter_c]
    show chunkA (wz z) (Nz z) (sf z) [] = sET (sET (enc (tr (wz z)) (enc (restA (wz z) (Nz z) (sf z)) (chunkA (wz z) (Nz z) (sf z) []))))
    rw [sET_enc, sET_enc])

end Found.Pnp3283

#print axioms Found.Pnp3283.cf_cStep
#print axioms Found.Pnp3283.cStep_val
#print axioms Found.Pnp3283.iter_c
#print axioms Found.Pnp3283.chunk_cl
#print axioms Found.Pnp3283.len_chunkA
#print axioms Found.Pnp3283.len_restA
#print axioms Found.Pnp3283.stC_ar
#print axioms Found.Pnp3283.stC_len
#print axioms Found.Pnp3283.cf_chunk
