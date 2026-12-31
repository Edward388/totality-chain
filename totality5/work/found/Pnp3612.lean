/-
  T330 piece 3612. found/Pnp3612 -- H67 route (i), step 8f-7r (path P6): the seedless count of a candidate as one program.
  The round of the decider counts, for a candidate, the levels m < M whose seedless test says yes. The shared context
  cSP (Pnp3379) holds the fields of the test input that depend only on the pair list P (with the candidate's pair appended); the
  level item iP m holds the level, the hash input length, the seed length lw and the padding. bldP rebuilds the honest
  input hon of Pnp3606 from the two (bldP_val), so mapping the bit [Phi (bldP e)] over the level items is one program
  under NPinP (a theorem hypothesis, never an axiom; cf_cntP) whose value is the unary count (cntP_val, cnt_key). With the pair-adding map bldC of Pnp3382 the count of one candidate is one
  program on candidate inputs (cf_cntPC), and its value is exactly the count the seedless rounds use (cntPC_val).
    * RnF, iP, bldP, cf_bldP, bldP_val, hP, cf_hP, d0P, cntP, cf_cntP, rm_cntP, cntP_val, cnt_key, CandP,
      cntPC, cf_cntPC, cntPC_val.
  CIC dependence: none.
-/
import found.Pnp3610
import found.Pnp3382
namespace Found.Pnp3612
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Owf304 (popc cf_popc)
open Found.Pnp2181 (fldT cf_fldT fldT_enc0 fldT_encS)
open Found.Pnp1001 (mapR RM mapR_val cf_mapR)
open Found.Pnp3035 (NPinP)
open Found.Pnp3037 (mapB)
open Found.Pnp2646 (cntB)
open Found.Pnp3112 (seedL)
open Found.Pnp3605 (Phi)
open Found.Pnp3606 (hon)
open Found.Pnp3610 (lwF tstPhi)
open Found.Pnp3377 (cf_pp)
open Found.Pnp3379 (cSP)

/-- the padding length at level m. -/
def RnF (l L m : Nat) : Nat := (lwF l L m + 1) * lwF l L m

/-- the item of level m. -/
def iP (L l m : Nat) : List Bool :=
  enc (tr m) (enc (tr (m * (l * L + 1))) (enc (tr (lwF l L m)) (enc (enc (tr (RnF l L m)) (tr (RnF l L m))) [])))

/-- rebuild the honest input from the context and the item. -/
def bldP (e : List Bool) : List Bool :=
  enc (fldT 1 (fldT 0 e)) (enc (fldT 2 (fldT 0 e)) (enc (fldT 3 (fldT 0 e)) (enc (fldT 4 (fldT 0 e))
    (enc (fldT 0 (fldT 1 e)) (enc (fldT 1 (fldT 1 e)) (enc (fldT 2 (fldT 1 e)) (fldT 3 (fldT 1 e))))))))

theorem cf_bldP : CompF (fun _ => True) bldP :=
  cf_cons2 _ _ _ (cf_pp 1 0) (cf_cons2 _ _ _ (cf_pp 2 0) (cf_cons2 _ _ _ (cf_pp 3 0) (cf_cons2 _ _ _ (cf_pp 4 0)
    (cf_cons2 _ _ _ (cf_pp 0 1) (cf_cons2 _ _ _ (cf_pp 1 1) (cf_cons2 _ _ _ (cf_pp 2 1) (cf_pp 3 1)))))))

theorem bldP_val (n L l hh m : Nat) (P : List (Prod (List Bool) Bool)) :
    bldP (enc (cSP n L l hh P) (enc (iP L l m) [])) =
      hon l L n m (enc (tr P.length) (Found.Pnp2629.pchain P)) (false :: Found.Pnp2654.zs (l * L))
        (enc (tr (RnF l L m)) (tr (RnF l L m))) := by
  have c0 : fldT 0 (enc (cSP n L l hh P) (enc (iP L l m) [])) = cSP n L l hh P := fldT_enc0 _ _
  have c1 : fldT 1 (enc (cSP n L l hh P) (enc (iP L l m) [])) = iP L l m := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have h1 : fldT 1 (cSP n L l hh P) = tr (l * L) := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have h2 : fldT 2 (cSP n L l hh P) = tr l := (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))
  have h3 : fldT 3 (cSP n L l hh P) = enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (Found.Pnp2629.pchain P))) :=
    (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)))
  have h4 : fldT 4 (cSP n L l hh P) = false :: Found.Pnp2654.zs (l * L) :=
    (fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))))
  have g0 : fldT 0 (iP L l m) = tr m := fldT_enc0 _ _
  have g1 : fldT 1 (iP L l m) = tr (m * (l * L + 1)) := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have g2 : fldT 2 (iP L l m) = tr (lwF l L m) := (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))
  have g3 : fldT 3 (iP L l m) = enc (tr (RnF l L m)) (tr (RnF l L m)) :=
    (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)))
  unfold bldP
  rw [c0, c1, h1, h2, h3, h4, g0, g1, g2, g3]
  rfl

/-- the bit of one level item. -/
def hP (e : List Bool) : List Bool := [Phi (bldP e)]

theorem cf_hP (hp : NPinP) : CompF (fun _ => True) hP :=
  cf_comp (fun _ => True) Found.Pnp267.T bldP (fun z => [Phi z]) cf_bldP (Found.Pnp3605.bf_Phi hp) (fun _ _ => True.intro)

/-- the default item. -/
def d0P : List Bool := iP 0 0 0

/-- the unary count of yes levels. -/
def cntP (w : List Bool) : List Bool := tr (popc (mapR hP d0P w))

/-- **the seedless count over the level items is one program under NPinP.** -/
theorem cf_cntP (hp : NPinP) (Bh : Found.Pnp3.PE) : CompF (RM (fun _ => True) (fun _ => True) hP Bh) cntP :=
  cf_comp (RM (fun _ => True) (fun _ => True) hP Bh) (fun _ => True) (mapR hP d0P) (fun v => tr (popc v))
    (cf_mapR hP d0P (fun _ => True) (fun _ => True) Bh (cf_hP hp) (Found.Pnp271.cf_const _ d0P) (fun _ _ => True.intro))
    (cf_popc _) (fun _ _ => True.intro)

theorem rm_cntP (c : List Bool) (xs : List (List Bool)) :
    RM (fun _ => True) (fun _ => True) hP (.c 1) (enc c (enc (cList (fun y => y) xs) [])) :=
  ⟨c, xs, rfl, True.intro, fun _ _ => True.intro, fun _ _ => Nat.le_refl 1⟩

theorem cntP_val (c : List Bool) (xs : List (List Bool)) :
    cntP (enc c (enc (cList (fun y => y) xs) [])) = tr (popc (mapB (fun x => Phi (bldP (enc c (enc x [])))) xs)) := by
  unfold cntP
  rw [mapR_val]
  show tr (popc (Found.Pnp1001.catM (fun x => [Phi (bldP (enc c (enc x [])))]) xs)) = _
  rw [Found.Pnp3037.catM_one (fun x => Phi (bldP (enc c (enc x []))))]

/-- **the program counts the levels whose seedless test on the honest input says yes.** -/
theorem cnt_key (n L l hh M : Nat) (P : List (Prod (List Bool) Bool)) :
    cntP (enc (cSP n L l hh P) (enc (cList (fun y => y) (seedL (iP L l) M)) [])) =
      tr (cntB (fun m => Phi (hon l L n m (enc (tr P.length) (Found.Pnp2629.pchain P)) (false :: Found.Pnp2654.zs (l * L))
        (enc (tr (RnF l L m)) (tr (RnF l L m))))) M) := by
  rw [cntP_val, Found.Pnp3379.popc_cntL, Found.Pnp3112.cntL_seed]
  exact congrArg tr (Found.Pnp2685.cntB_congr _ _ M (fun m _ => congrArg Phi (bldP_val n L l hh m P)))

/-- a candidate input: context, pair code, and the coded level items. -/
def CandP (e : List Bool) : Prop :=
  Exists fun C : List Bool => Exists fun pc : List Bool => Exists fun xs : List (List Bool) =>
    e = enc C (enc pc (enc (cList (fun y => y) xs) []))

/-- the seedless count of one candidate. -/
def cntPC (e : List Bool) : List Bool := cntP (Found.Pnp3382.bldC e)

/-- **under NPinP, the seedless count of a candidate is one program.** -/
theorem cf_cntPC (hp : NPinP) : CompF CandP cntPC :=
  cf_comp CandP _ Found.Pnp3382.bldC cntP (Found.Owf219.cf_mono _ _ _ Found.Pnp3382.cf_bldC (fun _ _ => True.intro))
    (cf_cntP hp (.c 1)) (fun e he => by
      have ⟨C, pc, xs, h⟩ := he
      rw [h, Found.Pnp3382.bldC_val]
      exact rm_cntP _ xs)

/-- **its value: for the pairs of a table at the points q.1 and the candidate y, the count of the seedless rounds.** -/
theorem cntPC_val (n L l hh M : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (y : List Bool) :
    cntPC (enc (cSP n L l hh (Found.Pnp2673.pairsOf f ps)) (enc (enc y [f y]) (enc (cList (fun x => x) (seedL (iP L l) M)) []))) =
      tr (cntB (fun m => cond (Nat.ble (m + 1) M) (tstPhi n L l f (ps, y) m) false) M) := by
  unfold cntPC
  rw [Found.Pnp3382.bldC_val, Found.Pnp3381.addP_val, cnt_key]
  exact congrArg tr (Found.Pnp2685.cntB_congr _ _ M (fun m hm => by
    rw [Found.Owf49.ble_true_of_le (m + 1) M hm]
    show Phi _ = Phi _
    rw [← Found.Pnp3370.pairs_snoc f y ps]
    rfl))

end Found.Pnp3612

#print axioms Found.Pnp3612.cf_bldP
#print axioms Found.Pnp3612.bldP_val
#print axioms Found.Pnp3612.cf_hP
#print axioms Found.Pnp3612.cf_cntP
#print axioms Found.Pnp3612.rm_cntP
#print axioms Found.Pnp3612.cntP_val
#print axioms Found.Pnp3612.cnt_key
#print axioms Found.Pnp3612.cf_cntPC
#print axioms Found.Pnp3612.cntPC_val
