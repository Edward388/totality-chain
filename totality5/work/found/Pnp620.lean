/-
  T330 piece 620. found/Pnp620 -- the first open clause of a CNF under the cell code is computed
  (route W, algorithmic side: Pnp327.firstOpen as a loop on codes).

  A CNF is coded by Pnp614.cF, an optional clause by foC (none: empty; some C: true :: cCl C). The
  loop state enc r (enc f (enc x [])) holds the answer r so far, the rest f of the CNF code and the
  cell code x. One step (gF) tests the first clause by Pnp619.clF and keeps r unless r is empty,
  the clause exists (the rest is nonempty) and is not satisfied; then r becomes the clause. The
  choice is Pnp241.selE (Owf283.cf_selS) on the length of r ++ (test ++ end mark). gF is computed
  (cf_gF); running it |code| times from r = [] gives foF, computed on all inputs
  enc (cF F) (enc x []) (cf_foF), and on the cell code of rho over n > all variables of F its value
  is foC (firstOpen rho F) (foF_val).
    * foC, hdF, hF, sF, eF, xF, gF, stF, SF, RF, AllF, foF;
    * dpn, i0, dpe, pos2, pos3, sel_or, fET_F, gF_gen, gF_nil, gF_cons, i1, i2, len_x, iter_form,
      stF_len, cf_gF, cf_foF, nil_fixF, some_run, none_sat, none_open, iter_val, len_cF, foF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp619
import found.Pnp241
import lib.Semi

namespace Found.Pnp620

open Found.RootComp (Lit Clause CNF)
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf215 (iterL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono cf_pair cf_id IsE IsE2 fE sE cf_fst fE_enc sE_enc)
open Found.Owf221 (IsE3 cf_third cf_snd)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_app2 cf_one cf_cons2)
open Found.Owf275 (cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp242 (len_enc)
open Found.Pnp261 (fET fET_val fET_enc cf_fET)
open Found.Pnp327 (clSat firstOpen)
open Found.Pnp614 (cCl cF)
open Found.Pnp615 (vC)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp619 (RC clF cf_clF clF_val AllB)

def foC : Option Clause -> List Bool
  | none => []
  | some C => true :: cCl C

def hdF : CNF -> Clause
  | [] => []
  | C :: _ => C

def hF (z : List Bool) : List Bool := fET (fE (sE z))
def sF (z : List Bool) : List Bool := clF (enc (hF z) (enc (fE (sE (sE z))) []))
def eF (z : List Bool) : List Bool := dp (fE (sE z)).length [true]
def xF (z : List Bool) : List Bool := fE z ++ (sF z ++ eF z)

def gF (z : List Bool) : List Bool :=
  enc (selE (true :: hF z) (fE z) (xF z).length 0) (enc (sET (fE (sE z))) (enc (fE (sE (sE z))) []))

def stF (r : List Bool) (Fs : CNF) (x : List Bool) : List Bool := enc r (enc (cF Fs) (enc x []))

theorem dpn : forall k : Nat, dp k [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem i0 (a w : Nat) : a + a + 2 + w = (a + a + 1 + w) + 1 := by lib_nat

theorem dpe (a w : List Bool) : dp (enc a w).length [true] = [] := by
  rw [enc_len, i0]
  exact dpn (a.length + a.length + 1 + w.length)

theorem pos2 : forall b : List Bool, 0 < (b ++ [true]).length
  | [] => Nat.succ_pos 0
  | _ :: _ => Nat.succ_pos _

theorem pos3 : forall a b : List Bool, 0 < (a ++ (b ++ [true])).length
  | [], b => pos2 b
  | _ :: _, _ => Nat.succ_pos _

theorem sel_or (X Y : List Bool) : forall x : Nat, selE X Y x 0 = X \/ selE X Y x 0 = Y
  | 0 => Or.inl (sel_le X Y 0 0 (Nat.le_refl 0))
  | x + 1 => Or.inr (sel_gt X Y (x + 1) 0 (Nat.succ_pos x))

theorem fET_F : forall Fs : CNF, fET (cF Fs) = cCl (hdF Fs)
  | [] => fET_val []
  | C :: Fs => fET_enc (cCl C) (cF Fs)

theorem gF_gen (r f x : List Bool) :
    gF (enc r (enc f (enc x []))) =
      enc (selE (true :: fET f) r (r ++ (clF (enc (fET f) (enc x [])) ++ dp f.length [true])).length 0)
        (enc (sET f) (enc x [])) := by
  show enc (selE (true :: fET (fE (sE (enc r (enc f (enc x [])))))) (fE (enc r (enc f (enc x []))))
      (fE (enc r (enc f (enc x []))) ++ (clF (enc (fET (fE (sE (enc r (enc f (enc x []))))))
        (enc (fE (sE (sE (enc r (enc f (enc x [])))))) [])) ++
        dp (fE (sE (enc r (enc f (enc x []))))).length [true])).length 0)
      (enc (sET (fE (sE (enc r (enc f (enc x [])))))) (enc (fE (sE (sE (enc r (enc f (enc x [])))))) [])) = _
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc]

theorem gF_nil (r x : List Bool) : gF (stF r [] x) = stF r [] x := by
  show gF (enc r (enc [] (enc x []))) = enc r (enc [] (enc x []))
  rw [gF_gen]
  exact congrArg (fun a => enc a (enc [] (enc x [])))
    (sel_gt _ r _ 0 (pos3 r (clF (enc (fET []) (enc x [])))))

theorem gF_cons (r : List Bool) (C : Clause) (Fs : CNF) (x : List Bool) :
    gF (stF r (C :: Fs) x) =
      stF (selE (true :: cCl C) r (r ++ (clF (enc (cCl C) (enc x [])) ++ [])).length 0) Fs x := by
  show gF (enc r (enc (enc (cCl C) (cF Fs)) (enc x []))) =
    enc (selE (true :: cCl C) r (r ++ (clF (enc (cCl C) (enc x [])) ++ [])).length 0) (enc (cF Fs) (enc x []))
  rw [gF_gen, fET_enc, sET_val, sE_enc, dpe]

theorem i1 (a b w : Nat) : a + a + 2 + (b + b + 2 + w) = (a + b) + (a + b) + 4 + w := by lib_nat
theorem i2 (f w : Nat) : f + f + 2 + w + 2 = f + f + 4 + w := by lib_nat

theorem len_x (r : List Bool) (C : Clause) (Fs : CNF) (X : List Bool) (hX : X = true :: cCl C \/ X = r) :
    X.length + (cF Fs).length <= r.length + (cF (C :: Fs)).length := by
  have e : (cF (C :: Fs)).length = (cCl C).length + (cCl C).length + 2 + (cF Fs).length := enc_len _ _
  rw [e]
  cases hX with
  | inl h =>
    rw [h]
    show (cCl C).length + 1 + (cF Fs).length <= _
    have h1 : (cCl C).length + 1 <= (cCl C).length + (cCl C).length + 2 :=
      Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_succ 1)
    exact Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_add_left _ _)
  | inr h =>
    rw [h]
    exact Nat.add_le_add_left (Nat.le_add_left _ _) _

theorem iter_form (x : List Bool) : forall (i : Nat) (r : List Bool) (Fs : CNF),
    Exists fun r' => Exists fun Fs' => iterL gF i (stF r Fs x) = stF r' Fs' x /\
      r'.length + (cF Fs').length <= r.length + (cF Fs).length
  | 0, r, Fs => ⟨r, Fs, rfl, Nat.le_refl _⟩
  | i + 1, r, [] => by
    have ⟨r', Fs', e, h⟩ := iter_form x i r []
    refine ⟨r', Fs', ?_, h⟩
    show iterL gF i (gF (stF r [] x)) = _
    rw [gF_nil]
    exact e
  | i + 1, r, C :: Fs => by
    have ⟨r', Fs', e, h⟩ := iter_form x i
      (selE (true :: cCl C) r (r ++ (clF (enc (cCl C) (enc x [])) ++ [])).length 0) Fs
    refine ⟨r', Fs', ?_, Nat.le_trans h (len_x r C Fs _ (sel_or _ _ _))⟩
    show iterL gF i (gF (stF r (C :: Fs) x)) = _
    rw [gF_cons]
    exact e

theorem stF_len (r : List Bool) (Fs Fs0 : CNF) (x : List Bool)
    (h : r.length + (cF Fs).length <= ([] : List Bool).length + (cF Fs0).length) :
    (stF r Fs x).length <= pe (.add .x (.c 2)) (enc (cF Fs0) (enc x [])).length := by
  have e1 : (stF r Fs x).length = r.length + r.length + 2 + ((cF Fs).length + (cF Fs).length + 2 + (enc x []).length) := by
    show (enc r (enc (cF Fs) (enc x []))).length = _
    rw [enc_len, enc_len]
  have e2 : (enc (cF Fs0) (enc x [])).length = (cF Fs0).length + (cF Fs0).length + 2 + (enc x []).length := enc_len _ _
  rw [e1, i1]
  show _ <= (enc (cF Fs0) (enc x [])).length + 2
  rw [e2, i2]
  have h' : r.length + (cF Fs).length <= (cF Fs0).length := Nat.le_trans h (Nat.le_of_eq (Nat.zero_add _))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h' h') 4) _

def SF (z : List Bool) : Prop := Exists fun r => Exists fun Fs => Exists fun x => z = stF r Fs x

theorem sf_e (z : List Bool) (h : SF z) : IsE z := by
  have ⟨r, Fs, x, hz⟩ := h
  exact ⟨r, enc (cF Fs) (enc x []), hz⟩

theorem sf_e2 (z : List Bool) (h : SF z) : IsE2 z := by
  have ⟨r, Fs, x, hz⟩ := h
  exact ⟨r, cF Fs, enc x [], hz⟩

theorem sf_e3 (z : List Bool) (h : SF z) : IsE3 z := by
  have ⟨r, Fs, x, hz⟩ := h
  exact ⟨r, cF Fs, x, [], hz⟩

theorem cf_gF : CompF SF gF := by
  have cR : CompF SF fE := cf_mono IsE SF fE cf_fst sf_e
  have cFC : CompF SF (fun z => fE (sE z)) := cf_mono IsE2 SF _ cf_snd sf_e2
  have cX : CompF SF (fun z => fE (sE (sE z))) := cf_mono IsE3 SF _ cf_third sf_e3
  have cH : CompF SF hF := cf_comp SF (fun _ => True) (fun z => fE (sE z)) fET cFC cf_fET (fun _ _ => True.intro)
  have cS : CompF SF sF :=
    cf_comp SF RC (fun z => enc (hF z) (enc (fE (sE (sE z))) [])) clF (cf_pair SF _ _ cH cX) cf_clF (fun z h => by
      have ⟨r, Fs, x, hz⟩ := h
      refine ⟨hdF Fs, x, ?_⟩
      show enc (fET (fE (sE z))) (enc (fE (sE (sE z))) []) = enc (cCl (hdF Fs)) (enc x [])
      rw [hz]
      show enc (fET (fE (sE (enc r (enc (cF Fs) (enc x []))))))
        (enc (fE (sE (sE (enc r (enc (cF Fs) (enc x [])))))) []) = _
      rw [sE_enc, sE_enc, fE_enc, fE_enc, fET_F])
  have cLen : CompF SF (fun z => tr (fE (sE z)).length) :=
    cf_comp SF (fun _ => True) (fun z => fE (sE z)) (fun y => tr y.length) cFC (cf_len _) (fun _ _ => True.intro)
  have cE : CompF SF eF :=
    cf_dp2 SF _ (fun _ => tr 1) cLen (cf_one SF) (fun z => (fE (sE z)).length) (fun _ _ => rfl)
  have cXF : CompF SF xF := cf_app2 SF _ _ cR (cf_app2 SF _ _ cS cE)
  have cXL : CompF SF (fun z => tr (xF z).length) :=
    cf_comp SF (fun _ => True) xF (fun y => tr y.length) cXF (cf_len _) (fun _ _ => True.intro)
  have cTH : CompF SF (fun z => true :: hF z) := cf_app2 SF _ _ (cf_one SF) cH
  have cSel : CompF SF (fun z => selE (true :: hF z) (fE z) (xF z).length 0) :=
    cf_selS SF (fun z => true :: hF z) fE (fun z => (xF z).length) (fun _ => 0) cTH cR cXL (cf_nil SF)
  have cT : CompF SF (fun z => sET (fE (sE z))) :=
    cf_comp SF (fun _ => True) (fun z => fE (sE z)) sET cFC cf_sET (fun _ _ => True.intro)
  exact cf_ext SF _ _ (cf_cons2 SF _ _ cSel (cf_cons2 SF _ _ cT (cf_cons2 SF _ _ cX (cf_nil SF))))
    (fun _ _ => rfl)

def RF (z : List Bool) : Prop := Exists fun Fs => Exists fun x => z = enc (cF Fs) (enc x [])

def foF (z : List Bool) : List Bool := fE (iterL gF (fE z).length (enc [] z))

theorem rf_e (z : List Bool) (h : RF z) : IsE z := by
  have ⟨Fs, x, hz⟩ := h
  exact ⟨cF Fs, enc x [], hz⟩

theorem cf_foF : CompF RF foF := by
  have cI : CompF RF (fun z => iterL gF (fE z).length (enc [] z)) := by
    refine cf_iterG RF SF gF (fun z => enc [] z) (fun z => tr (fE z).length) (fun z => (fE z).length) cf_gF
      (cf_cons2 RF _ _ (cf_nil RF) (cf_id RF))
      (cf_comp RF (fun _ => True) fE (fun y => tr y.length) (cf_mono IsE RF fE cf_fst rf_e) (cf_len _)
        (fun _ _ => True.intro))
      (fun _ _ => rfl) (.add .x (.c 2)) ?_
    intro z hz i _
    have ⟨Fs, x, he⟩ := hz
    have ⟨r', Fs', e, hl⟩ := iter_form x i [] Fs
    have e0 : enc [] z = stF [] Fs x := congrArg (enc []) he
    show SF (iterL gF i (enc [] z)) /\ (iterL gF i (enc [] z)).length <= pe (.add .x (.c 2)) z.length
    rw [e0, e]
    exact And.intro ⟨r', Fs', x, rfl⟩ (by rw [he]; exact stF_len r' Fs' Fs x hl)
  exact cf_comp RF IsE _ fE cI cf_fst (fun z hz => by
    have ⟨Fs, x, he⟩ := hz
    have ⟨r', Fs', e, _⟩ := iter_form x (fE z).length [] Fs
    have e0 : enc [] z = stF [] Fs x := congrArg (enc []) he
    show IsE (iterL gF (fE z).length (enc [] z))
    rw [e0, e]
    exact sf_e _ ⟨r', Fs', x, rfl⟩)

def AllF (n : Nat) : CNF -> Prop
  | [] => True
  | C :: Fs => AllB n C /\ AllF n Fs

theorem nil_fixF (r x : List Bool) : forall i : Nat, iterL gF i (stF r [] x) = stF r [] x
  | 0 => rfl
  | i + 1 => by
    show iterL gF i (gF (stF r [] x)) = _
    rw [gF_nil]
    exact nil_fixF r x i

theorem some_run (w x : List Bool) : forall (Fs : CNF) (i : Nat), Fs.length <= i ->
    iterL gF i (stF (true :: w) Fs x) = stF (true :: w) [] x
  | [], i, _ => nil_fixF _ x i
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | C :: Fs, i + 1, h => by
    show iterL gF i (gF (stF (true :: w) (C :: Fs) x)) = _
    have e := sel_gt (true :: cCl C) (true :: w) ((true :: w) ++ (clF (enc (cCl C) (enc x [])) ++ [])).length 0
      (Nat.succ_pos _)
    rw [gF_cons, e]
    exact some_run w x Fs i (Nat.le_of_succ_le_succ h)

theorem none_sat (rho : Found.Pnp607.Asg) (n : Nat) (C : Clause) (Fs : CNF) (hC : AllB n C)
    (h : clSat rho C = true) : gF (stF [] (C :: Fs) (vC rho n)) = stF [] Fs (vC rho n) := by
  rw [gF_cons, clF_val rho n C hC, h]
  exact congrArg (fun a => enc a (enc (cF Fs) (enc (vC rho n) [])))
    (sel_gt (true :: cCl C) [] 1 0 (Nat.succ_pos 0))

theorem none_open (rho : Found.Pnp607.Asg) (n : Nat) (C : Clause) (Fs : CNF) (hC : AllB n C)
    (h : clSat rho C = false) : gF (stF [] (C :: Fs) (vC rho n)) = stF (true :: cCl C) Fs (vC rho n) := by
  rw [gF_cons, clF_val rho n C hC, h]
  exact congrArg (fun a => enc a (enc (cF Fs) (enc (vC rho n) [])))
    (sel_le (true :: cCl C) [] 0 0 (Nat.le_refl 0))

theorem iter_val (rho : Found.Pnp607.Asg) (n : Nat) : forall (Fs : CNF), AllF n Fs -> forall (i : Nat),
    Fs.length <= i -> iterL gF i (stF [] Fs (vC rho n)) = stF (foC (firstOpen rho Fs)) [] (vC rho n)
  | [], _, i, _ => nil_fixF [] _ i
  | _ :: _, _, 0, hi => absurd hi (Nat.not_succ_le_zero _)
  | C :: Fs, h, i + 1, hi => by
    show iterL gF i (gF (stF [] (C :: Fs) (vC rho n))) =
      stF (foC (match clSat rho C with | true => firstOpen rho Fs | false => some C)) [] (vC rho n)
    cases hc : clSat rho C with
    | true =>
      rw [none_sat rho n C Fs h.1 hc]
      exact iter_val rho n Fs h.2 i (Nat.le_of_succ_le_succ hi)
    | false =>
      rw [none_open rho n C Fs h.1 hc]
      exact some_run (cCl C) (vC rho n) Fs i (Nat.le_of_succ_le_succ hi)

theorem len_cF : forall Fs : CNF, Fs.length <= (cF Fs).length
  | [] => Nat.le_refl 0
  | C :: Fs => by
    show Fs.length + 1 <= (enc (cCl C) (cF Fs)).length
    rw [enc_len]
    have h2 : 1 <= (cCl C).length + (cCl C).length + 2 :=
      Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)
    rw [Nat.add_comm ((cCl C).length + (cCl C).length + 2)]
    exact Nat.add_le_add (len_cF Fs) h2

/-- The value: the code of the first clause of F not satisfied under rho. -/
theorem foF_val (rho : Found.Pnp607.Asg) (n : Nat) (Fs : CNF) (h : AllF n Fs) :
    foF (enc (cF Fs) (enc (vC rho n) [])) = foC (firstOpen rho Fs) := by
  show fE (iterL gF (fE (enc (cF Fs) (enc (vC rho n) []))).length (enc [] (enc (cF Fs) (enc (vC rho n) [])))) = _
  rw [fE_enc]
  show fE (iterL gF (cF Fs).length (stF [] Fs (vC rho n))) = _
  rw [iter_val rho n Fs h (cF Fs).length (len_cF Fs)]
  exact fE_enc _ _

end Found.Pnp620

#print axioms Found.Pnp620.dpn
#print axioms Found.Pnp620.i0
#print axioms Found.Pnp620.dpe
#print axioms Found.Pnp620.pos2
#print axioms Found.Pnp620.pos3
#print axioms Found.Pnp620.sel_or
#print axioms Found.Pnp620.fET_F
#print axioms Found.Pnp620.gF_gen
#print axioms Found.Pnp620.gF_nil
#print axioms Found.Pnp620.gF_cons
#print axioms Found.Pnp620.i1
#print axioms Found.Pnp620.i2
#print axioms Found.Pnp620.len_x
#print axioms Found.Pnp620.iter_form
#print axioms Found.Pnp620.stF_len
#print axioms Found.Pnp620.sf_e
#print axioms Found.Pnp620.sf_e2
#print axioms Found.Pnp620.sf_e3
#print axioms Found.Pnp620.cf_gF
#print axioms Found.Pnp620.rf_e
#print axioms Found.Pnp620.cf_foF
#print axioms Found.Pnp620.nil_fixF
#print axioms Found.Pnp620.some_run
#print axioms Found.Pnp620.none_sat
#print axioms Found.Pnp620.none_open
#print axioms Found.Pnp620.iter_val
#print axioms Found.Pnp620.len_cF
#print axioms Found.Pnp620.foF_val
