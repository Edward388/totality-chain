/-
  T330 piece 663. found/Pnp663 -- the children of the search nodes are computed on codes (route W,
  algorithmic side: kB of Pnp654.tree_rm for the search nodes of Pnp658).

  On enc (1^m) (cdN x) the children list of the search node x, each child with fuel m and the
  formula and number of variables of x repeated, is computed (kB_val, cf_kB): Pnp622.kdF gives the
  list of child entries cE n (t', rho') over the open literals (Pnp621.unF of the first open
  clause, Pnp620.foF), and Pnp661.mapC puts the context enc (1^m) (enc (cF F) (enc (1^n) [])) in
  front of each (hN). With t = 0 the list is empty.
    * hN, ctxK, ksK, kB, Bk;
    * cl_congr, cl_idmap, cl_comp, cl_mapF, hN_gen, hN_val, e9, len_tail, mem_len, mapK, unN_shape, kB_val, cf_hN, cf_kB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp662

namespace Found.Pnp663

open Found.RootComp (Clause CNF)
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono fE sE fE_enc sE_enc)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_one cf_cons2)
open Found.Owf283 (cf_selS)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp327 (uns firstOpen)
open Found.Pnp614 (cList cCl cF)
open Found.Pnp615 (vC)
open Found.Pnp618 (sET sET_val cf_sET)
open Found.Pnp619 (AllB)
open Found.Pnp620 (foC foF foF_val AllF)
open Found.Pnp621 (unF unF_val)
open Found.Pnp622 (cE kdF kdF_val cf_kdF RK dp1)
open Found.Pnp607 (Asg kids)
open Found.Pnp628 (firstOpen_mem uns_all)
open Found.Pnp635 (mapF)
open Found.Pnp648 (cS PC PK dp1_tr)
open Found.Pnp655 (kidsS)
open Found.Pnp658 (SN kidsC)
open Found.Pnp661 (mapC mapC_val cf_mapC RM)
open Found.Pnp662 (cdN DomN q1 q2 q3 q4 pN unN foN cf_q cf_unN cf_lenF dp_foC)

/-- Put the context's three parts in front of an entry. -/
def hN (u : List Bool) : List Bool :=
  enc (fET (fET u)) (enc (fET (sET (fET u))) (enc (fET (sET (sET (fET u)))) (fET (sET u))))

def ctxK (v : List Bool) : List Bool := enc (fET v) (enc (q1 (sET v)) (enc (q2 (sET v)) []))
def ksK (v : List Bool) : List Bool :=
  kdF (enc (unN (sET v)) (enc (q4 (sET v)) (enc (dp 1 (q3 (sET v))) [])))

/-- The children codes of a search node with fuel m. -/
def kB (v : List Bool) : List Bool := selE [] (mapC hN [] (enc (ctxK v) (enc (ksK v) []))) (q3 (sET v)).length 0

theorem cl_congr {β : Type} (g g' : β -> List Bool) (h : forall q, g q = g' q) : forall l : List β, cList g l = cList g' l
  | [] => rfl
  | q :: l => by
    show enc (g q) (cList g l) = enc (g' q) (cList g' l)
    rw [h q, cl_congr g g' h l]

theorem cl_idmap {β : Type} (f : β -> List Bool) : forall l : List β, cList f l = cList (fun x => x) (l.map f)
  | [] => rfl
  | q :: l => by
    show enc (f q) (cList f l) = enc (f q) (cList (fun x => x) (l.map f))
    rw [cl_idmap f l]

theorem cl_comp {β γ : Type} (g : γ -> List Bool) (f : β -> γ) : forall l : List β, cList g (l.map f) = cList (fun q => g (f q)) l
  | [] => rfl
  | q :: l => by
    show enc (g (f q)) (cList g (l.map f)) = enc (g (f q)) (cList (fun q => g (f q)) l)
    rw [cl_comp g f l]

theorem cl_mapF (F : CNF) (n m : Nat) : forall K : List (Nat × Asg),
    cList (cS cdN) (mapF m (K.map (fun q => (F, (n, q))))) = cList (fun q => cS cdN (m, (F, (n, q)))) K
  | [] => rfl
  | q :: K => by
    show enc (cS cdN (m, (F, (n, q)))) (cList (cS cdN) (mapF m (K.map (fun q => (F, (n, q)))))) =
      enc (cS cdN (m, (F, (n, q)))) (cList (fun q => cS cdN (m, (F, (n, q)))) K)
    rw [cl_mapF F n m K]

theorem hN_gen (a b d x : List Bool) : hN (enc (enc a (enc b (enc d []))) (enc x [])) = enc a (enc b (enc d x)) := by
  show enc (fET (fET (enc (enc a (enc b (enc d []))) (enc x []))))
    (enc (fET (sET (fET (enc (enc a (enc b (enc d []))) (enc x [])))))
      (enc (fET (sET (sET (fET (enc (enc a (enc b (enc d []))) (enc x []))))))
        (fET (sET (enc (enc a (enc b (enc d []))) (enc x [])))))) = _
  rw [fET_enc (enc a (enc b (enc d []))) (enc x []), sET_val (enc (enc a (enc b (enc d []))) (enc x [])), sE_enc,
    fET_enc x [], fET_enc a, sET_val (enc a (enc b (enc d []))), sE_enc, fET_enc b, sET_val (enc b (enc d [])), sE_enc,
    fET_enc d]

theorem hN_val (F : CNF) (n m : Nat) (q : Nat × Asg) :
    hN (enc (enc (tr m) (enc (cF F) (enc (tr n) []))) (enc (cE n q) [])) = cS cdN (m, (F, (n, q))) :=
  hN_gen _ _ _ _

theorem e9 (A B D X : Nat) : A + A + 2 + (B + B + 2 + (D + D + 2 + X)) = A + A + 2 + (B + B + 2 + (D + D + 2 + 0)) + X := by
  lib_nat

theorem len_tail (a b d x : List Bool) : (enc a (enc b (enc d x))).length = (enc a (enc b (enc d []))).length + x.length := by
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len]
  exact e9 _ _ _ _

theorem mem_len : forall (xs : List (List Bool)) (x : List Bool), x ∈ xs -> x.length <= (cList (fun x => x) xs).length
  | [], _, hx => by cases hx
  | y :: xs, x, hx => by
    show x.length <= (enc y (cList (fun x => x) xs)).length
    rw [enc_len]
    cases hx with
    | head => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
    | tail _ h => exact Nat.le_trans (mem_len xs x h) (Nat.le_add_left _ _)

theorem mapK (F : CNF) (n m : Nat) (K : List (Nat × Asg)) :
    mapC hN [] (enc (enc (tr m) (enc (cF F) (enc (tr n) []))) (enc (cList (cE n) K) [])) =
      cList (cS cdN) (mapF m (K.map (fun q => (F, (n, q))))) := by
  rw [cl_idmap (cE n) K, mapC_val, cl_comp, cl_mapF]
  exact cl_congr _ _ (fun q => hN_val F n m q) K

theorem unN_shape (F : CNF) (n t : Nat) (rho : Asg) (hx : AllF n F) :
    Exists fun ls => AllB n ls /\ unN (cdN (F, (n, (t, rho)))) = cCl (uns rho ls) := by
  have ⟨p1, _, _, p4⟩ := pN F n t rho
  show Exists fun ls => AllB n ls /\ unF (enc (dp 1 (foF (enc (q1 (cdN (F, (n, (t, rho))))) (enc (q4 (cdN (F, (n, (t, rho))))) []))))
    (enc (q4 (cdN (F, (n, (t, rho))))) [])) = cCl (uns rho ls)
  rw [p1, p4, foF_val rho n F hx]
  cases e2 : firstOpen rho F with
  | none => exact ⟨[], True.intro, unF_val rho n [] True.intro⟩
  | some C =>
    have hC := firstOpen_mem rho n C F hx e2
    have ed : dp 1 (foC (some C)) = cCl C := dp1 true (cCl C)
    rw [ed]
    exact ⟨C, hC, unF_val rho n C hC⟩

/-- The children list of a search node. -/
theorem kB_val (F : CNF) (n t m : Nat) (rho : Asg) (h : AllF n F) :
    kB (enc (tr m) (cdN (F, (n, (t, rho))))) = cList (cS cdN) (mapF m (kidsC (F, (n, (t, rho))))) := by
  have ⟨p1, p2, p3, p4⟩ := pN F n t rho
  have em : fET (enc (tr m) (cdN (F, (n, (t, rho))))) = tr m := fET_enc _ _
  have ew : sET (enc (tr m) (cdN (F, (n, (t, rho))))) = cdN (F, (n, (t, rho))) := by rw [sET_val, sE_enc]
  show selE [] (mapC hN [] (enc (enc (fET (enc (tr m) (cdN (F, (n, (t, rho))))))
      (enc (q1 (sET (enc (tr m) (cdN (F, (n, (t, rho))))))) (enc (q2 (sET (enc (tr m) (cdN (F, (n, (t, rho))))))) [])))
    (enc (kdF (enc (unN (sET (enc (tr m) (cdN (F, (n, (t, rho)))))))
      (enc (q4 (sET (enc (tr m) (cdN (F, (n, (t, rho))))))) (enc (dp 1 (q3 (sET (enc (tr m) (cdN (F, (n, (t, rho)))))))) [])))) [])))
    (q3 (sET (enc (tr m) (cdN (F, (n, (t, rho))))))).length 0 = _
  rw [em, ew, p1, p2, p3, p4]
  cases t with
  | zero =>
    have h0 : (tr 0).length <= 0 := Nat.le_refl 0
    rw [sel_le _ _ _ 0 h0]
    rfl
  | succ t' =>
    have hx : 0 < (tr (t' + 1)).length := Nat.succ_pos _
    have edp : dp 1 (tr (t' + 1)) = tr t' := dp1 true (tr t')
    rw [sel_gt _ _ _ 0 hx, edp]
    have ⟨ls, hls, eu, ek⟩ : Exists fun ls => AllB n ls /\
        unN (cdN (F, (n, (t' + 1, rho)))) = cCl (uns rho ls) /\ kidsS F (t' + 1, rho) = kids t' rho (uns rho ls) := by
      have e1 : unN (cdN (F, (n, (t' + 1, rho)))) = unF (enc (dp 1 (foC (firstOpen rho F))) (enc (vC rho n) [])) := by
        show unF (enc (dp 1 (foF (enc (q1 (cdN (F, (n, (t' + 1, rho))))) (enc (q4 (cdN (F, (n, (t' + 1, rho))))) []))))
          (enc (q4 (cdN (F, (n, (t' + 1, rho))))) [])) = _
        have ⟨r1, _, _, r4⟩ := pN F n (t' + 1) rho
        rw [r1, r4, foF_val rho n F h]
      rw [e1]
      show Exists fun ls => AllB n ls /\ unF (enc (dp 1 (foC (firstOpen rho F))) (enc (vC rho n) [])) = cCl (uns rho ls) /\
        Found.Pnp655.kdO1 t' rho (firstOpen rho F) = kids t' rho (uns rho ls)
      cases e : firstOpen rho F with
      | none => exact ⟨[], True.intro, unF_val rho n [] True.intro, rfl⟩
      | some C =>
        have hC := firstOpen_mem rho n C F h e
        have ed : dp 1 (foC (some C)) = cCl C := dp1 true (cCl C)
        rw [ed]
        exact ⟨C, hC, unF_val rho n C hC, rfl⟩
    rw [eu, kdF_val rho n t' (uns rho ls) (uns_all rho n ls hls), mapK]
    show _ = cList (cS cdN) (mapF m ((kidsS F (t' + 1, rho)).map (fun q => (F, (n, q)))))
    rw [ek]

theorem cf_hN : CompF (fun _ => True) hN := by
  have f1 : CompF (fun _ => True) fET := cf_fET
  have cc : CompF (fun _ => True) (fun u => fET u) := f1
  have s1 : CompF (fun _ => True) (fun u => sET (fET u)) := cf_comp _ (fun _ => True) _ sET cc cf_sET (fun _ _ => True.intro)
  have s2 : CompF (fun _ => True) (fun u => sET (sET (fET u))) := cf_comp _ (fun _ => True) _ sET s1 cf_sET (fun _ _ => True.intro)
  have a1 : CompF (fun _ => True) (fun u => fET (fET u)) := cf_comp _ (fun _ => True) _ fET cc cf_fET (fun _ _ => True.intro)
  have a2 : CompF (fun _ => True) (fun u => fET (sET (fET u))) := cf_comp _ (fun _ => True) _ fET s1 cf_fET (fun _ _ => True.intro)
  have a3 : CompF (fun _ => True) (fun u => fET (sET (sET (fET u)))) := cf_comp _ (fun _ => True) _ fET s2 cf_fET (fun _ _ => True.intro)
  have se : CompF (fun _ => True) (fun u => sET u) := cf_sET
  have a4 : CompF (fun _ => True) (fun u => fET (sET u)) := cf_comp _ (fun _ => True) _ fET se cf_fET (fun _ _ => True.intro)
  exact cf_cons2 _ _ _ a1 (cf_cons2 _ _ _ a2 (cf_cons2 _ _ _ a3 a4))

def Bk : PE := .add .x .x

theorem cf_kB : CompF (PK cdN DomN) kB := by
  have cS' : CompF (PK cdN DomN) sET := cf_mono (fun _ => True) _ _ cf_sET (fun _ _ => True.intro)
  have hPC : forall v, PK cdN DomN v -> PC cdN DomN (sET v) := fun v hv => by
    have ⟨m, x, hx, e⟩ := hv
    rw [e, sET_val, sE_enc]
    exact ⟨x, hx, rfl⟩
  have ⟨c1, c2, c3, c4⟩ := cf_q (fun _ => True)
  have k1 : CompF (PK cdN DomN) (fun v => q1 (sET v)) := cf_comp _ _ _ q1 cS' c1 (fun _ _ => True.intro)
  have k2 : CompF (PK cdN DomN) (fun v => q2 (sET v)) := cf_comp _ _ _ q2 cS' c2 (fun _ _ => True.intro)
  have k3 : CompF (PK cdN DomN) (fun v => q3 (sET v)) := cf_comp _ _ _ q3 cS' c3 (fun _ _ => True.intro)
  have k4 : CompF (PK cdN DomN) (fun v => q4 (sET v)) := cf_comp _ _ _ q4 cS' c4 (fun _ _ => True.intro)
  have kU : CompF (PK cdN DomN) (fun v => unN (sET v)) := cf_comp _ _ _ unN cS' cf_unN hPC
  have kM : CompF (PK cdN DomN) fET := cf_mono (fun _ => True) _ _ cf_fET (fun _ _ => True.intro)
  have kD : CompF (PK cdN DomN) (fun v => dp 1 (q3 (sET v))) :=
    Found.Owf275.cf_dp2 _ (fun _ => tr 1) _ (cf_one _) k3 (fun _ => 1) (fun _ _ => rfl)
  have kK : CompF (PK cdN DomN) ksK :=
    cf_comp _ RK _ kdF (cf_cons2 _ _ _ kU (cf_cons2 _ _ _ k4 (cf_cons2 _ _ _ kD (cf_nil _)))) cf_kdF (fun v hv => by
      have ⟨m, ⟨F, n, t, rho⟩, hx, e⟩ := hv
      have ⟨_, _, p3, p4⟩ := pN F n t rho
      have ew : sET v = cdN (F, (n, (t, rho))) := by rw [e, sET_val, sE_enc]
      have ⟨t', ht⟩ := dp1_tr t
      have ⟨ls, hB, eu⟩ := unN_shape F n t rho hx
      show RK (enc (unN (sET v)) (enc (q4 (sET v)) (enc (dp 1 (q3 (sET v))) [])))
      rw [ew, p3, p4, ht, eu]
      exact ⟨uns rho ls, rho, n, t', uns_all rho n ls hB, rfl⟩)
  have kC : CompF (PK cdN DomN) ctxK := cf_cons2 _ _ _ kM (cf_cons2 _ _ _ k1 (cf_cons2 _ _ _ k2 (cf_nil _)))
  have kMap : CompF (PK cdN DomN) (fun v => mapC hN [] (enc (ctxK v) (enc (ksK v) []))) :=
    cf_comp _ (RM (fun _ => True) (fun _ => True) hN Bk) _ (mapC hN []) (cf_cons2 _ _ _ kC (cf_cons2 _ _ _ kK (cf_nil _)))
      (cf_mapC hN [] (fun _ => True) (fun _ => True) Bk cf_hN (cf_nil _) (fun _ _ => True.intro)) (fun v hv => by
        have ⟨m, ⟨F, n, t, rho⟩, hx, e⟩ := hv
        have ⟨p1, p2, p3, p4⟩ := pN F n t rho
        have ew : sET v = cdN (F, (n, (t, rho))) := by rw [e, sET_val, sE_enc]
        have em : fET v = tr m := by rw [e, fET_enc]
        have ⟨K, hK⟩ : Exists fun K : List (Nat × Asg) => ksK v = cList (cE n) K := by
          have ⟨t', ht⟩ := dp1_tr t
          show Exists fun K => kdF (enc (unN (sET v)) (enc (q4 (sET v)) (enc (dp 1 (q3 (sET v))) []))) = cList (cE n) K
          rw [ew, p3, p4, ht]
          have ⟨ls, hls, eu⟩ := unN_shape F n t rho hx
          rw [eu, kdF_val rho n t' (uns rho ls) (uns_all rho n ls hls)]
          exact ⟨_, rfl⟩
        show RM (fun _ => True) (fun _ => True) hN Bk (enc (ctxK v) (enc (ksK v) []))
        have ec : ctxK v = enc (tr m) (enc (cF F) (enc (tr n) [])) := by
          show enc (fET v) (enc (q1 (sET v)) (enc (q2 (sET v)) [])) = _
          rw [em, ew, p1, p2]
        rw [ec, hK, cl_idmap (cE n) K]
        refine ⟨_, K.map (cE n), rfl, True.intro, fun _ _ => True.intro, fun x hx' => ?_⟩
        rw [hN_gen, len_tail]
        have hin : (cList (fun x => x) (K.map (cE n))).length <=
            (enc (enc (tr m) (enc (cF F) (enc (tr n) []))) (enc (cList (fun x => x) (K.map (cE n))) [])).length := by
          have h1 : (cList (fun x => x) (K.map (cE n))).length <= (enc (cList (fun x => x) (K.map (cE n))) []).length := by
            rw [enc_len]; exact Found.Pnp661.lq _ _ _ _
          rw [enc_len (enc (tr m) (enc (cF F) (enc (tr n) [])))]
          exact Nat.le_trans h1 (Nat.le_add_left _ _)
        have hc : (enc (tr m) (enc (cF F) (enc (tr n) []))).length <=
            (enc (enc (tr m) (enc (cF F) (enc (tr n) []))) (enc (cList (fun x => x) (K.map (cE n))) [])).length := by
          rw [enc_len (enc (tr m) (enc (cF F) (enc (tr n) [])))]
          exact Found.Pnp661.lq _ _ _ _
        exact Nat.add_le_add hc (Nat.le_trans (mem_len _ x hx') hin))
  exact cf_ext _ _ _ (cf_selS _ (fun _ => []) _ (fun v => (q3 (sET v)).length) (fun _ => 0) (cf_nil _) kMap (cf_lenF _ _ k3) (cf_nil _))
    (fun _ _ => rfl)

end Found.Pnp663

#print axioms Found.Pnp663.cl_congr
#print axioms Found.Pnp663.cl_idmap
#print axioms Found.Pnp663.cl_comp
#print axioms Found.Pnp663.cl_mapF
#print axioms Found.Pnp663.hN_gen
#print axioms Found.Pnp663.hN_val
#print axioms Found.Pnp663.e9
#print axioms Found.Pnp663.len_tail
#print axioms Found.Pnp663.mem_len
#print axioms Found.Pnp663.mapK
#print axioms Found.Pnp663.unN_shape
#print axioms Found.Pnp663.kB_val
#print axioms Found.Pnp663.cf_hN
#print axioms Found.Pnp663.cf_kB
