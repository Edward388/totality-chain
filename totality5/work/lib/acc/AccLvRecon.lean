/-
  lib/acc/AccLvRecon.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): leaf count control
  in the depth-preserving reconstruction. Substitution multiplies leaf counts (lv_sub), the DNF lookup on a bits has at
  most 2^a·a leaves, so the reconstructed approximator has lvA F ≤ lvA D · 2^a·a as well as the size, depth and
  modulus bounds of nw_recon_dnf. With the leaf bound the hardness hypothesis ranges over a finite family of formulas
  (size and leaves bounded), which is what the counting step needs.
    lv_sub, lvL_term, lvL_rows, lv_dnf, lv_cst, sigE_lv
    nw_recon_lv, nw_recon_lv_down, nw_hit_lv, hit_prefix_lv, scan_prefix_lv
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccHitDnf

namespace LibAccLvRecon
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccAFTable LibAccPrgTable LibAccNWRecon LibAccNWAssemble
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgHybStr LibAccPrgNextBit LibAccPrgLink LibAccNWGen
open LibAccNWAvg LibAccNWAdv LibAccNWPiece LibAccNWThm LibAccNWPolys LibAccNWDesSeed LibAccNWDesThm LibAccDnfLook
open LibAccModelTr LibAccNWDnf LibAccNWThmDown LibAccNWHit LibAccConcatPos LibAccConcatAgr LibAccConcatHit
open LibAccConcatPrefix LibAccScan LibEulerCrit LibZp LibFFInst

mutual
theorem lv_sub (σ : Nat → AF) (B : Nat) (hB : ∀ i, lvA (σ i) ≤ B) : ∀ f : AF, lvA (subA σ f) ≤ lvA f * B
  | .var i => by show lvA (σ i) ≤ 1 * B; rw [Nat.one_mul]; exact hB i
  | .neg f => lv_sub σ B hB f
  | .andG l => lvL_sub σ B hB l
  | .orG l => lvL_sub σ B hB l
  | .modG _ l => lvL_sub σ B hB l
theorem lvL_sub (σ : Nat → AF) (B : Nat) (hB : ∀ i, lvA (σ i) ≤ B) : ∀ l : AFL, lvL (subL σ l) ≤ lvL l * B
  | .nil => Nat.zero_le _
  | .cons f l => by
    show lvA (subA σ f) + lvL (subL σ l) ≤ (lvA f + lvL l) * B
    rw [add_mul']
    exact Nat.add_le_add (lv_sub σ B hB f) (lvL_sub σ B hB l)
end

theorem lvL_term : ∀ (vs : List Nat) (bs : List Bool), lvL (termL vs bs) ≤ vs.length
  | [], _ => Nat.le_refl 0
  | _ :: _, [] => Nat.zero_le _
  | v :: vs, b :: bs => by
    show lvA (litA v b) + lvL (termL vs bs) ≤ vs.length + 1
    have h1 : lvA (litA v b) = 1 := by cases b <;> rfl
    rw [h1, Nat.add_comm]
    exact Nat.add_le_add_right (lvL_term vs bs) 1

theorem lvL_rows (h : List Bool → Bool) (vs : List Nat) : ∀ L : List (List Bool),
    lvL (rowsL h vs L) ≤ L.length * vs.length
  | [] => Nat.zero_le _
  | bs :: L => by
    have ih := lvL_rows h vs L
    show lvL (match h bs with
      | true => .cons (.andG (termL vs bs)) (rowsL h vs L)
      | false => rowsL h vs L) ≤ (L.length + 1) * vs.length
    rw [Nat.succ_mul]
    cases h bs with
    | true =>
      show lvL (termL vs bs) + lvL (rowsL h vs L) ≤ L.length * vs.length + vs.length
      exact Nat.le_trans (Nat.add_le_add (lvL_term vs bs) ih) (Nat.le_of_eq (Nat.add_comm _ _))
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem lv_dnf (a : Nat) (h : List Bool → Bool) (vs : List Nat) (hv : vs.length = a) :
    lvA (dnfA a h vs) ≤ 2 ^ a * a := by
  show lvL (rowsL h vs (cube a)) ≤ _
  have e := lvL_rows h vs (cube a)
  rw [LibAccEwAvg.len_cube, hv] at e
  exact e

theorem lv_cst (b : Bool) : lvA (cst b) = 0 := by cases b <;> rfl

variable (f : List Bool → Bool) (Ss : List (List Nat)) (r : Nat)

theorem sigE_lv (a : Nat) (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (i : Nat) (c : Bool) (z u : List Bool) (hi : i < Ss.length) (j : Nat) :
    lvA (sigE f Ss i c z u j) ≤ 2 ^ a * a := by
  unfold sigE
  cases Nat.decLt j i with
  | isTrue hj =>
    show lvA (dnfA _ _ _) ≤ _
    have ha : (agrD (Sj Ss i) (Sj Ss j)).length ≤ a := Nat.le_of_succ_le (hI j i hj hi)
    exact Nat.le_trans (lv_dnf _ _ _ rfl) (Nat.mul_le_mul (pw_mono _ _ ha) ha)
  | isFalse _ =>
    cases Nat.decEq j i with
    | isTrue _ => show lvA (cst c) ≤ _; rw [lv_cst]; exact Nat.zero_le _
    | isFalse _ => show lvA (cst (bt j u)) ≤ _; rw [lv_cst]; exact Nat.zero_le _

theorem lv_predF (c : Bool) (F : AF) : lvA (predF c F) = lvA F := by cases c <;> rfl

/-- **The reconstruction with size, leaf, depth and modulus control.** -/
theorem nw_recon_lv (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hgap : 2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length) + Ss.length * d <
      2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r)) :
    ∃ F : AF, szA F ≤ szA D + lvA D * (2 ^ a * (1 + a) + 1) + 1 ∧ lvA F ≤ lvA D * (2 ^ a * a) ∧
      dpA F ≤ dpA D + 2 ∧ (∀ M, ModLe M D → ModLe M F) ∧
      2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d) <
        2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) := by
  have hG : ∀ s : List Bool, s.length = r → (nwD f Ss s).length = Ss.length := fun s _ => len_nwD f Ss s
  have hr : ∀ j, j < Ss.length → ∀ t, t ∈ Sj Ss j → t < r := fun j hj => (hS j hj).2.2
  match prg_hyb_up (nwD f Ss) (fun L => evA (asgB L) D) _ _ d hG hgap with
  | ⟨i, hi, hgi⟩ =>
    have h2 := prg_pred (nwD f Ss) (fun L => evA (asgB L) D) _ _ i d hG hi hgi
    rw [cr_eq_des] at h2
    have hq := (hS i hi).1
    match adv_fix_des r Ss.length (Sj Ss i) (fun s u c => TnD f Ss D i s u c) _ d h2 with
    | ⟨z, u, c, _, _, _, h3⟩ =>
      refine ⟨predF c (subA (sigE f Ss i c z u) D),
        Nat.le_trans (sz_predF c _) (Nat.add_le_add_right (sz_sub _ _ (sigE_sz f Ss a hI i c z u hi) D) 1),
        (lv_predF c _).symm ▸ lv_sub _ _ (sigE_lv f Ss a hI i c z u hi) D, ?_, ?_, ?_⟩
      · cases c with
        | true => exact dp_sub _ 2 (sigE_dp f Ss i true z u) D
        | false => exact dp_sub _ 2 (sigE_dp f Ss i false z u) D
      · intro M hM
        cases c with
        | true => exact mod_sub M _ (sigE_mod f Ss M i true z u) D hM
        | false => exact mod_sub M _ (sigE_mod f Ss M i false z u) D hM
      · have e : cntT (fun y => TnD f Ss D i (layD r (Sj Ss i) y z) u c) (cube (Sj Ss i).length) =
            cntT (fun y => beq' (evA (asgB y) (predF c (subA (sigE f Ss i c z u) D))) (f y)) (cube (Sj Ss i).length) :=
          cnt_congr _ _ _ (fun y hy => by
            show beq' (pred _ _ c) _ = _
            rw [recon_pred_E f Ss r hr D i c z u y hi, gen_self_des f Ss r i (hr i hi) (hS i hi).2.1 z y hi hy]
            rfl)
        rw [e, hq] at h3
        exact h3

theorem nw_recon_lv_down (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hgap : 2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r) + Ss.length * d <
      2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length)) :
    ∃ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ a * (1 + a) + 1) + 1 ∧ lvA F ≤ lvA D * (2 ^ a * a) ∧ dpA F ≤ dpA D + 2 ∧
      (∀ M, ModLe M D → ModLe M F) ∧
      2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d) <
        2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) := by
  refine nw_recon_lv f Ss r q a d (.neg D) hS hI ?_
  have e1 := cnt_neg (fun L => evA (asgB L) D) Ss.length
  have e2 := cnt_neg (fun s => evA (asgB (nwD f Ss s)) D) r
  show 2 ^ r * cntT (fun L => !evA (asgB L) D) (cube Ss.length) + Ss.length * d <
      2 ^ Ss.length * cntT (fun s => !evA (asgB (nwD f Ss s)) D) (cube r)
  generalize 2 ^ r = PN at e2 hgap ⊢
  generalize 2 ^ Ss.length = PM at e1 hgap ⊢
  generalize cntT (fun L => !evA (asgB L) D) (cube Ss.length) = a' at e1 ⊢
  generalize cntT (fun L => evA (asgB L) D) (cube Ss.length) = a0 at e1 hgap
  generalize cntT (fun s => !evA (asgB (nwD f Ss s)) D) (cube r) = b' at e2 ⊢
  generalize cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r) = b at e2 hgap
  refine gap_flip (PM * b) (PN * a0) (PN * a') (PM * b') (PN * PM) _ hgap ?_ ?_
  · rw [← Nat.left_distrib, e1]
  · rw [← Nat.left_distrib, e2, Nat.mul_comm]

/-- **Hitting set: hardness only against bounded size, bounded leaves, the test class plus two layers.** -/
theorem nw_hit_lv (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hd : Ss.length * d < 2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ a * (1 + a) + 1) + 1 → lvA F ≤ lvA D * (2 ^ a * a) → dpA F ≤ dpA D + 2 →
      (∀ M, ModLe M D → ModLe M F) →
      2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) ≤
        2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d)) :
    ∃ s, s ∈ cube r ∧ evA (asgB (nwD f Ss s)) D = true := by
  cases hc : Nat.decEq (cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r)) 0 with
  | isTrue h0 =>
    have hgap : 2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r) + Ss.length * d <
        2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length) := by
      rw [h0, Nat.mul_zero, Nat.zero_add]; exact hd
    match nw_recon_lv_down f Ss r q a d D hS hI hgap with
    | ⟨F, hF, hlv, hdp, hm, hA⟩ => exact absurd (hH F hF hlv hdp hm) (Nat.not_le_of_gt hA)
  | isFalse h0 => exact cnt_pos_ex _ _ (Nat.pos_of_ne_zero h0)

variable (m t kk M : Nat)

theorem hit_prefix_lv (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (hM : M ≤ (k m + 1) ^ kk) (d : Nat)
    (f : List Bool → Bool) (D : AF)
    (hd : M * d < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * cntT (fun L => evA (asgB L) D) (cube M))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1 →
      lvA F ≤ lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk))) →
      dpA F ≤ dpA D + 2 → (∀ N, ModLe N D → ModLe N F) →
      2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
        2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    ∃ s, s ∈ cube (2 * ((k m + 1) * 2 ^ (t + 1))) ∧ evA (asgB (nwD f (tkL M (desC m t kk)) s)) D = true := by
  have hlen : (tkL M (desC m t kk)).length = M := len_tkL M _ ((len_desC m t kk).symm ▸ hM)
  have hsj : ∀ j, j < M → Sj (tkL M (desC m t kk)) j = setC (k m) (t + 1) (pp (k m) kk j) := fun j hj =>
    (ntL_tkL M _ j hj).trans (sj_desC m t kk j (Nat.lt_of_lt_of_le hj hM))
  refine nw_hit_lv f (tkL M (desC m t kk)) _ ((k m + 1) * 2 ^ (t + 1)) (2 ^ t * (k m + 1 + kk)) d D
    (fun j hj => ?_) (fun j i hji hi => ?_) (hlen.symm ▸ hd) (hlen.symm ▸ hH)
  · rw [hlen] at hj
    rw [hsj j hj]
    exact ⟨len_setC _ _ _, nd_setC _ _ _, lt_setC _ _ _⟩
  · rw [hlen] at hi
    rw [hsj i hi, hsj j (Nat.lt_trans hji hi)]
    have hi' := Nat.lt_of_lt_of_le hi hM
    have fi := pp_facts (k m) kk i hi'
    have fj := pp_facts (k m) kk j (Nat.lt_trans hji hi')
    exact concat_agr t m hp kk hT _ _ fi.1 fj.1 fi.2 fj.2 (pp_ne (k m) kk j i hji hi')

/-- **The seed scan over the prefix design, hardness against a finite family.** -/
theorem scan_prefix_lv (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (hM : M ≤ (k m + 1) ^ kk) (d : Nat)
    (f : List Bool → Bool) (D : AF) :
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      (∀ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1 →
      lvA F ≤ lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (2 ^ t * (k m + 1 + kk))) →
        dpA F ≤ dpA D + 2 → (∀ N, ModLe N D → ModLe N F) →
        2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 *
            cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
          2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) :=
  ⟨(scan_prefix m t kk M hp hT hM d f D).1,
   fun hdense hd hH => scan_dense _ _ _ (hit_prefix_lv m t kk M hp hT hM d f D (dense_gap _ _ d _ hdense hd) hH)⟩

end LibAccLvRecon

#print axioms LibAccLvRecon.lv_sub
#print axioms LibAccLvRecon.lvL_sub
#print axioms LibAccLvRecon.lvL_term
#print axioms LibAccLvRecon.lvL_rows
#print axioms LibAccLvRecon.lv_dnf
#print axioms LibAccLvRecon.lv_cst
#print axioms LibAccLvRecon.sigE_lv
#print axioms LibAccLvRecon.lv_predF
#print axioms LibAccLvRecon.nw_recon_lv
#print axioms LibAccLvRecon.nw_recon_lv_down
#print axioms LibAccLvRecon.nw_hit_lv
#print axioms LibAccLvRecon.hit_prefix_lv
#print axioms LibAccLvRecon.scan_prefix_lv
