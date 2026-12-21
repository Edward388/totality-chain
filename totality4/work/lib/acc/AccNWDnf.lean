/-
  lib/acc/AccNWDnf.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): the Nisan–Wigderson
  reconstruction with depth-2 lookups. Replacing the decision-list lookups of nw_recon_des by the DNF lookups of
  AccDnfLook gives a reconstructed formula F with depth ≤ depth(D) + 2 and the moduli of D (ModLe M D → ModLe M F), and
  size ≤ |D| + lv(D)·(2^a·(1+a) + 1) + 1. So a test D in a fixed ACC class yields an approximator of f in the same
  class with two more layers, which is what the hardness input needs.
    sigE, sigE_ev, sig_ev_E, recon_pred_E      the substitution and its value
    pw_mono, sigE_sz, sigE_dp, sigE_mod        size, depth, moduli of the pieces
    nw_recon_dnf                               the reconstruction with depth and modulus control
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDnfLook

namespace LibAccNWDnf
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccAFTable LibAccPrgTable LibAccNWRecon LibAccNWAssemble
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgHybStr LibAccPrgNextBit LibAccPrgLink LibAccNWGen
open LibAccNWAvg LibAccNWAdv LibAccNWPiece LibAccNWThm LibAccNWPolys LibAccNWDesSeed LibAccNWDesThm LibAccDnfLook
open LibAccModelTr

theorem pw_mono (a : Nat) : ∀ b, a ≤ b → 2 ^ a ≤ 2 ^ b
  | b, h => match Nat.le.dest h with
    | ⟨k, hk⟩ => hk ▸ go a k
where
  go (a : Nat) : ∀ k, 2 ^ a ≤ 2 ^ (a + k)
    | 0 => Nat.le_refl _
    | k + 1 => Nat.le_trans (go a k) (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_of_eq (show 2 ^ (a + k) + 2 ^ (a + k) = 2 ^ (a + k) * 2 by lib_nat)))

variable (f : List Bool → Bool) (Ss : List (List Nat)) (r : Nat)

def sigE (i : Nat) (c : Bool) (z u : List Bool) (j : Nat) : AF :=
  match Nat.decLt j i with
  | isTrue _ => dnfA (agrD (Sj Ss i) (Sj Ss j)).length
      (fun vals => f (fillD (Sj Ss i) (fun t => bt t z) (Sj Ss j) vals))
      (agrD (Sj Ss i) (Sj Ss j))
  | isFalse _ => match Nat.decEq j i with
    | isTrue _ => cst c
    | isFalse _ => cst (bt j u)

theorem sigE_ev (x : Nat → Bool) (i : Nat) (c : Bool) (z u : List Bool) (j : Nat) :
    evA x (sigE f Ss i c z u j) = evA x (sigD f Ss i c z u j) := by
  unfold sigE sigD
  cases Nat.decLt j i with
  | isTrue _ =>
    show evA x (dnfA _ _ _) = evA x (lkA _ _ _)
    rw [dnf_ev x _ _ _ rfl, lk_sigma_ev x _ _ rfl]
  | isFalse _ => rfl

theorem sig_ev_E (hr : ∀ j, j < Ss.length → ∀ t, t ∈ Sj Ss j → t < r)
    (i : Nat) (c : Bool) (z u y : List Bool) (hi : i < Ss.length) (j : Nat) :
    evA (asgB y) (sigE f Ss i c z u j) = bt j (wLD f Ss i c (layD r (Sj Ss i) y z) u) :=
  (sigE_ev f Ss (asgB y) i c z u j).trans (sig_ev_des f Ss r hr i c z u y hi j)

theorem recon_pred_E (hr : ∀ j, j < Ss.length → ∀ t, t ∈ Sj Ss j → t < r)
    (D : AF) (i : Nat) (c : Bool) (z u y : List Bool) (hi : i < Ss.length) :
    evA (asgB y) (predF c (subA (sigE f Ss i c z u) D)) =
      pred (evA (asgB (wLD f Ss i false (layD r (Sj Ss i) y z) u)) D)
        (evA (asgB (wLD f Ss i true (layD r (Sj Ss i) y z) u)) D) c := by
  rw [recon_val (asgB y) c _ D (asgB (wLD f Ss i c (layD r (Sj Ss i) y z) u))
    (fun j => (sig_ev_E f Ss r hr i c z u y hi j).trans (LibAccNWSeed.projB_bt j _).symm)]
  cases c <;> rfl

theorem sigE_sz (a : Nat) (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (i : Nat) (c : Bool) (z u : List Bool) (hi : i < Ss.length) (j : Nat) :
    szA (sigE f Ss i c z u j) ≤ 2 ^ a * (1 + a) + 1 := by
  unfold sigE
  cases Nat.decLt j i with
  | isTrue hj =>
    show szA (dnfA _ _ _) ≤ _
    have ha : (agrD (Sj Ss i) (Sj Ss j)).length ≤ a := Nat.le_of_succ_le (hI j i hj hi)
    exact Nat.le_trans (sz_dnf _ _ _ rfl) (Nat.add_le_add_right
      (Nat.mul_le_mul (pw_mono _ _ ha) (Nat.add_le_add_left ha 1)) 1)
  | isFalse _ =>
    cases Nat.decEq j i with
    | isTrue _ => show szA (cst c) ≤ _; rw [sz_cst]; exact Nat.le_add_left 1 _
    | isFalse _ => show szA (cst (bt j u)) ≤ _; rw [sz_cst]; exact Nat.le_add_left 1 _

theorem dp_cst (b : Bool) : dpA (cst b) ≤ 2 := by
  cases b with
  | true => exact Nat.le_succ 1
  | false => exact Nat.le_succ 1

theorem mod_cst (M : Nat) (b : Bool) : ModLe M (cst b) := by
  cases b with
  | true => exact trivial
  | false => exact trivial

theorem sigE_dp (i : Nat) (c : Bool) (z u : List Bool) (j : Nat) : dpA (sigE f Ss i c z u j) ≤ 2 := by
  unfold sigE
  cases Nat.decLt j i with
  | isTrue _ => exact dp_dnf _ _ _
  | isFalse _ =>
    cases Nat.decEq j i with
    | isTrue _ => exact dp_cst c
    | isFalse _ => exact dp_cst (bt j u)

theorem sigE_mod (M i : Nat) (c : Bool) (z u : List Bool) (j : Nat) : ModLe M (sigE f Ss i c z u j) := by
  unfold sigE
  cases Nat.decLt j i with
  | isTrue _ => exact mod_dnf M _ _ _
  | isFalse _ =>
    cases Nat.decEq j i with
    | isTrue _ => exact mod_cst M c
    | isFalse _ => exact mod_cst M (bt j u)

/-- **The reconstruction with depth-2 lookups: depth + 2, same moduli.** -/
theorem nw_recon_dnf (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hgap : 2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length) + Ss.length * d <
      2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r)) :
    ∃ F : AF, szA F ≤ szA D + lvA D * (2 ^ a * (1 + a) + 1) + 1 ∧ dpA F ≤ dpA D + 2 ∧
      (∀ M, ModLe M D → ModLe M F) ∧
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
        ?_, ?_, ?_⟩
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

end LibAccNWDnf

#print axioms LibAccNWDnf.pw_mono
#print axioms LibAccNWDnf.sigE_ev
#print axioms LibAccNWDnf.sig_ev_E
#print axioms LibAccNWDnf.recon_pred_E
#print axioms LibAccNWDnf.sigE_sz
#print axioms LibAccNWDnf.dp_cst
#print axioms LibAccNWDnf.mod_cst
#print axioms LibAccNWDnf.sigE_dp
#print axioms LibAccNWDnf.sigE_mod
#print axioms LibAccNWDnf.nw_recon_dnf
