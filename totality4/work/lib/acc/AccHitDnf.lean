/-
  lib/acc/AccHitDnf.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): hitting sets and the
  seed scan with the depth-preserving reconstruction. The hardness hypothesis now only quantifies over formulas F in the
  ACC class of the test with two more layers (dpA F ≤ dpA D + 2, every modulus bound of D holds for F), of size
  ≤ |D| + 1 + lv(D)·(2^a(1+a)+1) + 1. For the prefix of the concatenated design this gives scan_prefix_dnf.
    nw_recon_dnf_down, nw_hit_dnf        generic design
    hit_prefix_dnf, scan_prefix_dnf      the concatenated design, output length M ≤ p^kk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWDnf

namespace LibAccHitDnf
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccNWPolys LibAccNWDesSeed LibAccNWDesThm LibAccNWThmDown LibAccNWHit LibAccNWDnf LibAccModelTr
open LibAccNWGen LibAccNWPiece LibAccConcatPos LibAccConcatAgr LibAccConcatHit LibAccConcatPrefix LibAccScan
open LibEulerCrit LibZp LibFFInst

variable (f : List Bool → Bool) (Ss : List (List Nat)) (r : Nat)

theorem nw_recon_dnf_down (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hgap : 2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r) + Ss.length * d <
      2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length)) :
    ∃ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ a * (1 + a) + 1) + 1 ∧ dpA F ≤ dpA D + 2 ∧
      (∀ M, ModLe M D → ModLe M F) ∧
      2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d) <
        2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) := by
  refine nw_recon_dnf f Ss r q a d (.neg D) hS hI ?_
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

/-- **Hitting set from a design and a function hard for the class of the test (two more layers).** -/
theorem nw_hit_dnf (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hd : Ss.length * d < 2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ a * (1 + a) + 1) + 1 → dpA F ≤ dpA D + 2 →
      (∀ M, ModLe M D → ModLe M F) →
      2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) ≤
        2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d)) :
    ∃ s, s ∈ cube r ∧ evA (asgB (nwD f Ss s)) D = true := by
  cases hc : Nat.decEq (cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r)) 0 with
  | isTrue h0 =>
    have hgap : 2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r) + Ss.length * d <
        2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length) := by
      rw [h0, Nat.mul_zero, Nat.zero_add]; exact hd
    match nw_recon_dnf_down f Ss r q a d D hS hI hgap with
    | ⟨F, hF, hdp, hm, hA⟩ => exact absurd (hH F hF hdp hm) (Nat.not_le_of_gt hA)
  | isFalse h0 => exact cnt_pos_ex _ _ (Nat.pos_of_ne_zero h0)

variable (m t kk M : Nat)

theorem hit_prefix_dnf (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (hM : M ≤ (k m + 1) ^ kk) (d : Nat)
    (f : List Bool → Bool) (D : AF)
    (hd : M * d < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * cntT (fun L => evA (asgB L) D) (cube M))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1 →
      dpA F ≤ dpA D + 2 → (∀ N, ModLe N D → ModLe N F) →
      2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
        2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    ∃ s, s ∈ cube (2 * ((k m + 1) * 2 ^ (t + 1))) ∧ evA (asgB (nwD f (tkL M (desC m t kk)) s)) D = true := by
  have hlen : (tkL M (desC m t kk)).length = M := len_tkL M _ ((len_desC m t kk).symm ▸ hM)
  have hsj : ∀ j, j < M → Sj (tkL M (desC m t kk)) j = setC (k m) (t + 1) (pp (k m) kk j) := fun j hj =>
    (ntL_tkL M _ j hj).trans (sj_desC m t kk j (Nat.lt_of_lt_of_le hj hM))
  refine nw_hit_dnf f (tkL M (desC m t kk)) _ ((k m + 1) * 2 ^ (t + 1)) (2 ^ t * (k m + 1 + kk)) d D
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

/-- **The seed scan over the prefix design, with hardness only against the ACC class of the test.** -/
theorem scan_prefix_dnf (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (hM : M ≤ (k m + 1) ^ kk) (d : Nat)
    (f : List Bool → Bool) (D : AF) :
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      (∀ F : AF, szA F ≤ szA D + 1 + lvA D * (2 ^ (2 ^ t * (k m + 1 + kk)) * (1 + 2 ^ t * (k m + 1 + kk)) + 1) + 1 →
        dpA F ≤ dpA D + 2 → (∀ N, ModLe N D → ModLe N F) →
        2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 *
            cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
          2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) :=
  ⟨(scan_prefix m t kk M hp hT hM d f D).1,
   fun hdense hd hH => scan_dense _ _ _ (hit_prefix_dnf m t kk M hp hT hM d f D (dense_gap _ _ d _ hdense hd) hH)⟩

end LibAccHitDnf

#print axioms LibAccHitDnf.nw_recon_dnf_down
#print axioms LibAccHitDnf.nw_hit_dnf
#print axioms LibAccHitDnf.hit_prefix_dnf
#print axioms LibAccHitDnf.scan_prefix_dnf
