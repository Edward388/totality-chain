/-
  lib/acc/AccNWHitDes.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): the generator over an
  arbitrary design as a hitting set. Given a design (sets of q distinct seed positions below r, earlier common
  positions < a) and f with no AF formula of size ≤ |D| + 1 + leaves(D)·5·2^(a−1) + 1 agreeing on a counted majority
  (multiplied form), every AF test accepting more than M·d / 2^r of the M-bit words accepts some generator output.
  So the remaining inputs of the GAP-UNSAT route are exactly a design with r < M and such an f.
    nw_recon_des_down     the reconstruction when the generator is accepted less often (negated test)
    nw_hit_des            the hitting-set theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWNeg

namespace LibAccNWHitDes
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccNWPolys LibAccNWDesSeed LibAccNWDesThm LibAccNWThmDown LibAccNWHit

variable (f : List Bool → Bool) (Ss : List (List Nat)) (r : Nat)

theorem nw_recon_des_down (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hgap : 2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r) + Ss.length * d <
      2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length)) :
    ∃ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (a - 1)) + 1 ∧
      2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d) <
        2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) := by
  refine nw_recon_des f Ss r q a d (.neg D) hS hI ?_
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

/-- **Hitting set from a design and a hard function.** -/
theorem nw_hit_des (q a d : Nat) (D : AF)
    (hS : ∀ j, j < Ss.length → (Sj Ss j).length = q ∧ Nd (Sj Ss j) ∧ ∀ t, t ∈ Sj Ss j → t < r)
    (hI : ∀ j i, j < i → i < Ss.length → (agrD (Sj Ss i) (Sj Ss j)).length + 1 ≤ a)
    (hd : Ss.length * d < 2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (a - 1)) + 1 →
      2 ^ r * 2 ^ Ss.length * 2 * cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) ≤
        2 ^ q * (2 ^ r * 2 ^ Ss.length + 2 * d)) :
    ∃ s, s ∈ cube r ∧ evA (asgB (nwD f Ss s)) D = true := by
  cases hc : Nat.decEq (cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r)) 0 with
  | isTrue h0 =>
    have hgap : 2 ^ Ss.length * cntT (fun s => evA (asgB (nwD f Ss s)) D) (cube r) + Ss.length * d <
        2 ^ r * cntT (fun L => evA (asgB L) D) (cube Ss.length) := by
      rw [h0, Nat.mul_zero, Nat.zero_add]; exact hd
    match nw_recon_des_down f Ss r q a d D hS hI hgap with
    | ⟨F, hF, hA⟩ => exact absurd (hH F hF) (Nat.not_le_of_gt hA)
  | isFalse h0 => exact cnt_pos_ex _ _ (Nat.pos_of_ne_zero h0)

end LibAccNWHitDes

#print axioms LibAccNWHitDes.nw_recon_des_down
#print axioms LibAccNWHitDes.nw_hit_des
