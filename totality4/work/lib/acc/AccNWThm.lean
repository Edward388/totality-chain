/-
  lib/acc/AccNWThm.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the Nisan–Wigderson
  reconstruction theorem for the explicit generator, in the form agreed with window 5 (REQUESTS 2026-12-19 20:14/20:16:
  an AF formula exists, the advantage in multiplied form without division, the prime fixed by Prime1 (k m), i.e.
  p = q = k m + 1 = 2m + 3, the generator degree kk separate). Seeds have N = q·q bits, outputs M = q^kk bits.
  If an AF distinguisher D accepts generator outputs more often than uniform words by the margin M·d (in the
  multiplied count form of AccPrgHybStr.prg_hyb_up), then some AF formula F of size ≤ |D| + leaves(D)·5·2^(kk−1) + 1
  agrees with f on many inputs:
      2^q · (2^N·2^M + 2d) < 2^N·2^M·2 · #{y ∈ cube q : F(y) = f(y)}.
  The chain: hybrid gap (prg_hyb_up) → predictor count (prg_pred, cr_eq) → advice fixing (adv_fix) →
  reconstruction value (T_lay) and size (recon_size with the design bound design_ne, pp_facts, pp_ne).
    sig_sz        every piece of the substitution has size ≤ 5·2^(kk−1)
    nw_recon      the theorem above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWPolys

namespace LibAccNWThm
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccAFTable LibAccNWRecon LibAccNWAssemble LibAccPrgNextBit
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgHybStr LibAccPrgLink LibAccNWGen LibAccNWSeed
open LibAccNWRecount LibAccNWAdv LibAccNWPiece LibAccNWDesignQ LibAccNWPolys DetChain LibRing LibPoly LibMod LibZp LibEulerCrit LibLegSum LibFFInst LibAccNWDesign LibAccNWFq

variable (m : Nat)

theorem five_pow (kk : Nat) : 1 ≤ 5 * 2 ^ (kk - 1) :=
  Nat.le_trans (LibAccEwParam.one_le_pow 2 (by decide) (kk - 1)) (Nat.le_mul_of_pos_left _ (by decide))

/-- **The pieces of the substitution are small.** -/
theorem sig_sz (hp : Prime1 (k m)) (kk : Nat) (f : List Bool → Bool) (i : Nat) (c : Bool) (z u : List Bool)
    (hi : i < (k m + 1) ^ kk) (j : Nat) : szA (sig (k m) f kk i c z u j) ≤ 5 * 2 ^ (kk - 1) := by
  unfold sig
  cases hd : Nat.decLt j i with
  | isTrue hj =>
    show szA (lkA _ _ _) ≤ _
    have fi := pp_facts (k m) kk i hi
    have fj := pp_facts (k m) kk j (Nat.lt_trans hj hi)
    have ha := design_ne m hp kk (pp (k m) kk i) (pp (k m) kk j) fi.1 fj.1 fi.2 fj.2 (pp_ne (k m) kk j i hj hi)
    exact lk_sigma_sz kk _ ha _ _
  | isFalse _ =>
    cases Nat.decEq j i with
    | isTrue _ => show szA (cst c) ≤ _; rw [sz_cst]; exact five_pow kk
    | isFalse _ => show szA (cst (bt j u)) ≤ _; rw [sz_cst]; exact five_pow kk

/-- **The Nisan–Wigderson reconstruction theorem for the explicit generator.** -/
theorem nw_recon (hp : Prime1 (k m)) (kk d : Nat) (f : List Bool → Bool) (D : AF)
    (hgap : 2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)) + (k m + 1) ^ kk * d <
      2 ^ ((k m + 1) ^ kk) * cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1)))) :
    ∃ F : AF, szA F ≤ szA D + lvA D * (5 * 2 ^ (kk - 1)) + 1 ∧
      2 ^ (k m + 1) * (2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) + 2 * d) <
        2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube (k m + 1)) := by
  have hG : ∀ s : List Bool, s.length = (k m + 1) * (k m + 1) → (Gn (k m) f kk s).length = (k m + 1) ^ kk :=
    fun s _ => len_Gn (k m) f kk s
  match prg_hyb_up (Gn (k m) f kk) (fun L => evA (asgB L) D) _ _ d hG hgap with
  | ⟨i, hi, hgi⟩ =>
    have h2 := prg_pred (Gn (k m) f kk) (fun L => evA (asgB L) D) _ _ i d hG hi hgi
    rw [cr_eq] at h2
    match adv_fix (k m) ((k m + 1) ^ kk) (pp (k m) kk i) (fun s u c => Tn (k m) f kk D i s u c) _ d h2 with
    | ⟨z, u, c, _, _, _, h3⟩ =>
      refine ⟨predF c (subA (sig (k m) f kk i c z u) D), recon_size kk c _ D (sig_sz m hp kk f i c z u hi), ?_⟩
      have e : cntT (fun y => Tn (k m) f kk D i (lay (k m) (pp (k m) kk i) y z) u c) (cube (k m + 1)) =
          cntT (fun y => beq' (evA (asgB y) (predF c (subA (sig (k m) f kk i c z u) D))) (f y)) (cube (k m + 1)) :=
        cnt_congr (k m + 1) _ _ (fun y hy => T_lay (k m) f kk D i c z u y hi hy)
      rw [← e]
      exact h3

end LibAccNWThm

#print axioms LibAccNWThm.five_pow
#print axioms LibAccNWThm.sig_sz
#print axioms LibAccNWThm.nw_recon
