/-
  lib/acc/AccSig3XorBk.lean — T46 shared library, P vs NP cell 5' (round 975, W66deg D5). **XOR-of-MOD_6 circuits
  deciding Sigma_3-SAT need m^(2^k) / K wires for every k.** The bit-k template tBk k W n = cst (hdr W) ++
  tCnfB W (tmplBk k n) of AccBkProj uses every input bit once (invr_tBk, inj_tBk); positions and the split of a
  weighted sum into a constant plus a projected sum (pos_tBk, split_ptK, sw_projK) are as in AccSig3XorQuart.
  sig3_xor_bk: a depth-2 circuit with XOR top and bottom gates y -> h_i((sum_j a_ij y_j) mod 6), a_ij < 6, deciding
  Sig3Lang at length |tBk k W n| (2^k = e + 2, n + 2k + 4 <= 2^W) has m^(e+2) <= 2 Kc (e+1) W whenever
  m (e + 2) <= n, W the number of nonzero weights (AccBkMain.main_bk on the projection). Lean 4 core only, proofs by
  hand, no axioms.
-/
import lib.acc.AccBkProj
import lib.acc.AccBkMain
import lib.acc.AccSig3XorQuart
namespace LibAccSig3XorBk
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le)
open LibAccHashSum (gsum_swap gsum_pt)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF)
open LibAccGateMerge (xsF_congr)
open LibAccSig3Bin (Sig3Lang encSig3 hdr)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill Inj)
open LibAccBinCnf (fill fillB cst tCnfB)
open LibAccNechCount (rng)
open LibAccB2Inj (invr invr_app invr_cst invr_cnf sgnF_app sgnF_unit sgnF_const app_nil' inj_of_nd nd_rng rng_lt mem_invr)
open LibAccSig3Mod3 (len_fill)
open LibAccCntInj (cX_inj)
open LibAccSig3NLogN (findP findP_spec getT_of_mem mem_rng cb sw_gsum gsum_add gsum_zero')
open LibAccGateWin (ind_mono)
open LibAccSig3Xor (xsF_comp bool_of_iff cntB_cX)
open LibAccSig3XorQuad (md6_lt)
def tBk (k W n : Nat) : List (Bool ⊕ Nat) := cst (hdr W) ++ tCnfB W (LibAccBkProj.tmplBk k n)
theorem invr_tBk (k W n : Nat) : invr (cst (hdr W) ++ tCnfB W (LibAccBkProj.tmplBk k n)) = rng n := by
  rw [invr_app, invr_cst, invr_cnf, LibAccBkProj.tmplBk, sgnF_app, sgnF_unit, sgnF_const, app_nil']; rfl
theorem inj_tBk (k W n : Nat) : Inj (cst (hdr W) ++ tCnfB W (LibAccBkProj.tmplBk k n)) :=
  inj_of_nd _ (by rw [invr_tBk]; exact nd_rng n)
/-- Every input bit p < n has a position in tB. -/
theorem pos_tBk (k W n p : Nat) (hp : p < n) : getT (tBk k W n) (findP p (tBk k W n)) = .inr p ∧ findP p (tBk k W n) < (tBk k W n).length := by
  have hm : p ∈ invr (tBk k W n) := by
    show p ∈ invr (LibAccBinCnf.cst (LibAccSig3Bin.hdr W) ++ LibAccBinCnf.tCnfB W (LibAccBkProj.tmplBk k n))
    rw [invr_tBk]; exact mem_rng n p hp
  obtain ⟨j, hj⟩ := getT_of_mem p _ hm
  exact findP_spec p _ j hj
theorem tBk_lt (k W n j p : Nat) (h : getT (tBk k W n) j = .inr p) : p < n := by
  have hm := mem_invr p (tBk k W n) j h
  have e : invr (tBk k W n) = LibAccNechCount.rng n := invr_tBk k W n
  rw [e] at hm; exact rng_lt n p hm
/-- Pointwise split of one template position. -/
theorem split_ptK (k W n : Nat) (a : Nat → Nat) (x : Nat → Bool) (j : Nat) :
    cond (fillB x (getT (tBk k W n) j)) (a j) 0
      = cond (cb (getT (tBk k W n) j)) (a j) 0
        + gsum (fun p => cond (Nat.beq (findP p (tBk k W n)) j) (cond (x p) (a j) 0) 0) n := by
  cases e : getT (tBk k W n) j with
  | inl b =>
    rw [gsum_zero' _ n (fun p hp => by
      have hs := (pos_tBk k W n p hp).1
      have hne : findP p (tBk k W n) ≠ j := fun ej => by rw [ej, e] at hs; cases hs
      rw [LibAccSig3NLogN.beq_false_of_ne _ _ hne]; rfl)]
    rfl
  | inr p0 =>
    have hp0 : p0 < n := tBk_lt k W n j p0 e
    have hc : ∀ p, p < n → Nat.beq (findP p (tBk k W n)) j = Nat.beq p0 p := by
      intro p hp
      have hs := (pos_tBk k W n p hp).1
      cases hb : Nat.beq p0 p with
      | true =>
        have ep : p0 = p := LibMod.beq_true hb
        rw [← ep] at hs
        have ej : findP p0 (tBk k W n) = j := inj_tBk k W n _ _ p0 hs e
        rw [← ep, ej, LibMod.beq_self]
      | false =>
        apply LibAccSig3NLogN.beq_false_of_ne
        intro ej
        rw [ej, e] at hs
        have : p0 = p := Sum.inr.inj hs
        rw [this, LibMod.beq_self] at hb; exact Bool.noConfusion hb
    rw [gsum_congr _ (fun p => cond (Nat.beq p0 p) ((fun q => cond (x q) (a j) 0) p) 0) n
      (fun p hp => by rw [hc p hp]), gsum_pt (fun q => cond (x q) (a j) 0) p0 n hp0]
    show cond (x p0) (a j) 0 = 0 + cond (x p0) (a j) 0
    rw [Nat.zero_add]
/-- Projected weights. -/
def aPK (k W n : Nat) (a : Nat → Nat) : Nat → Nat := fun p => a (findP p (tBk k W n))
/-- **Weighted sums under the template: constant + projected sum.** -/
theorem sw_projK (k W n : Nat) (a : Nat → Nat) (x : Nat → Bool) :
    sw a (fun j => fillB x (getT (tBk k W n) j)) (tBk k W n).length
      = sw a (fun j => cb (getT (tBk k W n) j)) (tBk k W n).length + sw (aPK k W n a) x n := by
  rw [sw_gsum, sw_gsum, sw_gsum, gsum_congr _ _ _ (fun j _ => split_ptK k W n a x j), gsum_add, gsum_swap]
  congr 1
  apply gsum_congr
  intro p hp
  exact gsum_pt (fun j => cond (x p) (a j) 0) _ _ (pos_tBk k W n p hp).2
/-- **XOR-of-MOD_6 circuits (weights below 6) deciding Sigma_3-SAT on the bit-k template (2^k = e + 2): m^(e+2) <= 2 Kc (e+1) W.** -/
theorem sig3_xor_bk (k e n W m : Nat) (hk : 2 ^ k = e + 2) (hW : n + (k + k + 4) ≤ 2 ^ W) (hm : m * (e + 2) ≤ n) (a : Nat → Nat → Nat)
    (hw : ∀ i j, a i j < 6) (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tBk k W n).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tBk k W n).length))) r (getB y) = true ↔ Sig3Lang y)) :
    m ^ (e + 2) ≤ 2 * LibAccBkGate.Kc (e + 1) * gsum (fun i => cX (Ns a i) (tBk k W n).length) r := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tBk k W n) j)) (tBk k W n).length
  let a' : Nat → Nat → Nat := fun g p => cond (Nat.blt g r) (aPK k W n (a g) p) 0
  let h' : Nat → Nat → Bool := fun g v => h g (md 6 (c g + v))
  have hw' : ∀ g e, a' g e < 6 := fun g e => by
    show cond (Nat.blt g r) (a g (findP e (tBk k W n))) 0 < 6
    cases Nat.blt g r
    · exact Nat.zero_lt_succ 5
    · exact hw g _
  have gate : ∀ x : Nat → Bool, ∀ g, g < r → h' g (md 6 (sw (a' g) x n))
      = h g (md 6 (sw (a g) (getB (fill x (tBk k W n))) (tBk k W n).length)) := by
    intro x g hg
    have hb : Nat.blt g r = true := Nat.ble_eq_true_of_le hg
    have e1 : sw (a' g) x n = sw (aPK k W n (a g)) x n := by
      rw [sw_gsum, sw_gsum]
      exact gsum_congr _ _ _ (fun j _ => by
        show cond (x j) (cond (Nat.blt g r) (aPK k W n (a g) j) 0) 0 = cond (x j) (aPK k W n (a g) j) 0
        rw [hb]; rfl)
    show h g (md 6 (c g + md 6 (sw (a' g) x n))) = _
    rw [e1, LibMod.md_add_r (by decide), ← sw_projK,
      sw_congr (a g) _ (fun j => fillB x (getT (tBk k W n) j)) _ (fun j _ => getB_fill x (tBk k W n) j)]
  have hC : ∀ x : Nat → Bool, xsF (fun g y => h' g (md 6 (sw (a' g) y n))) r x = LibAccBkNz.bk k (cntB x n) := by
    intro x
    rw [xsF_congr _ (fun i y => (fun i y => h i (md 6 (sw (a i) y (tBk k W n).length))) i
        (getB (fill y (tBk k W n)))) x r (fun i hi => gate x i hi),
      xsF_comp (fun i y => h i (md 6 (sw (a i) y (tBk k W n).length))) (fun y => getB (fill y (tBk k W n))) x r,
      cntB_cX]
    have hy := hD (fill x (tBk k W n)) (len_fill _ _)
    have he : fill x (tBk k W n) = encSig3 W (LibAccCoEdCnf.unitX x n ++ LibAccCtrK.ctrK k n) :=
      (LibAccBkProj.encBk_fill x k n W).symm
    rw [he] at hy ⊢
    have hi := LibAccB2Proj.lang_iff W _ (LibAccBkProj.wfBk x k n W hW)
    have hs := LibAccCtrK.sig3_bk x k n
    exact bool_of_iff _ _ (Iff.trans hy (Iff.trans hi hs))
  have wm := LibAccBkMain.main_bk h' a' r n m k e hw' hk hm hC
  have ws : LibAccW65Stmt.wiresM a' r n = gsum (fun g => gsum (fun x => ind (!Nat.beq (a' g x) 0)) n) r := rfl
  rw [ws] at wm
  refine Nat.le_trans wm (Nat.mul_le_mul_left _ (gsum_le _ _ r (fun i hi => ?_)))
  have hb : Nat.blt i r = true := Nat.ble_eq_true_of_le hi
  refine Nat.le_trans (gsum_le _ (fun p => ind (Ns a i (findP p (tBk k W n)))) n (fun p _ => ind_mono _ _ (fun e => ?_)))
    (cX_inj (fun p => findP p (tBk k W n)) _ n (Ns a i) (fun p hp => (pos_tBk k W n p hp).2)
      (fun p q hp hq e => by
        have h1 := (pos_tBk k W n p hp).1
        have h2 := (pos_tBk k W n q hq).1
        rw [e] at h1; rw [h1] at h2; exact Sum.inr.inj h2))
  revert e
  show (!Nat.beq (cond (Nat.blt i r) (a i (findP p (tBk k W n))) 0) 0) = true →
    (!(Nat.beq (md 6 (a i (findP p (tBk k W n)))) 0)) = true
  rw [hb, md6_lt _ (hw i _)]
  exact id
end LibAccSig3XorBk

#print axioms LibAccSig3XorBk.tBk
#print axioms LibAccSig3XorBk.invr_tBk
#print axioms LibAccSig3XorBk.inj_tBk
#print axioms LibAccSig3XorBk.pos_tBk
#print axioms LibAccSig3XorBk.tBk_lt
#print axioms LibAccSig3XorBk.split_ptK
#print axioms LibAccSig3XorBk.aPK
#print axioms LibAccSig3XorBk.sw_projK
#print axioms LibAccSig3XorBk.sig3_xor_bk
