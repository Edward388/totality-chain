/-
  lib/acc/AccSig3Xor.lean — T46 shared library, P vs NP cell 5' (round 761). **Quadratic wires for XOR-of-MOD_6
  circuits deciding Sigma_3-SAT.** A depth-2 circuit whose top gate is a XOR and whose bottom gates are
  y -> h_i((sum_j a_ij y_j) mod 6) with 0/1 weights a_ij, deciding Sig3Lang at the length N = |tB W n| of the b2
  template, has n * n <= n + 22 W (sig3_xor), W the number of nonzero weights: projecting to the template (sw_proj)
  shifts each gate by a constant count, which is absorbed into a new 6-bit gate code (e6, Fm_e6), and AccWires2.wires2
  applies. With N <= n (137 W' + 178) (AccSig3NForm.len_le, W' the code width) this is W = Omega(N^2 / log^2 N).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWires2
import lib.acc.AccSig3NLogN
import lib.acc.AccB2Circ
namespace LibAccSig3Xor
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccMod3Gates (sz sz_gsum)
open LibAccSubPeriod (Fm)
open LibAccLucasCoef (hb)
open LibAccGateMerge (gF xsF_congr)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccB2Forms (bit1)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccSig3Mod3 (tB len_fill)
open LibAccBinCnf (fill fillB)
open LibAccCntInj (cX_inj)
open LibAccSig3NLogN (findP pos_tB cb aP sw_proj)
open LibAccGateWin (ind_mono)
open LibAccWires2 (wires2)

/-- The 6-bit code of a function on Z_6. -/
def e6 (f : Nat → Bool) : Nat :=
  cond (f 0) 1 0 + cond (f 1) 2 0 + cond (f 2) 4 0 + cond (f 3) 8 0 + cond (f 4) 16 0 + cond (f 5) 32 0

theorem e6_lt (f : Nat → Bool) : e6 f < 64 := by
  unfold e6
  generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3; generalize f 4 = a4; generalize f 5 = a5
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> decide

theorem hb_e6 (f : Nat → Bool) : ∀ b, b < 6 → hb (e6 f) b = f b
  | 0, _ => by
    unfold e6
    generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3; generalize f 4 = a4; generalize f 5 = a5
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
  | 1, _ => by
    unfold e6
    generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3; generalize f 4 = a4; generalize f 5 = a5
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
  | 2, _ => by
    unfold e6
    generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3; generalize f 4 = a4; generalize f 5 = a5
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
  | 3, _ => by
    unfold e6
    generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3; generalize f 4 = a4; generalize f 5 = a5
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
  | 4, _ => by
    unfold e6
    generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3; generalize f 4 = a4; generalize f 5 = a5
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
  | 5, _ => by
    unfold e6
    generalize f 0 = a0; generalize f 1 = a1; generalize f 2 = a2; generalize f 3 = a3; generalize f 4 = a4; generalize f 5 = a5
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
  | b + 6, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 6 b) h) (Nat.lt_irrefl 6)

theorem Fm_e6 (f : Nat → Bool) (w : Nat) : Fm (e6 f) w = f (md 6 w) :=
  hb_e6 f (md 6 w) (LibMod.md_lt (by decide) w)

theorem sw01 (a : Nat → Nat) (ha : ∀ j, a j ≤ 1) (x : Nat → Bool) :
    ∀ n, sw a x n = cntS (fun j => Nat.beq (a j) 1) x n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0 = cntS (fun j => Nat.beq (a j) 1) x n + cond (Nat.beq (a n) 1 && x n) 1 0
    rw [sw01 a ha x n]
    have h := ha n
    generalize a n = v at h ⊢
    match v, h with
    | 0, _ => cases x n <;> rfl
    | 1, _ => cases x n <;> rfl
    | k + 2, h => exact absurd h (by intro c; exact Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ c))

theorem cntB_cX (x : Nat → Bool) : ∀ n, cntB x n = LibAccB2Cnf.cX x n
  | 0 => rfl
  | n + 1 => by
    show cntB x n + cond (x n) 1 0 = LibAccB2Cnf.cX x n + cond (x n) 1 0
    rw [cntB_cX x n]

theorem xsF_comp (F : Nat → (Nat → Bool) → Bool) (φ : (Nat → Bool) → (Nat → Bool)) (x : Nat → Bool) :
    ∀ r, xsF (fun i y => F i (φ y)) r x = xsF F r (φ x)
  | 0 => rfl
  | r + 1 => by
    show xor (xsF (fun i y => F i (φ y)) r x) (F r (φ x)) = xor (xsF F r (φ x)) (F r (φ x))
    rw [xsF_comp F φ x r]

theorem bool_of_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.2 rfl) (fun e => Bool.noConfusion e)
  · exact absurd (h.1 rfl) (fun e => Bool.noConfusion e)
  · rfl

/-- **Quadratic wires for XOR-of-MOD_6 circuits deciding Sigma_3-SAT.** -/
theorem sig3_xor (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (ha : ∀ i j, a i j ≤ 1)
    (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y)) :
    (m + 1) * (m + 1) ≤ (m + 1) + 22 * gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tB W (m + 1)) j)) (tB W (m + 1)).length
  let S' : Nat → Nat → Bool := fun i p => Nat.beq (aP W (m + 1) (a i) p) 1
  let fm' : Nat → Nat := fun i => e6 (fun v => h i (md 6 (c i + v)))
  have gate : ∀ x : Nat → Bool, ∀ i, gF (m + 1) S' fm' i x
      = h i (md 6 (sw (a i) (getB (fill x (tB W (m + 1)))) (tB W (m + 1)).length)) := by
    intro x i
    show Fm (fm' i) (cntS (S' i) x (m + 1)) = _
    rw [Fm_e6, LibMod.md_add_r (by decide),
      ← sw01 (aP W (m + 1) (a i)) (fun p => ha i _) x (m + 1), ← sw_proj,
      sw_congr (a i) _ (fun j => fillB x (getT (tB W (m + 1)) j)) _ (fun j _ => getB_fill x (tB W (m + 1)) j)]
  have hC : ∀ x : Nat → Bool, xsF (gF (m + 1) S' fm') r x = b2f (cntB x (m + 1)) := by
    intro x
    rw [xsF_congr _ (fun i y => (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) i
        (getB (fill y (tB W (m + 1))))) x r (fun i _ => gate x i),
      xsF_comp (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) (fun y => getB (fill y (tB W (m + 1)))) x r,
      LibAccB2Circ.b2f_bit, cntB_cX]
    have hy := hD (fill x (tB W (m + 1))) (len_fill _ _)
    have he : fill x (tB W (m + 1)) = encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1)) :=
      (encB_fill x (m + 1) W).symm
    rw [he] at hy ⊢
    have hi := lang_iff W _ (wfB x (m + 1) W hW)
    have hs := LibAccB2Sig3.sig3_b2 x (m + 1)
    exact bool_of_iff _ _ (Iff.trans hy (Iff.trans hi hs))
  have w2 := wires2 (m + 1) r S' fm' (fun g _ => e6_lt _) hC
  refine Nat.le_trans w2 (Nat.add_le_add_left (Nat.mul_le_mul_left 22 (gsum_le _ _ r (fun i _ => ?_))) _)
  rw [← sz_gsum]
  refine Nat.le_trans (gsum_le _ (fun p => ind (Ns a i (findP p (tB W (m + 1))))) (m + 1) (fun p _ => ind_mono _ _ (fun e => ?_)))
    (cX_inj (fun p => findP p (tB W (m + 1))) _ (m + 1) (Ns a i) (fun p hp => (pos_tB W (m + 1) p hp).2)
      (fun p q hp hq e => by
        have h1 := (pos_tB W (m + 1) p hp).1
        have h2 := (pos_tB W (m + 1) q hq).1
        rw [e] at h1; rw [h1] at h2; exact Sum.inr.inj h2))
  have e1 : a i (findP p (tB W (m + 1))) = 1 := LibMod.beq_true e
  show (!(Nat.beq (md 6 (a i (findP p (tB W (m + 1))))) 0)) = true
  rw [e1]; rfl

end LibAccSig3Xor

#print axioms LibAccSig3Xor.e6
#print axioms LibAccSig3Xor.e6_lt
#print axioms LibAccSig3Xor.hb_e6
#print axioms LibAccSig3Xor.Fm_e6
#print axioms LibAccSig3Xor.sw01
#print axioms LibAccSig3Xor.cntB_cX
#print axioms LibAccSig3Xor.xsF_comp
#print axioms LibAccSig3Xor.bool_of_iff
#print axioms LibAccSig3Xor.sig3_xor
