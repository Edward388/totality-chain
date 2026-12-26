/-
  lib/acc/AccSig3XorMix.lean — T46 shared library, P vs NP cell 5' (round 838). **XOR-of-MOD_6 circuits with mixed
  weights deciding Sigma_3-SAT need n log n wires.** A depth-2 circuit whose top gate is a XOR and whose bottom gates
  are y -> h_i((sum_j a_ij y_j) mod 6) with weights a_ij in {0, 1, 2, 4, 5}, deciding Sig3Lang at the length
  N = |tB W n| of the b2 template, has (M + 1) * n <= W (the number of nonzero weights) whenever
  (4 + 2 * 6^M) * 2^M + 1 < n (sig3_xor_mix): project to the template (sw_proj; frame bits add a constant per gate,
  absorbed into the gate function), apply AccWiresMixed.wires_mixed, and count wires gate by gate (wires_swap,
  len_upto_gsum) through the injective position map (cX_inj). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWiresMixed
import lib.acc.AccSig3Xor
namespace LibAccSig3XorMix
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le)
open LibAccHashSum (gsum_swap)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccGateMerge (xsF_congr)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccTop6G (getB)
open LibAccProjG3 (getT getB_fill)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccSig3Mod3 (tB len_fill)
open LibAccBinCnf (fill fillB)
open LibAccCntInj (cX_inj)
open LibAccSig3NLogN (findP pos_tB cb aP sw_proj sw_gsum)
open LibAccGateWin (ind_mono)
open LibAccSig3Xor (xsF_comp bool_of_iff cntB_cX)
open LibAccZsList (len app len_app)
open LibAccB2PairCapM (sumC)
open LibAccGateList (upto)
open LibAccSigFiber (sig)
open LibAccWiresMixed (wires_mixed)

theorem sumC_gsum (f : Nat → Nat) : ∀ C, sumC C f = gsum f C
  | 0 => rfl
  | C + 1 => by
    show sumC C f + f C = gsum f C + f C
    rw [sumC_gsum f C]

theorem len_upto_gsum (P : Nat → Bool) : ∀ r, len (upto P r) = gsum (fun g => ind (P g)) r
  | 0 => rfl
  | r + 1 => by
    show len (app (upto P r) (cond (P r) [r] [])) = gsum (fun g => ind (P g)) r + cond (P r) 1 0
    rw [len_app, len_upto_gsum P r]
    cases P r <;> rfl

/-- Wires counted by inputs = wires counted by gates. -/
theorem wires_swap (a : Nat → Nat → Nat) (r n : Nat) :
    sumC n (fun x => len (sig a r x)) = gsum (fun g => gsum (fun x => ind (!Nat.beq (a g x) 0)) n) r := by
  rw [sumC_gsum]
  have hc := gsum_congr (fun x => len (sig a r x)) (fun x => gsum (fun g => ind (!Nat.beq (a g x) 0)) r) n
    (fun x _ => len_upto_gsum (fun g => !Nat.beq (a g x) 0) r)
  rw [hc]
  exact gsum_swap (fun x g => ind (!Nat.beq (a g x) 0)) r n

theorem blt_false (g r : Nat) (h : r ≤ g) : Nat.blt g r = false := by
  cases hb : Nat.blt g r
  · rfl
  · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hb) h) (Nat.lt_irrefl g)

theorem md6_w (v : Nat) (hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5) : md 6 v = v := by
  rcases hv with q | q | q | q | q <;> rw [q] <;> rfl

/-- **Mixed-weight XOR-of-MOD_6 circuits deciding Sigma_3-SAT: (M + 1) n <= W.** -/
theorem sig3_xor_mix (m W M : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat)
    (hw : ∀ i j, a i j = 0 ∨ a i j = 1 ∨ a i j = 2 ∨ a i j = 4 ∨ a i j = 5)
    (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y))
    (hM : (4 + 2 * 6 ^ M) * 2 ^ M + 1 < m + 1) :
    (M + 1) * (m + 1) ≤ gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tB W (m + 1)) j)) (tB W (m + 1)).length
  let a' : Nat → Nat → Nat := fun g p => cond (Nat.blt g r) (aP W (m + 1) (a g) p) 0
  let h' : Nat → Nat → Bool := fun g v => h g (md 6 (c g + v))
  have hw' : ∀ g e, a' g e = 0 ∨ a' g e = 1 ∨ a' g e = 2 ∨ a' g e = 4 ∨ a' g e = 5 := fun g e => by
    show cond (Nat.blt g r) (a g (findP e (tB W (m + 1)))) 0 = 0 ∨ cond (Nat.blt g r) (a g (findP e (tB W (m + 1)))) 0 = 1 ∨
      cond (Nat.blt g r) (a g (findP e (tB W (m + 1)))) 0 = 2 ∨ cond (Nat.blt g r) (a g (findP e (tB W (m + 1)))) 0 = 4 ∨
      cond (Nat.blt g r) (a g (findP e (tB W (m + 1)))) 0 = 5
    cases Nat.blt g r
    · exact Or.inl rfl
    · exact hw g _
  have ha0 : ∀ g e, r ≤ g → a' g e = 0 := fun g e hg => by
    show cond (Nat.blt g r) _ 0 = 0
    rw [blt_false g r hg]; rfl
  have gate : ∀ x : Nat → Bool, ∀ g, g < r → h' g (md 6 (sw (a' g) x (m + 1)))
      = h g (md 6 (sw (a g) (getB (fill x (tB W (m + 1)))) (tB W (m + 1)).length)) := by
    intro x g hg
    have hb : Nat.blt g r = true := Nat.ble_eq_true_of_le hg
    have e1 : sw (a' g) x (m + 1) = sw (aP W (m + 1) (a g)) x (m + 1) := by
      rw [sw_gsum, sw_gsum]
      exact gsum_congr _ _ _ (fun j _ => by
        show cond (x j) (cond (Nat.blt g r) (aP W (m + 1) (a g) j) 0) 0 = cond (x j) (aP W (m + 1) (a g) j) 0
        rw [hb]; rfl)
    show h g (md 6 (c g + md 6 (sw (a' g) x (m + 1)))) = _
    rw [e1, LibMod.md_add_r (by decide), ← sw_proj,
      sw_congr (a g) _ (fun j => fillB x (getT (tB W (m + 1)) j)) _ (fun j _ => getB_fill x (tB W (m + 1)) j)]
  have hC : ∀ x : Nat → Bool, xsF (fun g y => h' g (md 6 (sw (a' g) y (m + 1)))) r x = b2f (cntB x (m + 1)) := by
    intro x
    rw [xsF_congr _ (fun i y => (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) i
        (getB (fill y (tB W (m + 1))))) x r (fun i hi => gate x i hi),
      xsF_comp (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) (fun y => getB (fill y (tB W (m + 1)))) x r,
      LibAccB2Circ.b2f_bit, cntB_cX]
    have hy := hD (fill x (tB W (m + 1))) (len_fill _ _)
    have he : fill x (tB W (m + 1)) = encSig3 W (LibAccCoEdCnf.unitX x (m + 1) ++ LibAccB2Cnf.ctr (m + 1)) :=
      (encB_fill x (m + 1) W).symm
    rw [he] at hy ⊢
    have hi := lang_iff W _ (wfB x (m + 1) W hW)
    have hs := LibAccB2Sig3.sig3_b2 x (m + 1)
    exact bool_of_iff _ _ (Iff.trans hy (Iff.trans hi hs))
  have wm := wires_mixed (m + 1) r h' a' hw' ha0 hC M hM
  rw [wires_swap] at wm
  refine Nat.le_trans wm (gsum_le _ _ r (fun i hi => ?_))
  have hb : Nat.blt i r = true := Nat.ble_eq_true_of_le hi
  refine Nat.le_trans (gsum_le _ (fun p => ind (Ns a i (findP p (tB W (m + 1))))) (m + 1) (fun p _ => ind_mono _ _ (fun e => ?_)))
    (cX_inj (fun p => findP p (tB W (m + 1))) _ (m + 1) (Ns a i) (fun p hp => (pos_tB W (m + 1) p hp).2)
      (fun p q hp hq e => by
        have h1 := (pos_tB W (m + 1) p hp).1
        have h2 := (pos_tB W (m + 1) q hq).1
        rw [e] at h1; rw [h1] at h2; exact Sum.inr.inj h2))
  revert e
  show (!Nat.beq (cond (Nat.blt i r) (a i (findP p (tB W (m + 1)))) 0) 0) = true →
    (!(Nat.beq (md 6 (a i (findP p (tB W (m + 1))))) 0)) = true
  rw [hb, md6_w _ (hw i _)]
  exact id

end LibAccSig3XorMix

#print axioms LibAccSig3XorMix.sumC_gsum
#print axioms LibAccSig3XorMix.len_upto_gsum
#print axioms LibAccSig3XorMix.wires_swap
#print axioms LibAccSig3XorMix.blt_false
#print axioms LibAccSig3XorMix.md6_w
#print axioms LibAccSig3XorMix.sig3_xor_mix
