/-
  lib/acc/AccSig3XorQuad.lean — T46 shared library, P vs NP cell 5' (round 930). **XOR-of-MOD_6 circuits with any
  weights below 6 deciding Sigma_3-SAT need quadratically many wires.** As in AccSig3XorMix (projection to the b2
  template: sw_proj, frame bits absorbed into the gate functions, wires counted through the injective position map
  cX_inj), but with AccW65Proof.b2_main in place of the n log n bound: a depth-2 circuit with XOR top and bottom gates
  y -> h_i((sum_j a_ij y_j) mod 6), a_ij < 6, deciding Sig3Lang at the length N = |tB W (m+1)| has
  hh (m + 1 - hh) <= 48 W for every hh <= m + 1 (sig3_xor_quad), W the number of nonzero weights, so
  (m + 1)^2 <= 192 (m + 1 + W) (sig3_xor_sq). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3XorMix
import lib.acc.AccW65Proof
namespace LibAccSig3XorQuad
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le)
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
open LibAccSig3XorMix (wires_swap blt_false)
open LibAccW65Proof (b2_main halves)
open LibAccW65Sum (add_sub_l)

theorem md6_lt : ∀ v, v < 6 → md 6 v = v
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | k + 6, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 k))

/-- **XOR-of-MOD_6 circuits (weights below 6) deciding Sigma_3-SAT: hh (n - hh) <= 48 W.** -/
theorem sig3_xor_quad (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (hw : ∀ i j, a i j < 6)
    (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y))
    (hh : Nat) (hhn : hh ≤ m + 1) :
    hh * (m + 1 - hh) ≤ 48 * gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r := by
  let c : Nat → Nat := fun i => sw (a i) (fun j => cb (getT (tB W (m + 1)) j)) (tB W (m + 1)).length
  let a' : Nat → Nat → Nat := fun g p => cond (Nat.blt g r) (aP W (m + 1) (a g) p) 0
  let h' : Nat → Nat → Bool := fun g v => h g (md 6 (c g + v))
  have hw' : ∀ g e, a' g e < 6 := fun g e => by
    show cond (Nat.blt g r) (a g (findP e (tB W (m + 1)))) 0 < 6
    cases Nat.blt g r
    · exact Nat.zero_lt_succ 5
    · exact hw g _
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
  have wm := b2_main h' a' r (m + 1) hh hw' hhn hC
  have ws : LibAccW65Stmt.wiresM a' r (m + 1) = gsum (fun g => gsum (fun x => ind (!Nat.beq (a' g x) 0)) (m + 1)) r := rfl
  rw [ws] at wm
  refine Nat.le_trans wm (Nat.mul_le_mul_left 48 (gsum_le _ _ r (fun i hi => ?_)))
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
  rw [hb, md6_lt _ (hw i _)]
  exact id

/-- **Sigma_3-SAT by XOR-of-MOD_6 circuits: n^2 <= 192 (n + W), n = m + 1 the number of count bits.** -/
theorem sig3_xor_sq (m W : Nat) (hW : m + 1 + 4 ≤ 2 ^ W) (a : Nat → Nat → Nat) (hw : ∀ i j, a i j < 6)
    (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (tB W (m + 1)).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (tB W (m + 1)).length))) r (getB y) = true ↔ Sig3Lang y)) :
    (m + 1) * (m + 1) ≤ 192 * (m + 1 + gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r) := by
  generalize hX : gsum (fun i => cX (Ns a i) (tB W (m + 1)).length) r = X
  have q : ∀ hh, hh ≤ m + 1 → hh * (m + 1 - hh) ≤ 48 * X := fun hh hhn => by
    rw [← hX]; exact sig3_xor_quad m W hW a hw h r hD hh hhn
  generalize m + 1 = n at q ⊢
  obtain ⟨k, hk⟩ := halves n
  match hk with
  | .inl e =>
    have b := q k (by rw [e]; exact Nat.le_add_right k k)
    have s : n - k = k := by rw [e]; exact add_sub_l k k
    rw [s] at b
    have e2 : n * n = 4 * (k * k) := by rw [e]; lib_nat
    rw [e2]
    refine Nat.le_trans (Nat.mul_le_mul_left 4 b) ?_
    have e3 : 192 * (n + X) = 4 * (48 * X) + 192 * n := by generalize n = u; lib_nat
    rw [e3]; exact Nat.le_add_right _ _
  | .inr e =>
    have b := q k (by rw [e]; exact Nat.le_trans (Nat.le_add_right k k) (Nat.le_succ _))
    have s : n - k = k + 1 := by rw [e]; exact add_sub_l k (k + 1)
    rw [s] at b
    have e2 : n * n = 4 * (k * (k + 1)) + 1 := by rw [e]; lib_nat
    rw [e2]
    have q2 : 4 * (k * (k + 1)) + 1 ≤ 4 * (48 * X) + n :=
      Nat.add_le_add (Nat.mul_le_mul_left 4 b) (by rw [e]; exact Nat.le_add_left 1 _)
    refine Nat.le_trans q2 ?_
    have e3 : 192 * (n + X) = 4 * (48 * X) + n + 191 * n := by generalize n = u; lib_nat
    rw [e3]; exact Nat.le_add_right _ _

end LibAccSig3XorQuad

#print axioms LibAccSig3XorQuad.md6_lt
#print axioms LibAccSig3XorQuad.sig3_xor_quad
#print axioms LibAccSig3XorQuad.sig3_xor_sq
