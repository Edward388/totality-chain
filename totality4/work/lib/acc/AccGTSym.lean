/-
  lib/acc/AccGTSym.lean — T46 shared library, P vs NP cell 5' (round 1642, MixLB route (1), step 7): the exponential
  deterministic Grolmusz–Tardos bound for symmetric targets, in particular MOD_r. With L = p^j blocks (p = k + 1
  prime) of B = m + B' places, a mod-p sum of S terms, each a function of the residues modulo m of t linear forms,
  computing F(weight) on B L variables with m^t (m - 1) < B has (D - 1)^L S >= D^L (D = cB B m) whenever
  F(B' L) - F(B' L + m L) is not a multiple of p (sym_size_exp). The chosen classes read as L coordinates with all
  other variables 1 give weight B' L + m |y| (weight_eval, block by block: linF_add, blockW, weight_upto), the signed
  sum is F(B' L) - F(B' L + m L) modulo p (AccPSimSym.alt_sym, AccNotPSimple.delta_ppow), and each term ignores
  the coordinate of a block that killed it (AccGTExp.term_indep). For F = [weight = 0 mod r] with r | B' and
  r not dividing m L this gives modr_size_exp: exponential size for MOD_r against (Sigma_p, MOD_m) with t forms per
  term (Grolmusz–Tardos, SIAM J. Comput. 29 (2000), final remark p. 1221: 3.12–3.13 also for MOD_r).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTExp

namespace LibAccGTSym
open LibMod LibAccPSimple LibAccPSimSym LibAccNotPSimple LibAccGTClust LibAccGTForms LibAccGTAvg LibAccGTMask
open LibAccGTSigma LibAccGTGlue LibAccGTMix LibAccGTIter LibAccGTExp
open LibList (rangeL len_rangeL)

/-- **one killing mask per block, chosen greedily.** -/
theorem choose_masks (m t S B L e : Nat) (hm : 1 ≤ m) (hB : m ^ t * (m - 1) < B) (he : e + 1 = LibAccGTBlock.cB B m)
    (a : Nat → Nat → Nat) (hlt : e ^ L * S < (e + 1) ^ L) :
    ∃ ch : Nat → List Bool, (∀ r, r < L → cntPre (ch r) B = m) ∧
      ∀ i, i < S → ∃ r, r < L ∧ killB m t B a r (ch r) i = true := by
  have hm0 : 0 < m := hm
  have hkill : ∀ r i, ∃ c, c ∈ maskL B m ∧ killB m t B a r c i = true := fun r i => by
    obtain ⟨w, v, hw, hv⟩ := mono_mask (keyT m t B a r i) (m ^ t) m B (pow_pos' m hm0 t)
      (fun u _ => enc_lt m hm0 _ u t) hB hm
    exact ⟨w, hw, kill_of_mono m t B hm0 a r i w v (cnt_of_mem B m w hw) hv⟩
  obtain ⟨ch, hch, hall⟩ := all_killed (fun r c i => killB m t B a r c i) (fun _ => maskL B m) e []
    (fun _ => (len_maskL B m).trans he.symm) hkill (rangeL S) L (by rw [len_rangeL]; exact hlt)
  exact ⟨ch, fun r hr => cnt_of_mem B m (ch r) (hch r hr), fun i hi => hall i (LibList.mem_rangeL_of hi)⟩

theorem linF_add (a : Nat → Nat) (x : Nat → Bool) (n : Nat) : ∀ B,
    linF a x (n + B) = linF a x n + linF (fun u => a (n + u)) (fun u => x (n + u)) B
  | 0 => rfl
  | B + 1 => by
    show linF a x (n + B) + a (n + B) * bv (x (n + B)) =
      linF a x n + (linF (fun u => a (n + u)) (fun u => x (n + u)) B + a (n + B) * bv (x (n + B)))
    rw [linF_add a x n B, Nat.add_assoc]

/-- the weight of one block. -/
theorem blockW (w : List Bool) (b : Bool) : ∀ B,
    linF (fun _ => 1) (fun u => cond (maskAt w u) b true) B + cntPre w B = B + cntPre w B * bv b
  | 0 => by show 0 + 0 = 0 + 0 * bv b; rw [Nat.zero_mul]
  | B + 1 => by
    have ih := blockW w b B
    show linF (fun _ => 1) (fun u => cond (maskAt w u) b true) B + 1 * bv (cond (maskAt w B) b true) +
      (cntPre w B + ib (maskAt w B)) = B + 1 + (cntPre w B + ib (maskAt w B)) * bv b
    generalize linF (fun _ => 1) (fun u => cond (maskAt w u) b true) B = X at ih ⊢
    generalize cntPre w B = c at ih ⊢
    cases maskAt w B with
    | false =>
      calc X + 1 * bv (cond false b true) + (c + ib false) = (X + c) + 1 := by
            show X + 1 * 1 + (c + 0) = (X + c) + 1; lib_nat
        _ = (B + c * bv b) + 1 := by rw [ih]
        _ = B + 1 + (c + ib false) * bv b := by show (B + c * bv b) + 1 = B + 1 + (c + 0) * bv b; lib_nat
    | true =>
      calc X + 1 * bv (cond true b true) + (c + ib true) = (X + c) + (1 + bv b) := by
            show X + 1 * bv b + (c + 1) = (X + c) + (1 + bv b); lib_nat
        _ = (B + c * bv b) + (1 + bv b) := by rw [ih]
        _ = B + 1 + (c + ib true) * bv b := by show (B + c * bv b) + (1 + bv b) = B + 1 + (c + 1) * bv b; lib_nat

theorem xx_block (B L : Nat) (ch : Nat → List Bool) (y : List Bool) (r : Nat) (hr : r < L) (u : Nat) (hu : u < B) :
    xx B L ch y (B * r + u) = cond (maskAt (ch r) u) (getB y r) true := by
  show zL L y (sg B L ch (B * r + u)) = _
  rw [sg_blk B L ch r u hu]
  cases maskAt (ch r) u
  · show cond (ltB L L) (getB y L) true = true
    rw [ltB_false L L (Nat.le_refl L)]; rfl
  · show cond (ltB r L) (getB y r) true = getB y r
    rw [ltB_true r L hr]; rfl

theorem weight_upto (m B L : Nat) (ch : Nat → List Bool) (hcnt : ∀ r, r < L → cntPre (ch r) B = m)
    (y : List Bool) : ∀ L', L' ≤ L →
    linF (fun _ => 1) (xx B L ch y) (B * L') + m * L' = B * L' + m * sumT y L'
  | 0, _ => rfl
  | L' + 1, h => by
    have ih := weight_upto m B L ch hcnt y L' (Nat.le_of_succ_le h)
    have hr : L' < L := h
    have hb := blockW (ch L') (getB y L') B
    rw [hcnt L' hr] at hb
    have hblk : linF (fun u => (fun _ => 1) (B * L' + u)) (fun u => xx B L ch y (B * L' + u)) B =
        linF (fun _ => 1) (fun u => cond (maskAt (ch L') u) (getB y L') true) B :=
      linF_congr (fun _ => 1) _ _ B (fun u hu => xx_block B L ch y L' hr u hu)
    show linF (fun _ => 1) (xx B L ch y) (B * L' + B) + m * (L' + 1) = B * (L' + 1) + m * (sumT y L' + bv (getB y L'))
    rw [linF_add, hblk]
    generalize linF (fun _ => 1) (xx B L ch y) (B * L') = X at ih ⊢
    generalize linF (fun _ => 1) (fun u => cond (maskAt (ch L') u) (getB y L') true) B = Y at hb ⊢
    generalize sumT y L' = s at ih ⊢
    generalize bv (getB y L') = v at hb ⊢
    calc X + Y + m * (L' + 1) = (X + m * L') + (Y + m) := by lib_nat
      _ = (B * L' + m * s) + (B + m * v) := by rw [ih, hb]
      _ = B * (L' + 1) + m * (s + v) := by lib_nat

/-- **the restricted weight.** -/
theorem weight_eval (m B' L : Nat) (ch : Nat → List Bool) (hcnt : ∀ r, r < L → cntPre (ch r) (m + B') = m)
    (y : List Bool) (hy : len y = L) : linF (fun _ => 1) (xx (m + B') L ch y) ((m + B') * L) = B' * L + m * wt y := by
  have h := weight_upto m (m + B') L ch hcnt y L (Nat.le_refl L)
  have hs : sumT y L = wt y := by rw [← hy]; exact sumT_wt y
  rw [hs] at h
  generalize linF (fun _ => 1) (xx (m + B') L ch y) ((m + B') * L) = X at h ⊢
  have h2 : m * L + X = m * L + (B' * L + m * wt y) := by
    calc m * L + X = X + m * L := Nat.add_comm _ _
      _ = (m + B') * L + m * wt y := h
      _ = m * L + (B' * L + m * wt y) := by lib_nat
  exact cancel_l _ _ _ h2

/-- **deterministic exponential Grolmusz–Tardos for symmetric targets.** -/
theorem sym_size_exp (k : Nat) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (t S B' j L : Nat)
    (hL : (k + 1) ^ j = L) (hB : m ^ t * (m - 1) < m + B') (F : Nat → Int)
    (hF : ∀ A : Int, F (B' * L) - F (B' * L + m * L) ≠ ((k + 1 : Nat) : Int) * A)
    (a : Nat → Nat → Nat) (g : Nat → List Nat → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, F (linF (fun _ => 1) x ((m + B') * L)) =
      sumG g a m ((m + B') * L) t x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB (m + B') m - 1) ^ L * S < LibAccGTBlock.cB (m + B') m ^ L) := by
  intro hlt
  have hm0 : 0 < m := hm
  obtain ⟨e, he⟩ := ex_pred _ (LibAccGTBlock.cB_pos (m + B') m (Nat.le_add_right m B'))
  rw [← he] at hlt
  obtain ⟨ch, hcnt, hall⟩ := choose_masks m t S (m + B') L e hm hB he a hlt
  have hG : ∀ i, i < S → firstR (fun r => killB m t (m + B') a r (ch r) i) L < L ∧
      Indep (firstR (fun r => killB m t (m + B') a r (ch r) i) L) (GG g a m (m + B') L t ch i) := fun i hi => by
    obtain ⟨r, hr, hk'⟩ := hall i hi
    obtain ⟨h1, h2⟩ := firstR_spec _ L (anyR_of (fun r => killB m t (m + B') a r (ch r) i) L ⟨r, hr, hk'⟩)
    exact ⟨h1, term_indep g a m (m + B') L t hm0 ch _ _ h1 h2⟩
  have hsum : ∀ y, ∀ S', sumF (GG g a m (m + B') L t ch) S' y = sumG g a m ((m + B') * L) t (xx (m + B') L ch y) S' := by
    intro y S'
    induction S' with
    | zero => rfl
    | succ S' ih =>
      show sumF (GG g a m (m + B') L t ch) S' y + GG g a m (m + B') L t ch S' y =
        sumG g a m ((m + B') * L) t (xx (m + B') L ch y) S' + g S' (resL a m ((m + B') * L) t S' (xx (m + B') L ch y) t)
      rw [ih]; rfl
  have h1 := alt_psimple ((k + 1 : Nat) : Int) L S (GG g a m (m + B') L t ch)
    (fun i => firstR (fun r => killB m t (m + B') a r (ch r) i) L) hG
    (fun y => sumF (GG g a m (m + B') L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y))
    (fun y => kk (xx (m + B') L ch y)) (fun _ => rfl)
  have h2 : altS (fun y => sumF (GG g a m (m + B') L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y)) L =
      altS (fun y => (fun i => F (B' * L + m * i)) (0 + wt y)) L := alt_congr_len L _ _ (fun y hy => by
    show sumF (GG g a m (m + B') L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y) =
      F (B' * L + m * (0 + wt y))
    rw [hsum, ← hf, weight_eval m B' L ch hcnt y hy, Nat.zero_add])
  rw [h2] at h1
  have h3 := (alt_sym (fun i => F (B' * L + m * i)) L 0).symm.trans h1
  obtain ⟨K, hK⟩ := delta_ppow k hp j (fun i => F (B' * L + m * i)) 0
  rw [hL] at hK
  rw [hK] at h3
  apply hF (altS (fun y => kk (xx (m + B') L ch y)) L - K)
  have e0 : F (B' * L + m * 0) = F (B' * L) := rfl
  have e1 : F (B' * L + m * (0 + L)) = F (B' * L + m * L) := by rw [Nat.zero_add]
  have h1' : F (B' * L + m * 0) - F (B' * L + m * (0 + L)) + ((k + 1 : Nat) : Int) * K =
      ((k + 1 : Nat) : Int) * altS (fun y => kk (xx (m + B') L ch y)) L := h3
  rw [e0, e1] at h1'
  revert h1'
  generalize ((k + 1 : Nat) : Int) = P
  generalize altS (fun y => kk (xx (m + B') L ch y)) L = Q
  generalize F (B' * L) = f0
  generalize F (B' * L + m * L) = f1
  intro h1'
  calc f0 - f1 = (f0 - f1 + P * K) - P * K := by lib_int
    _ = P * Q - P * K := by rw [h1']
    _ = P * (Q - K) := by lib_int

/-- the MOD_r target [weight = 0 mod r]. -/
def modF (r w : Nat) : Int := cond (Nat.beq (md r w) 0) 1 0

/-- **exponential size for MOD_r against (Sigma_p, functions of t MOD_m forms).** -/
theorem modr_size_exp (k : Nat) (hp : LibZp.Prime1 k) (hk : 0 < k) (m : Nat) (hm : 1 ≤ m) (t S B'' j L r : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (hB : m ^ t * (m - 1) < m + r * B'')
    (a : Nat → Nat → Nat) (g : Nat → List Nat → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, modF r (linF (fun _ => 1) x ((m + r * B'') * L)) =
      sumG g a m ((m + r * B'') * L) t x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * S < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  refine sym_size_exp k hp m hm t S (r * B'') j L hL hB (modF r) (fun A => ?_) a g kk hf
  have h0 : modF r (r * B'' * L) = 1 := by
    show cond (Nat.beq (md r (r * B'' * L)) 0) 1 0 = 1
    rw [md_zero_of_dvd hr0 ⟨B'' * L, by lib_nat⟩]; rfl
  have h1 : modF r (r * B'' * L + m * L) = 0 := by
    show cond (Nat.beq (md r (r * B'' * L + m * L)) 0) 1 0 = 0
    have e : r * B'' * L + m * L = m * L + r * (B'' * L) := by lib_nat
    rw [e, md_add_mul hr0, LibAccGTBlock.beq_ne hr]; rfl
  rw [h0, h1]
  exact one_not_mul k hk A

end LibAccGTSym

#print axioms LibAccGTSym.choose_masks
#print axioms LibAccGTSym.linF_add
#print axioms LibAccGTSym.blockW
#print axioms LibAccGTSym.xx_block
#print axioms LibAccGTSym.weight_upto
#print axioms LibAccGTSym.weight_eval
#print axioms LibAccGTSym.sym_size_exp
#print axioms LibAccGTSym.modr_size_exp
