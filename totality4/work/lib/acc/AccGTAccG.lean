/-
  lib/acc/AccGTAccG.lean — T46 shared library, P vs NP cell 5' (round 1674, route (n1) step 3): the exponential
  deterministic Grolmusz–Tardos bound with ACC gates at the bottom. Next to the S terms g_i (residues modulo m of t
  linear forms) the circuit may add S zero-test terms c_i [aN_i . x = 0] (the NOR part of a gate h s = g (s mod m, [s = 0]),
  which equals g (s mod m, false) + [s = 0] (g (0, true) - g (0, false))). The masks are chosen greedily against all
  2 S terms (choose_masks2: the zero tests are killed by AccGTNorKill.killN_exists, needs m < B), a killed zero test
  ignores its block (nor_indep), and the rest is the proof of AccGTSym.sym_size_exp: (D - 1)^L 2S >= D^L for
  symmetric targets (accg_sym_exp) and for MOD_r (accg_modr_exp).
    kill2, choose_masks2, sumZ, G2, sumF_congrS, sumF_G2, accg_sym_exp, accg_modr_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTNorKill
import lib.acc.AccGTSym

namespace LibAccGTAccG
open LibMod LibAccPSimple LibAccPSimSym LibAccNotPSimple LibAccGTClust LibAccGTForms LibAccGTAvg LibAccGTMask
open LibAccGTSigma LibAccGTGlue LibAccGTMix LibAccGTIter LibAccGTExp LibAccGTSym
open LibAccGTNorKill (killN killN_exists NT nor_indep)
open LibList (rangeL len_rangeL)

/-- the kill test for the 2 S terms: j < S a residue term, S + i the zero test of aN i. -/
def kill2 (m t B S : Nat) (a aN : Nat → Nat → Nat) (r : Nat) (w : List Bool) (j : Nat) : Bool :=
  cond (ltB j S) (killB m t B a r w j) (killN B (aN (j - S)) r w)

/-- **one killing mask per block, against residue terms and zero tests.** -/
theorem choose_masks2 (m t S B L e : Nat) (hm : 1 ≤ m) (hB : m ^ t * (m - 1) < B) (hmB : m < B)
    (he : e + 1 = LibAccGTBlock.cB B m) (a aN : Nat → Nat → Nat) (hlt : e ^ L * (S + S) < (e + 1) ^ L) :
    ∃ ch : Nat → List Bool, (∀ r, r < L → cntPre (ch r) B = m) ∧
      ∀ j, j < S + S → ∃ r, r < L ∧ kill2 m t B S a aN r (ch r) j = true := by
  have hm0 : 0 < m := hm
  have hkill : ∀ r j, ∃ c, c ∈ maskL B m ∧ kill2 m t B S a aN r c j = true := fun r j => by
    cases hj : ltB j S with
    | true =>
      obtain ⟨w, v, hw, hv⟩ := mono_mask (keyT m t B a r j) (m ^ t) m B (pow_pos' m hm0 t)
        (fun u _ => enc_lt m hm0 _ u t) hB hm
      refine ⟨w, hw, ?_⟩
      show cond (ltB j S) (killB m t B a r w j) (killN B (aN (j - S)) r w) = true
      rw [hj]
      exact kill_of_mono m t B hm0 a r j w v (cnt_of_mem B m w hw) hv
    | false =>
      obtain ⟨w, hw, hk⟩ := killN_exists m B hmB (aN (j - S)) r
      refine ⟨w, hw, ?_⟩
      show cond (ltB j S) (killB m t B a r w j) (killN B (aN (j - S)) r w) = true
      rw [hj]
      exact hk
  obtain ⟨ch, hch, hall⟩ := all_killed (fun r c j => kill2 m t B S a aN r c j) (fun _ => maskL B m) e []
    (fun _ => (len_maskL B m).trans he.symm) hkill (rangeL (S + S)) L (by rw [len_rangeL]; exact hlt)
  exact ⟨ch, fun r hr => cnt_of_mem B m (ch r) (hch r hr), fun j hj => hall j (LibList.mem_rangeL_of hj)⟩

/-- the zero-test part: Σ_{i<S} c_i [aN_i . x = 0]. -/
def sumZ (aN : Nat → Nat → Nat) (cN : Nat → Int) (N : Nat) (x : Nat → Bool) : Nat → Int
  | 0 => 0
  | S + 1 => sumZ aN cN N x S + cond (Nat.beq (linF (aN S) x N) 0) (cN S) 0

theorem add_sub_l : ∀ S k : Nat, S + k - S = k
  | 0, k => by rw [Nat.zero_add]; rfl
  | S + 1, k => by
    rw [show S + 1 + k = (S + k) + 1 by lib_nat]
    exact (Nat.succ_sub_succ (S + k) S).trans (add_sub_l S k)

/-- the 2 S terms on the cube. -/
def G2 (g : Nat → List Nat → Int) (a aN : Nat → Nat → Nat) (cN : Nat → Int) (m B L t S : Nat)
    (ch : Nat → List Bool) (j : Nat) (y : List Bool) : Int :=
  cond (ltB j S) (GG g a m B L t ch j y) (NT B L ch (aN (j - S)) (cN (j - S)) y)

theorem sumF_congrS (G H : Nat → List Bool → Int) (y : List Bool) : ∀ S, (∀ j, j < S → G j y = H j y) →
    sumF G S y = sumF H S y
  | 0, _ => rfl
  | S + 1, h => by
    show sumF G S y + G S y = sumF H S y + H S y
    rw [sumF_congrS G H y S (fun j hj => h j (Nat.lt_succ_of_lt hj)), h S (Nat.lt_succ_self S)]

theorem sumF_G2 (g : Nat → List Nat → Int) (a aN : Nat → Nat → Nat) (cN : Nat → Int) (m B L t S : Nat)
    (ch : Nat → List Bool) (y : List Bool) : ∀ k, sumF (G2 g a aN cN m B L t S ch) (S + k) y =
      sumF (GG g a m B L t ch) S y + sumZ aN cN (B * L) (xx B L ch y) k
  | 0 => by
    show sumF (G2 g a aN cN m B L t S ch) S y = sumF (GG g a m B L t ch) S y + 0
    rw [Int.add_zero]
    exact sumF_congrS _ _ y S (fun j hj => by
      show cond (ltB j S) _ _ = _
      rw [ltB_true j S hj]; rfl)
  | k + 1 => by
    show sumF (G2 g a aN cN m B L t S ch) (S + k) y + G2 g a aN cN m B L t S ch (S + k) y =
      sumF (GG g a m B L t ch) S y + (sumZ aN cN (B * L) (xx B L ch y) k +
        cond (Nat.beq (linF (aN k) (xx B L ch y) (B * L)) 0) (cN k) 0)
    rw [sumF_G2 g a aN cN m B L t S ch y k]
    have e1 : ltB (S + k) S = false := ltB_false (S + k) S (Nat.le_add_right S k)
    have e2 : S + k - S = k := add_sub_l S k
    show _ + cond (ltB (S + k) S) _ (NT B L ch (aN (S + k - S)) (cN (S + k - S)) y) = _
    rw [e1, e2]
    show _ + cond (Nat.beq (linF (aN k) (xx B L ch y) (B * L)) 0) (cN k) 0 = _
    generalize sumF (GG g a m B L t ch) S y = A
    generalize sumZ aN cN (B * L) (xx B L ch y) k = Z
    generalize cond (Nat.beq (linF (aN k) (xx B L ch y) (B * L)) 0) (cN k) 0 = c
    lib_int

/-- **deterministic exponential Grolmusz–Tardos with ACC gates at the bottom (symmetric targets).** -/
theorem accg_sym_exp (k : Nat) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (t S B' j L : Nat)
    (hL : (k + 1) ^ j = L) (hB : m ^ t * (m - 1) < m + B') (hB1 : 1 ≤ B') (F : Nat → Int)
    (hF : ∀ A : Int, F (B' * L) - F (B' * L + m * L) ≠ ((k + 1 : Nat) : Int) * A)
    (a aN : Nat → Nat → Nat) (g : Nat → List Nat → Int) (cN : Nat → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, F (linF (fun _ => 1) x ((m + B') * L)) =
      sumG g a m ((m + B') * L) t x S + sumZ aN cN ((m + B') * L) x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB (m + B') m - 1) ^ L * (S + S) < LibAccGTBlock.cB (m + B') m ^ L) := by
  intro hlt
  have hm0 : 0 < m := hm
  have hmB : m < m + B' := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.add_le_add_left hB1 m)
  have hB0 : 0 < m + B' := Nat.lt_of_le_of_lt (Nat.zero_le m) hmB
  obtain ⟨e, he⟩ := ex_pred _ (LibAccGTBlock.cB_pos (m + B') m (Nat.le_add_right m B'))
  rw [← he] at hlt
  obtain ⟨ch, hcnt, hall⟩ := choose_masks2 m t S (m + B') L e hm hB hmB he a aN hlt
  have hG : ∀ jj, jj < S + S → firstR (fun r => kill2 m t (m + B') S a aN r (ch r) jj) L < L ∧
      Indep (firstR (fun r => kill2 m t (m + B') S a aN r (ch r) jj) L) (G2 g a aN cN m (m + B') L t S ch jj) :=
    fun jj hj => by
    obtain ⟨r, hr, hk'⟩ := hall jj hj
    obtain ⟨h1, h2⟩ := firstR_spec _ L (anyR_of (fun r => kill2 m t (m + B') S a aN r (ch r) jj) L ⟨r, hr, hk'⟩)
    refine ⟨h1, ?_⟩
    revert h2
    generalize firstR (fun r => kill2 m t (m + B') S a aN r (ch r) jj) L = r0 at h1 ⊢
    intro h2
    cases hj2 : ltB jj S with
    | true =>
      have h3 : killB m t (m + B') a r0 (ch r0) jj = true := by
        have e : kill2 m t (m + B') S a aN r0 (ch r0) jj = cond (ltB jj S) (killB m t (m + B') a r0 (ch r0) jj)
          (killN (m + B') (aN (jj - S)) r0 (ch r0)) := rfl
        rw [e, hj2] at h2; exact h2
      intro y
      show cond (ltB jj S) _ _ = cond (ltB jj S) _ _
      rw [hj2]
      exact term_indep g a m (m + B') L t hm0 ch jj r0 h1 h3 y
    | false =>
      have h3 : killN (m + B') (aN (jj - S)) r0 (ch r0) = true := by
        have e : kill2 m t (m + B') S a aN r0 (ch r0) jj = cond (ltB jj S) (killB m t (m + B') a r0 (ch r0) jj)
          (killN (m + B') (aN (jj - S)) r0 (ch r0)) := rfl
        rw [e, hj2] at h2; exact h2
      intro y
      show cond (ltB jj S) _ _ = cond (ltB jj S) _ _
      rw [hj2]
      exact nor_indep (m + B') L hB0 ch (aN (jj - S)) (cN (jj - S)) r0 h1 h3 y
  have hsum : ∀ y, ∀ S', sumF (GG g a m (m + B') L t ch) S' y = sumG g a m ((m + B') * L) t (xx (m + B') L ch y) S' := by
    intro y S'
    induction S' with
    | zero => rfl
    | succ S' ih =>
      show sumF (GG g a m (m + B') L t ch) S' y + GG g a m (m + B') L t ch S' y =
        sumG g a m ((m + B') * L) t (xx (m + B') L ch y) S' + g S' (resL a m ((m + B') * L) t S' (xx (m + B') L ch y) t)
      rw [ih]; rfl
  have h1 := alt_psimple ((k + 1 : Nat) : Int) L (S + S) (G2 g a aN cN m (m + B') L t S ch)
    (fun jj => firstR (fun r => kill2 m t (m + B') S a aN r (ch r) jj) L) hG
    (fun y => sumF (G2 g a aN cN m (m + B') L t S ch) (S + S) y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y))
    (fun y => kk (xx (m + B') L ch y)) (fun _ => rfl)
  have h2 : altS (fun y => sumF (G2 g a aN cN m (m + B') L t S ch) (S + S) y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y)) L =
      altS (fun y => (fun i => F (B' * L + m * i)) (0 + wt y)) L := alt_congr_len L _ _ (fun y hy => by
    show sumF (G2 g a aN cN m (m + B') L t S ch) (S + S) y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y) =
      F (B' * L + m * (0 + wt y))
    rw [sumF_G2 g a aN cN m (m + B') L t S ch y S, hsum, ← hf, weight_eval m B' L ch hcnt y hy, Nat.zero_add])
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

/-- **exponential size for MOD_r against Sigma_p over ACC gates (residue terms and zero tests).** -/
theorem accg_modr_exp (k : Nat) (hp : LibZp.Prime1 k) (hk : 0 < k) (m : Nat) (hm : 1 ≤ m) (t S B'' j L r : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (hB : m ^ t * (m - 1) < m + r * B'') (hB1 : 1 ≤ B'')
    (a aN : Nat → Nat → Nat) (g : Nat → List Nat → Int) (cN : Nat → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, modF r (linF (fun _ => 1) x ((m + r * B'') * L)) =
      sumG g a m ((m + r * B'') * L) t x S + sumZ aN cN ((m + r * B'') * L) x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * (S + S) < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  have hB1' : 1 ≤ r * B'' := Nat.mul_le_mul hr0 hB1
  refine accg_sym_exp k hp m hm t S (r * B'') j L hL hB hB1' (modF r) (fun A => ?_) a aN g cN kk hf
  have h0 : modF r (r * B'' * L) = 1 := by
    show cond (Nat.beq (md r (r * B'' * L)) 0) 1 0 = 1
    rw [md_zero_of_dvd hr0 ⟨B'' * L, by lib_nat⟩]; rfl
  have h1 : modF r (r * B'' * L + m * L) = 0 := by
    show cond (Nat.beq (md r (r * B'' * L + m * L)) 0) 1 0 = 0
    have e : r * B'' * L + m * L = m * L + r * (B'' * L) := by lib_nat
    rw [e, md_add_mul hr0, LibAccGTBlock.beq_ne hr]; rfl
  rw [h0, h1]
  exact one_not_mul k hk A

end LibAccGTAccG

#print axioms LibAccGTAccG.choose_masks2
#print axioms LibAccGTAccG.add_sub_l
#print axioms LibAccGTAccG.sumF_congrS
#print axioms LibAccGTAccG.sumF_G2
#print axioms LibAccGTAccG.accg_sym_exp
#print axioms LibAccGTAccG.accg_modr_exp
