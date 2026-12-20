/-
  lib/acc/AccMajShort.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case with short seeds):
  the top majority over short circuit seeds, read from one polynomial under one modulus. For a layered circuit Gl in
  which every layer works modulo the same prime p = k + 1 (LayOK), a short circuit seed σs gives vector seeds
  toVec Gl σs, the folded polynomial P σs = (foldB2 (layT Gl (toVec Gl σs)) Bd 1 1 (varI w)).1, and at a good seed
  (badS = 0) the reading bmod p (P σs (emb x)) is the bit of gate w of the top layer (good_read: good_of_bad,
  foldB2_value, nest_modp). Counting good seeds against circ_maj gives the hypotheses of AccTopOne.top_one, so
      majZ #Seeds (bmod p^(2^j) (Σ_σs ampI j (P σs ^ k))(emb x)) = value of gate w   (maj_short)
  for every input x, when 2 G Gm Fw^t < Nn and 2 · #Seeds ≤ p^(2^j).
    AllK, allK_oneP             every layer uses the one prime k + 1
    good_read                   good short seed ⇒ bmod p (P σs (emb x)) = output bit
    lenS_sum, good_count        #Seeds as a sum;  #Seeds ≤ #good + Σ badS
    half_of                     #Seeds ≤ #good + S, 2 S < #Seeds  ⇒  #Seeds < 2 #good
    maj_short                   the top majority over all short circuit seeds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqCirc
import lib.acc.AccFold2

namespace LibAccMajShort
open DetChain LibRing LibPoly LibDist LibInt LibAccSmallBias LibAccFqRounds LibAccFqOr LibAccFqCirc LibAccUnionL
  LibAccGoodMajor LibAccTopMajC LibAccTopMaj LibAccMultilin LibAccEvalI LibAccGateI LibAccBMod LibAccDepthSeed
  LibAccDepthBd LibAccFold2 LibAccSeedModP LibAccTopOne LibAccWirePol LibAccLayerC LibAccSubstI LibAccMajSum
  LibAccTopSum LibAccGateDeg LibAccGatePolL LibAccTopMajS

variable {R : Type} [DecidableEq R] (K : CRing R) (k E : Nat)

/-- every layer is (gs, k, n, t) with the one k. -/
def AllK : GL → Prop
  | [] => True
  | (_, k', _, _) :: Gl => k' = k ∧ AllK Gl

theorem allK_oneP : ∀ (Gl : GL) (σ : List (List (List Nat))), AllK k Gl → OneP k (layT Gl σ)
  | [], _, _ => trivial
  | (_, _, _, _) :: Gl, σ, ⟨h1, h2⟩ => ⟨h1, allK_oneP Gl (tlS σ) h2⟩

/-- **A good short seed reads the output bit modulo p.** -/
theorem good_read (hk : 1 ≤ k) (n : Nat) (x : Nat → Bool) (Gl : GL) (hK : AllK k Gl) (hS : StatOK Gl)
    (Bd : List (Nat × Nat)) (w : Nat) (σs : List (List (R × R)))
    (hB : BdOK (layT Gl (toVec K k E Gl σs)) Bd) (hbad : badS (lbs (varL n x) Gl) (toVec K k E Gl σs) = 0) :
    bmod (k + 1) (evalI (foldB2 (layT Gl (toVec K k E Gl σs)) Bd 1 1 (varI w)).1 (emb n x)) =
      bInt (nthB (valsG (varL n x) Gl) w) := by
  have hG := good_of_bad (varL n x) Gl (toVec K k E Gl σs) hS hbad
  have hv := foldB2_value (varL n x) (layT Gl (toVec K k E Gl σs)) Bd 1 1 (varI w) hG hB (degLe_varI w) (norm_varI1 w)
  rw [evalI_varI, valsT_layT] at hv
  have hm : 0 < k + 1 := Nat.zero_lt_succ k
  have h1 := nest_modp hm _ (fold_allMul k (layT Gl (toVec K k E Gl σs)) Bd 1 1 (varI w)
    (allK_oneP k Gl (toVec K k E Gl σs) hK)) (evalI (foldB2 (layT Gl (toVec K k E Gl σs)) Bd 1 1 (varI w)).1 (ptL (varL n x)))
  rw [← hv] at h1
  have h2 : bmod (k + 1) (ptL (valsG (varL n x) Gl) w) = bInt (nthB (valsG (varL n x) Gl) w) := by
    show bmod (k + 1) (Int.ofNat (bv (nthB (valsG (varL n x) Gl) w))) = _
    cases nthB (valsG (varL n x) Gl) w with
    | false => exact bmod_ofNat hm (Nat.zero_le _)
    | true => exact bmod_ofNat hm (Nat.succ_le_succ hk)
  rw [h2] at h1
  exact h1.symm

theorem lenS_sum {A : Type} : ∀ l : List A, lenS l = sumS (fun _ => 1) l
  | [] => rfl
  | _ :: l => by show lenS l + 1 = 1 + sumS (fun _ => 1) l; rw [lenS_sum l, Nat.add_comm]

theorem good_count {A : Type} (bad : A → Nat) : ∀ l : List A,
    lenS l ≤ goodC (fun a => decide (bad a = 0)) l + sumS bad l
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := good_count bad l
    show lenS l + 1 ≤ bv (decide (bad a = 0)) + goodC (fun a => decide (bad a = 0)) l + (bad a + sumS bad l)
    cases hb : bad a with
    | zero =>
      have : decide (0 = 0) = true := rfl
      rw [this]
      show lenS l + 1 ≤ 1 + goodC (fun a => decide (bad a = 0)) l + (0 + sumS bad l)
      generalize goodC (fun a => decide (bad a = 0)) l = G at ih ⊢; generalize sumS bad l = S at ih ⊢
      generalize lenS l = L at ih ⊢
      refine Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_of_eq ?_); lib_nat
    | succ m =>
      have : decide (m + 1 = 0) = false := rfl
      rw [this]
      show lenS l + 1 ≤ 0 + goodC (fun a => decide (bad a = 0)) l + (m + 1 + sumS bad l)
      generalize goodC (fun a => decide (bad a = 0)) l = G at ih ⊢; generalize sumS bad l = S at ih ⊢
      generalize lenS l = L at ih ⊢
      have e : 0 + G + (m + 1 + S) = G + S + 1 + m := by lib_nat
      rw [e]
      exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_add_right _ _)

theorem half_of {L Gd S : Nat} (h1 : L ≤ Gd + S) (h2 : 2 * S < L) : L < 2 * Gd := by
  cases Nat.lt_or_ge L (2 * Gd) with
  | inl h => exact h
  | inr h =>
    exfalso
    have a : 2 * L ≤ 2 * Gd + 2 * S := by
      have := Nat.mul_le_mul_left 2 h1
      refine Nat.le_trans this (Nat.le_of_eq ?_); lib_nat
    have b : 2 * Gd + 2 * S < L + L := Nat.add_lt_add_of_le_of_lt h h2
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le b (Nat.le_of_eq (by lib_nat))))

/-- **The top majority over all short circuit seeds, one polynomial, one modulus.** -/
theorem maj_short (hk1 : 1 ≤ k) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (n : Nat) (x : Nat → Bool) (Gl : GL) (hAK : AllK k Gl) (hS : StatOK Gl) (W Gm Fw : Nat) (hL : LayOK k W Gm Gl)
    (els : List R) (hd : Dist els) (t : Nat) (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length)
    (hmaj : 2 * Gl.length * (Gm * Fw ^ t) < sumS (fun _ => 1) (tupL (prodL els els) t))
    (Bd : List (Nat × Nat)) (hB : ∀ σs, BdOK (layT Gl (toVec K k (e + 1) Gl σs)) Bd) (w j : Nat)
    (hQ : 2 * lenS (tupL (tupL (prodL els els) t) Gl.length) ≤ sqNat (k + 1) j) :
    majZ (lenS (tupL (tupL (prodL els els) t) Gl.length))
      (bmod (sqNat (k + 1) j) (evalI (sumP (ampL j (polsL k
        (fun σs => (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) Bd 1 1 (varI w)).1)
        (tupL (tupL (prodL els els) t) Gl.length)))) (emb n x))) =
      nthB (valsG (varL n x) Gl) w := by
  refine top_one hk1 hp j (emb n x) (fun σs => (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) Bd 1 1 (varI w)).1)
    (tupL (tupL (prodL els els) t) Gl.length) (fun σs => decide (badS (lbs (varL n x) Gl) (toVec K k (e + 1) Gl σs) = 0))
    (nthB (valsG (varL n x) Gl) w)
    (fun σs hg => good_read K k (e + 1) hk1 n x Gl hAK hS Bd w σs (hB σs) (of_decide_eq_true hg)) ?_ hQ
  have h1 := good_count (fun σs => badS (lbs (varL n x) Gl) (toVec K k (e + 1) Gl σs)) (tupL (tupL (prodL els els) t) Gl.length)
  have h2 := circ_maj K k hp hc hK h10 k' hk e hF (varL n x) W Gm Fw els hd t hFw Gl hL hmaj
  rw [← len_tup, ← lenS_sum] at h2
  exact half_of h1 h2

end LibAccMajShort

#print axioms LibAccMajShort.allK_oneP
#print axioms LibAccMajShort.good_read
#print axioms LibAccMajShort.lenS_sum
#print axioms LibAccMajShort.good_count
#print axioms LibAccMajShort.half_of
#print axioms LibAccMajShort.maj_short
