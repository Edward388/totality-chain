/-
  lib/acc/AccFqShape.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, ACC0[p^e] case with short seeds): the
  majority over short circuit seeds without a bound hypothesis. Every enumerated circuit seed has the right shape
  (Gl.length tuples of t pairs; allc, tup_allc), a shaped seed gives vector seeds in range (InP, inP_toVec, from
  coef < p), so the static bounds bdOf E Gl hold at it (AccMajFinal.bdOK_gl). Counting shaped good seeds against
  circ_maj gives maj_short_gl and the SYM form sym_short_gl, whose hypotheses are only the static data of the
  circuit (GLStat, one prime, one t, fan-ins) and the two size conditions.
    allc, tup_allc             shape test; every element of tupL M G passes it when every element of M does
    vecB_vecA, tupB_vecsT      the vectors of a pair have entries < p
    inP_toVec, bd_shape        shaped seed ⇒ InP ⇒ BdOK
    maj_short_gl, sym_short_gl the top majority / SYM gate over all short circuit seeds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqData

namespace LibAccFqShape
open DetChain LibRing LibPoly LibDist LibInt LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccGoodMajor LibAccTopMajC
  LibAccTopMaj LibAccMultilin LibAccEvalI LibAccGateI LibAccBMod LibAccDepthSeed LibAccDepthBd LibAccFold2
  LibAccTopOne LibAccLayerC LibAccMajSum LibAccTopSum LibAccTopSym LibAccPolAnd LibAccSymSeed LibAccFoldStep
  LibAccMajShort LibAccTopMajS LibAccUnionL LibAccFqGate LibAccFqOr LibAccFqVec LibAccGoodSeed LibAccMajFinal
  LibAccSymShort

/-- shape test: exactly G elements, each passing c. -/
def allc {A : Type} (c : A → Bool) : Nat → List A → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => false
  | G + 1, a :: l => c a && allc c G l

theorem bv_not_and (x y : Bool) : bv (!(x && y)) ≤ bv (!x) + bv (!y) := by
  cases x <;> cases y <;> decide

theorem sum_zero {A : Type} {S : A → Nat} : ∀ l : List A, sumS S l ≤ 0 → sumS S l = 0 := fun _ h => Nat.eq_zero_of_le_zero h

/-- **Every element of tupL M G has the shape.** -/
theorem tup_allc {A : Type} (c : A → Bool) (M : List A) (hM : sumS (fun a => bv (!c a)) M = 0) :
    ∀ G, sumS (fun l => bv (!allc c G l)) (tupL M G) = 0
  | 0 => rfl
  | G + 1 => by
    have ih := tup_allc c M hM G
    show sumS (fun l => bv (!allc c (G + 1) l)) (bindL (fun a => mapL (fun τ => a :: τ) (tupL M G)) M) = 0
    rw [sumS_bind]
    apply sum_zero
    have h1 : ∀ a, sumS (fun l => bv (!allc c (G + 1) l)) (mapL (fun τ => a :: τ) (tupL M G)) ≤
        bv (!c a) * sumS (fun _ => 1) (tupL M G) := fun a => by
      rw [sumS_map]
      show sumS (fun τ => bv (!(c a && allc c G τ))) (tupL M G) ≤ _
      refine Nat.le_trans (sumS_le_add _ (fun _ => bv (!c a)) _ (fun τ => bv_not_and _ _) _) ?_
      rw [ih, sumS_const, Nat.add_zero, Nat.mul_comm]; exact Nat.le_refl _
    refine Nat.le_trans (sumS_le h1 M) ?_
    rw [sumS_mul, hM, Nat.zero_mul]; exact Nat.le_refl 0

theorem allc_true {A : Type} (M : List A) : sumS (fun a => bv (!(fun _ : A => true) a)) M = 0 := by
  show sumS (fun _ => 0) M = 0; exact sumS_zero' M

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

section
variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)
  (E : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ E) = a)

include hp hc hK h10 hF in
theorem vecB_vecA (x y : R) : ∀ n i, VecB (k + 1) n (vecA K k E x y i n)
  | 0, _ => rfl
  | n + 1, i => ⟨(coef_spec K k hp hc hK h10 E hF x y i).2, vecB_vecA x y n (i + 1)⟩

include hp hc hK h10 hF in
theorem tupB_vecsT (n : Nat) : ∀ t (τ : List (R × R)), allc (fun _ => true) t τ = true → TupB (k + 1) n t (vecsT K k E n τ)
  | 0, [], _ => rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | t + 1, pr :: τ, h => ⟨vecB_vecA K k hp hc hK h10 E hF pr.1 pr.2 n 0, tupB_vecsT n t τ h⟩

/-- every layer uses seed tuples of length t. -/
def AllT (t : Nat) : GL → Prop
  | [] => True
  | (_, _, _, t') :: Gl => t' = t ∧ AllT t Gl

theorem and_true_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact h
theorem and_true_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact h

include hp hc hK h10 hF in
theorem inP_toVec (v : List Bool) (t : Nat) : ∀ (Gl : GL) (σs : List (List (R × R))), AllK k Gl → AllT t Gl →
    allc (allc (fun _ => true) t) Gl.length σs = true → InP (lbs v Gl) (toVec K k E Gl σs)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | (gs, k1, n, t1) :: Gl, τ :: σs, ⟨hk1, hK'⟩, ⟨ht1, hT⟩, h => by
    show TupB (k1 + 1) n t1 (vecsT K k E n τ) ∧ InP (lbs v Gl) (toVec K k E Gl σs)
    rw [hk1, ht1]
    exact ⟨tupB_vecsT K k hp hc hK h10 E hF n t τ (and_true_l h),
      inP_toVec v t Gl σs hK' hT (and_true_r h)⟩

include hp hc hK h10 hF in
theorem bd_shape (v : List Bool) (t Eg : Nat) (Gl : GL) (σs : List (List (R × R))) (hS : GLStat Eg Gl) (hAK : AllK k Gl)
    (hT : AllT t Gl) (h : allc (allc (fun _ => true) t) Gl.length σs = true) :
    BdOK (layT Gl (toVec K k E Gl σs)) (bdOf Eg Gl) :=
  bdOK_gl v Eg Gl (toVec K k E Gl σs) hS (inP_toVec K k hp hc hK h10 E hF v t Gl σs hAK hT h)

end

theorem bv_eq_zero {b : Bool} (h : bv (!b) = 0) : b = true := by cases b; exact nomatch h; rfl

/-- **The top majority over all short circuit seeds, static hypotheses only.** -/
theorem maj_short_gl (hk1 : 1 ≤ k) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (n : Nat) (x : Nat → Bool) (Gl : GL) (Eg : Nat) (hG : GLStat Eg Gl) (hAK : AllK k Gl) (hS : StatOK Gl)
    (W Gm Fw : Nat) (hL : LayOK k W Gm Gl) (els : List R) (hd : Dist els) (t : Nat) (hT : AllT t Gl)
    (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length)
    (hmaj : 2 * Gl.length * (Gm * Fw ^ t) < sumS (fun _ => 1) (tupL (prodL els els) t)) (w j : Nat)
    (hQ : 2 * lenS (tupL (tupL (prodL els els) t) Gl.length) ≤ sqNat (k + 1) j) :
    majZ (lenS (tupL (tupL (prodL els els) t) Gl.length))
      (bmod (sqNat (k + 1) j) (evalI (sumP (ampL j (polsL k
        (fun σs => (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) (bdOf Eg Gl) 1 1 (varI w)).1)
        (tupL (tupL (prodL els els) t) Gl.length)))) (emb n x))) =
      nthB (valsG (varL n x) Gl) w := by
  let sh := fun σs : List (List (R × R)) => allc (allc (fun _ => true) t) Gl.length σs
  let bad' := fun σs => badS (lbs (varL n x) Gl) (toVec K k (e + 1) Gl σs) + bv (!sh σs)
  refine top_one hk1 hp j (emb n x) (fun σs => (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) (bdOf Eg Gl) 1 1 (varI w)).1)
    (tupL (tupL (prodL els els) t) Gl.length) (fun σs => decide (bad' σs = 0))
    (nthB (valsG (varL n x) Gl) w) ?_ ?_ hQ
  · intro σs hg
    have h0 : bad' σs = 0 := of_decide_eq_true hg
    have hb : badS (lbs (varL n x) Gl) (toVec K k (e + 1) Gl σs) = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h0))
    have hs : bv (!sh σs) = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h0))
    exact good_read K k (e + 1) hk1 n x Gl hAK hS (bdOf Eg Gl) w σs
      (bd_shape K k hp hc hK h10 (e + 1) hF (varL n x) t Eg Gl σs hG hAK hT (bv_eq_zero hs)) hb
  · have h1 := good_count bad' (tupL (tupL (prodL els els) t) Gl.length)
    have h2 := circ_maj K k hp hc hK h10 k' hk e hF (varL n x) W Gm Fw els hd t hFw Gl hL hmaj
    rw [← len_tup, ← lenS_sum] at h2
    have h3 : sumS bad' (tupL (tupL (prodL els els) t) Gl.length) ≤
        sumS (fun σs => badS (lbs (varL n x) Gl) (toVec K k (e + 1) Gl σs)) (tupL (tupL (prodL els els) t) Gl.length) := by
      have := sumS_le_add bad' (fun σs => badS (lbs (varL n x) Gl) (toVec K k (e + 1) Gl σs)) (fun σs => bv (!sh σs))
        (fun _ => Nat.le_refl _) (tupL (tupL (prodL els els) t) Gl.length)
      rw [tup_allc (allc (fun _ => true) t) (tupL (prodL els els) t)
        (tup_allc (fun _ => true) (prodL els els) (allc_true _) t) Gl.length, Nat.add_zero] at this
      exact this
    exact half_of (Nat.le_trans h1 (Nat.add_le_add_left h3 _)) h2

/-- **The circuit as one SYM gate over AND gates, short seeds, static hypotheses only.** -/
theorem sym_short_gl (hk1 : 1 ≤ k) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (n : Nat) (x : Nat → Bool) (Gl : GL) (Eg : Nat) (hG : GLStat Eg Gl) (hAK : AllK k Gl) (hS : StatOK Gl)
    (W Gm Fw : Nat) (hL : LayOK k W Gm Gl) (els : List R) (hd : Dist els) (t : Nat) (hT : AllT t Gl)
    (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length)
    (hmaj : 2 * Gl.length * (Gm * Fw ^ t) < sumS (fun _ => 1) (tupL (prodL els els) t)) (w j : Nat)
    (hQ : 2 * lenS (tupL (tupL (prodL els els) t) Gl.length) ≤ sqNat (k + 1) j) :
    majZ (lenS (tupL (tupL (prodL els els) t) Gl.length))
      (bmod (sqNat (k + 1) j) (Int.ofNat (cntA (nthB (varL n x)) (topS K k (e + 1) Gl (bdOf Eg Gl) w j els t)))) =
      nthB (valsG (varL n x) Gl) w := by
  have hm := maj_short_gl K k hk1 hp hc hK h10 k' hk e hF n x Gl Eg hG hAK hS W Gm Fw hL els hd t hT hFw hmaj w j hQ
  have hs := bmod_sym (sqNat (k + 1) j) (sqNat_pos (Nat.zero_lt_succ k) j) (nthB (varL n x))
    (sumP (ampL j (polsL k (fun σs => (foldB2 (layT Gl (toVec K k (e + 1) Gl σs)) (bdOf Eg Gl) 1 1 (varI w)).1)
      (tupL (tupL (prodL els els) t) Gl.length))))
  rw [← evalI_congr (emb_bI n x)] at hs
  unfold topS
  rw [← hs]
  exact hm

end LibAccFqShape

#print axioms LibAccFqShape.bv_not_and
#print axioms LibAccFqShape.sum_zero
#print axioms LibAccFqShape.tup_allc
#print axioms LibAccFqShape.allc_true
#print axioms LibAccFqShape.vecB_vecA
#print axioms LibAccFqShape.tupB_vecsT
#print axioms LibAccFqShape.and_true_l
#print axioms LibAccFqShape.and_true_r
#print axioms LibAccFqShape.inP_toVec
#print axioms LibAccFqShape.bd_shape
#print axioms LibAccFqShape.bv_eq_zero
#print axioms LibAccFqShape.maj_short_gl
#print axioms LibAccFqShape.sym_short_gl
