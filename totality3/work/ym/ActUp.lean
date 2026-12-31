/-
  ym/ActUp — T45, CL1-b3 (Band0, region of BandP, step 47m-15cf): **the grid sum of the exponential of an action near one of several forms, from above**.
    al_h f2_h   if i Σ p y² ≤ H then each i p y² ≤ H, and Σ (i p y²)² ≤ (i Σ p y²)²
    pt          at a point with λ A ≤ S₀ and |x + σ|² ≤ r₂, near the form F₀: **E(K' − λ A) ≤ c^(n(M+1)+1) E(K) E(2 g) Wi**, K = K' + λ Er + λ μ r₂
    cells       **if at each point F ≤ r or F ≤ Q_a W_a for a cell a of the list C, then Σ F ≤ Σ_a Q_a Σ W_a + r Σ 1**
  In cells the bases of the cells may be translates of each other, so the directions of mass 0 are covered by several cells; the mass μ costs only λ μ r₂.
  That every configuration of small action is near one of finitely many bases is not shown here.  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ActLow
import ym.PathSize

namespace ActUp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open PivAdd (Vc PD S ok)
open PivFun (Is su fe)
open CellDbl (pvs pvs_pos)
open PivGau (Vn JJ jj_mo jj_sc)
open PivGrid (J1 Wi mo sc wi_nn)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp cp_nn)
open ExpWei (yk uk fo f2 al xv uk_nn)
open ActLow (as lam Fa)
open GaussSum (sm)
open SumWei (jj_ad)

section
variable (i : Q) (i0 : ratO.le ratR.zero i) (h c : Q) (p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (a : (n : Nat) → Vn Nat n → Q)

theorem fo_1 (n : Nat) (z : Vn Nat (n + 1)) : ratR.mul i (fo h c p a (n + 1) z) = ratR.add (uk i h c p a n z) (ratR.mul i (fo h c p a n z.2)) := by
  show ratR.mul i (ratR.add (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z))) (fo h c p a n z.2)) = ratR.add (ratR.mul i (ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z)))) (ratR.mul i (fo h c p a n z.2))
  generalize ratR.mul (p n) (ratR.mul (yk h c a n z) (yk h c a n z)) = x1
  generalize fo h c p a n z.2 = x2
  lib_ring

include i0 p0 in
theorem fo_0 : ∀ n z, ratO.le ratR.zero (ratR.mul i (fo h c p a n z))
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul i ratR.zero
    lib_ring)
  | n + 1, z => by
    rw [fo_1]
    exact nn_add ratR ratO _ _ (uk_nn i i0 h c p p0 a n z) (fo_0 n z.2)

include i0 p0 in
/-- each term is at most the sum -/
theorem al_h (H : Q) : ∀ n z, ratO.le (ratR.mul i (fo h c p a n z)) H → al i h c (fun t => ratO.le t H) p a n z
  | 0, _, _ => True.intro
  | n + 1, z, q => by
    rw [fo_1] at q
    have u0 := uk_nn i i0 h c p p0 a n z
    have f0 := fo_0 i i0 h c p p0 a n z.2
    refine ⟨ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ f0 ?_) q, al_h H n z.2 (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ u0 ?_) q)⟩
    · generalize uk i h c p a n z = x1
      generalize ratR.mul i (fo h c p a n z.2) = x2
      lib_ring
    · generalize uk i h c p a n z = x1
      generalize ratR.mul i (fo h c p a n z.2) = x2
      lib_ring

include i0 p0 in
/-- the sum of the squares -/
theorem f2_h : ∀ n z, ratO.le (f2 i h c p a n z) (ratR.mul (ratR.mul i (fo h c p a n z)) (ratR.mul i (fo h c p a n z)))
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul (ratR.mul i ratR.zero) (ratR.mul i ratR.zero)
    lib_ring)
  | n + 1, z => by
    have q := f2_h n z.2
    have k := ratO.mul_nonneg _ _ (uk_nn i i0 h c p p0 a n z) (fo_0 i i0 h c p p0 a n z.2)
    rw [fo_1]
    show ratO.le (ratR.add (ratR.mul (uk i h c p a n z) (uk i h c p a n z)) (f2 i h c p a n z.2)) _
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k k) (to_sub ratR ratO _ _ q)) ?_
    generalize uk i h c p a n z = x1
    generalize ratR.mul i (fo h c p a n z.2) = x2
    generalize f2 i h c p a n z.2 = x3
    lib_ring
end

section
variable (i : Q) (i0 : ratO.le ratR.zero i) (M : Nat) (h c : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat)

/-- the factor of a cell -/
def Qa (ε : Q) (n M N : Nat) (K g : Q) : Q := ratR.mul (cp ε (n * (M + 1) + 1)) (ratR.mul (ex (N + 1) K) (ex (N + 1) (ratR.add g g)))

theorem qa_nn (hε : ratO.le ratR.zero ε) (n : Nat) (K g : Q) (K0 : ratO.le ratR.zero K) (g0 : ratO.le ratR.zero g) : ratO.le ratR.zero (Qa ε n M N K g) :=
  ratO.mul_nonneg _ _ (cp_nn ε hε _) (ratO.mul_nonneg _ _ (ex_nn (N + 1) K K0) (ex_nn (N + 1) _ (nn_add ratR ratO _ _ g0 g0)))

include i0 hB hε in
/-- **one point near one base** -/
theorem pt (R : T4 B ε (N + 1)) (n : Nat) (D : PD n) (F F0 : (Nat → Q) → Q) (hD : Is n D F) (μ : Q) (μ0 : ratO.le ratR.zero μ)
    (hF : ∀ f, F f = ratR.add (F0 f) (ratR.mul μ (su n (fun l => ratR.mul (f l) (f l))))) (σ : Nat → Q) (A : (Nat → Q) → Q) (Er K' S0 r2 g v : Q)
    (v0 : ratO.le ratR.zero v) (hv : ratR.mul (cN ratR (M + 1)) v = ratR.one) (Er0 : ratO.le ratR.zero Er) (S00 : ratO.le ratR.zero S0) (r20 : ratO.le ratR.zero r2)
    (h2 : ratO.le (ratR.add (ratR.mul v (ratR.add S0 (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2))))) (ratR.mul v (ratR.add S0 (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2)))))) ratR.one)
    (hg : ratO.le (ratR.mul v (ratR.mul (ratR.add S0 (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2)))) (ratR.add S0 (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2)))))) g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2)))) (ratR.add g g)) B)
    (z : Vn Nat n) (a0 : ratO.le (F0 (fun l => ratR.add (fe n (xv h c n z) l) (σ l))) (ratR.add (A (fe n (xv h c n z))) Er))
    (a1 : ratO.le (ratR.mul (lam i M) (A (fe n (xv h c n z)))) S0) (a2 : ratO.le (su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l)))) r2) :
    ratO.le (Fa i M h c (N + 1) A K' n z) (ratR.mul (Qa ε n M N (ratR.add K' (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2)))) g) (Wi i M h c (pvs n D) (as h c σ n D) n z)) := by
  have p0 : ∀ k, ratO.le ratR.zero (pvs n D k) := fun k => (pvs_pos n D hD.1 k).1
  have cM := SU2CharExp.cN_nn ratR ratO RootLow.o1 (M + 1)
  have l0 : ratO.le ratR.zero (lam i M) := ratO.mul_nonneg _ _ cM i0
  have ef : fo h c (pvs n D) (as h c σ n D) n z = ratR.add (F0 (fun l => ratR.add (fe n (xv h c n z) l) (σ l))) (ratR.mul μ (su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l))))) := by
    rw [ActLow.fo_s, ActLow.xs_tv, hD.2, hF]
  have E0 := ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ Er0 (ratO.mul_nonneg _ _ μ0 r20))
  -- s ≤ λ A + λ (Er + μ r₂)
  have s1 : ratO.le (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c (pvs n D) (as h c σ n D) n z))) (ratR.add (ratR.mul (lam i M) (A (fe n (xv h c n z)))) (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2)))) := by
    rw [ef]
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a0) (ratO.mul_nonneg _ _ μ0 (to_sub ratR ratO _ _ a2)))) ?_
    generalize su n (fun l => ratR.mul (ratR.add (fe n (xv h c n z) l) (σ l)) (ratR.add (fe n (xv h c n z) l) (σ l))) = x1
    generalize F0 (fun l => ratR.add (fe n (xv h c n z) l) (σ l)) = x2
    generalize A (fe n (xv h c n z)) = x3
    unfold lam
    generalize cN ratR (M + 1) = x4
    lib_ring
  have f0 := fo_0 i i0 h c (pvs n D) p0 (as h c σ n D) n z
  have f2' := f2_h i i0 h c (pvs n D) p0 (as h c σ n D) n z
  have alh := al_h i i0 h c (pvs n D) p0 (as h c σ n D) (ratR.mul v (ratR.add S0 (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2))))) n z
  have lw := ExpWei.low i i0 M h c B ε hB hε N R (pvs n D) p0 (as h c σ n D) n z (ratR.add K' (ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2))))
  have w0 := wi_nn i M h c (pvs n D) (as h c σ n D) n z
  have s0 : ratO.le ratR.zero (ratR.mul (cN ratR (M + 1)) (f2 i h c (pvs n D) (as h c σ n D) n z)) := by
    rw [← ExpWei.ls_2]
    exact TreeExp.s22_nn _
  unfold Fa
  generalize Wi i M h c (pvs n D) (as h c σ n D) n z = W at lw w0 ⊢
  generalize f2 i h c (pvs n D) (as h c σ n D) n z = f at f2' lw s0
  generalize ratR.mul i (fo h c (pvs n D) (as h c σ n D) n z) = q at s1 f0 f2' alh lw
  generalize ratR.mul (lam i M) (A (fe n (xv h c n z))) = A1 at a1 s1 ⊢
  generalize ratR.mul (lam i M) (ratR.add Er (ratR.mul μ r2)) = e1 at s1 alh lw h2 hg hb E0 ⊢
  have s2 : ratO.le (ratR.mul (cN ratR (M + 1)) q) (ratR.add S0 e1) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ s1) (to_sub ratR ratO _ _ a1)) (by
    generalize ratR.mul (cN ratR (M + 1)) q = x1
    lib_ring)
  have cq0 := ratO.mul_nonneg _ _ cM f0
  have q1 : ratO.le q (ratR.mul v (ratR.add S0 e1)) := by
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ExpProdTail.mul_le_l ratR ratO _ v0 s2)
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (M + 1)) v) q) ?_ ?_
    · rw [hv, ratR.one_mul]
    · generalize cN ratR (M + 1) = x1
      lib_ring
  have g1 : ratO.le (ratR.mul (cN ratR (M + 1)) f) g := by
    refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ cM f2') (ratO.le_trans _ _ _ ?_ hg)
    have e : ratR.mul (cN ratR (M + 1)) (ratR.mul q q) = ratR.mul v (ratR.mul (ratR.mul (cN ratR (M + 1)) q) (ratR.mul (cN ratR (M + 1)) q)) := by
      refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (M + 1)) v) (ratR.mul (cN ratR (M + 1)) (ratR.mul q q))) ?_ ?_
      · rw [hv, ratR.one_mul]
      · generalize cN ratR (M + 1) = x1
        lib_ring
    rw [e]
    refine ExpProdTail.mul_le_l ratR ratO _ v0 ?_
    generalize ratR.mul (cN ratR (M + 1)) q = x at s2 cq0
    generalize ratR.add S0 e1 = y at s2
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ cq0 cq0) (to_sub ratR ratO _ _ s2)) (TwistGap.sq0 ratR ratO (ratR.add y (ratR.neg x)))) ?_
    lib_ring
  have b1 : ratO.le (ratR.add (ratR.mul (cN ratR (M + 1)) f) (ratR.mul (cN ratR (M + 1)) f)) (ratR.add g g) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ g1) (to_sub ratR ratO _ _ g1)) (by
    generalize ratR.mul (cN ratR (M + 1)) f = x1
    lib_ring)
  have K0 : ratO.le ratR.zero K' := ratO.le_trans _ _ _ S00 hS
  have sK : ratO.le (ratR.mul (cN ratR (M + 1)) q) (ratR.add K' e1) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ s2) (to_sub ratR ratO _ _ hS)) (by
    generalize ratR.mul (cN ratR (M + 1)) q = x1
    lib_ring)
  have hh := ExpWei.al_mo i h c (fun t => ratO.le t (ratR.mul v (ratR.add S0 e1))) (fun t => ratO.le (ratR.add t t) ratR.one) (fun t ht => ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ht) (to_sub ratR ratO _ _ ht)) (by
    generalize ratR.mul v (ratR.add S0 e1) = x1
    lib_ring)) h2) (pvs n D) (as h c σ n D) n z (alh q1)
  have l1 := lw hh sK (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b1) (by
    generalize ratR.mul (cN ratR (M + 1)) f = x1
    lib_ring)) hb)
  have m1 := TrunStep.ex_mo (N + 1) (ratR.add K' (ratR.neg A1)) (ratR.add (ratR.add K' e1) (ratR.neg (ratR.mul (cN ratR (M + 1)) q))) (to_sub ratR ratO _ _ (ratO.le_trans _ _ _ a1 hS)) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ s1) (by
    generalize ratR.mul (cN ratR (M + 1)) q = x1
    lib_ring))
  have m2 := TrunStep.ex_mo (N + 1) _ _ (nn_add ratR ratO _ _ s0 s0) b1
  have cn := cp_nn ε hε (n * (M + 1) + 1)
  have eK := ex_nn (N + 1) (ratR.add K' e1) (nn_add ratR ratO _ _ K0 E0)
  refine ratO.le_trans _ _ _ m1 (ratO.le_trans _ _ _ l1 ?_)
  unfold Qa
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cn (ratO.mul_nonneg _ _ w0 eK)) (to_sub ratR ratO _ _ m2)) ?_
  generalize ex (N + 1) (ratR.add (ratR.mul (cN ratR (M + 1)) f) (ratR.mul (cN ratR (M + 1)) f)) = y1
  generalize ex (N + 1) (ratR.add g g) = y2
  generalize ex (N + 1) (ratR.add K' e1) = y3
  generalize cp ε (n * (M + 1) + 1) = y4
  lib_ring
end

/-- the sum over the cells comes out of the sum over the grid -/
theorem jj_sm {A : Type} (G n : Nat) (Q1 : A → Q) (W : A → Vn Nat n → Q) : ∀ C : List A, JJ (J1 G) n (fun z => sm ratR (fun a => ratR.mul (Q1 a) (W a z)) C) = sm ratR (fun a => ratR.mul (Q1 a) (JJ (J1 G) n (W a))) C
  | [] => by
    have e : JJ (J1 G) n (fun z => ratR.mul ratR.zero ((fun _ => ratR.zero) z)) = ratR.mul ratR.zero (JJ (J1 G) n (fun _ => ratR.zero)) := jj_sc (J1 G) (mo G) (sc G) ratR.zero n (fun _ => ratR.zero)
    have e' := SumWei.jj_cg G n (fun _ => ratR.zero) (fun _ => ratR.mul ratR.zero ratR.zero) (fun _ => by lib_ring)
    show JJ (J1 G) n (fun _ => ratR.zero) = ratR.zero
    refine e'.trans (e.trans ?_)
    generalize JJ (J1 G) n (fun _ => ratR.zero) = x
    lib_ring
  | a :: C => by
    show JJ (J1 G) n (fun z => ratR.add (ratR.mul (Q1 a) (W a z)) (sm ratR (fun a => ratR.mul (Q1 a) (W a z)) C)) = ratR.add (ratR.mul (Q1 a) (JJ (J1 G) n (W a))) (sm ratR (fun a => ratR.mul (Q1 a) (JJ (J1 G) n (W a))) C)
    rw [jj_ad G n (fun z => ratR.mul (Q1 a) (W a z)) (fun z => sm ratR (fun a => ratR.mul (Q1 a) (W a z)) C), jj_sm G n Q1 W C, jj_sc (J1 G) (mo G) (sc G) (Q1 a) n (W a)]

/-- **a sum over the cells and a remainder** -/
theorem cells {A : Type} (G n : Nat) (F : Vn Nat n → Q) (Q1 : A → Q) (W : A → Vn Nat n → Q) (C : List A) (r : Q) (r0 : ratO.le ratR.zero r) (q0 : ∀ a, ratO.le ratR.zero (Q1 a)) (w0 : ∀ a z, ratO.le ratR.zero (W a z))
    (H : ∀ z, ratO.le (F z) r ∨ ∃ a, a ∈ C ∧ ratO.le (F z) (ratR.mul (Q1 a) (W a z))) :
    ratO.le (JJ (J1 G) n F) (ratR.add (sm ratR (fun a => ratR.mul (Q1 a) (JJ (J1 G) n (W a))) C) (ratR.mul r (JJ (J1 G) n (fun _ => ratR.one)))) := by
  rw [← jj_sm, ← jj_sc (J1 G) (mo G) (sc G), ← jj_ad]
  refine jj_mo (J1 G) (mo G) n _ _ (fun z => ?_)
  show ratO.le (F z) (ratR.add (sm ratR (fun a => ratR.mul (Q1 a) (W a z)) C) (ratR.mul r ratR.one))
  have t0 : ∀ a, ratO.le ratR.zero (ratR.mul (Q1 a) (W a z)) := fun a => ratO.mul_nonneg _ _ (q0 a) (w0 a z)
  cases H z with
  | inl e =>
    refine ratO.le_trans _ _ _ e (of_cert ratR ratO _ _ _ (GaussSum.sm_nn ratR ratO (fun a => ratR.mul (Q1 a) (W a z)) C (fun a _ => t0 a)) ?_)
    generalize sm ratR (fun a => ratR.mul (Q1 a) (W a z)) C = x
    lib_ring
  | inr e =>
    obtain ⟨a, ha, q⟩ := e
    refine ratO.le_trans _ _ _ q (ratO.le_trans _ _ _ (PathSize.sm_ge ratR ratO (fun a => ratR.mul (Q1 a) (W a z)) t0 C a ha) (of_cert ratR ratO _ _ _ r0 ?_))
    generalize sm ratR (fun a => ratR.mul (Q1 a) (W a z)) C = x
    lib_ring

end ActUp
#print axioms ActUp.fo_1
#print axioms ActUp.fo_0
#print axioms ActUp.al_h
#print axioms ActUp.f2_h
#print axioms ActUp.qa_nn
#print axioms ActUp.pt
#print axioms ActUp.jj_sm
#print axioms ActUp.cells
