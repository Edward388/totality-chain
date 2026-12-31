/-
  ym/SumWei — T45, CL1-b3 (Band0, region of BandP, step 47m-15bp): the grid sum of a function near the exponential of a form, by the product weights.
  F is a function on the grid in n variables, s = (M+1) i Σ_k p_k y_k² the form of ym/ExpWei, K the shift of the exponential, E the truncated exponential.
    jj_ad    the sum over the grid is additive
    lower    **if the weight is 0 or E(K − s) ≤ d F at each point of the grid, E(K) Σ Wi ≤ c^(n(M+1)+1) d Σ F**
    upper    **if each point has F ≤ r, or i p_k y_k² ≤ 1/2 for all k, (M+1) Σ (i p_k y_k²)² ≤ g and F ≤ d E(K − s), then
                 Σ F ≤ c^(n(M+1)+1) d E(K) E(2 g) Σ Wi + r Σ 1**
  Points where the weight vanishes need no hypothesis in lower: there F ≥ 0 is enough.  The number r is the remainder of the points where the form is large.
  That the action of the lattice satisfies the hypotheses is not shown here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ExpWei

namespace SumWei

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum (sN)
open PivGau (Vn JJ jj_mo jj_sc)
open PivGrid (J1 Wi mo sc wi_nn)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp cp_nn o1)
open ExpWei (fo f2 al)

theorem j1_ad (f g : Nat → Q) : ∀ N, J1 N (fun x => ratR.add (f x) (g x)) = ratR.add (J1 N f) (J1 N g)
  | 0 => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | N + 1 => by
    have e := j1_ad f g N
    unfold J1 at e ⊢
    show ratR.add (sN ratR (fun x => ratR.add (f x) (g x)) N) (ratR.add (f N) (g N)) = ratR.add (ratR.add (sN ratR f N) (f N)) (ratR.add (sN ratR g N) (g N))
    rw [e]
    generalize sN ratR f N = x
    generalize sN ratR g N = y
    lib_ring

theorem jj_cg (N : Nat) (n : Nat) (F G : Vn Nat n → Q) (h : ∀ z, F z = G z) : JJ (J1 N) n F = JJ (J1 N) n G :=
  ratO.le_antisymm _ _ (jj_mo (J1 N) (mo N) n F G (fun z => R2aAbs.leq ratR ratO _ _ (h z))) (jj_mo (J1 N) (mo N) n G F (fun z => R2aAbs.leq ratR ratO _ _ (h z).symm))

theorem jj_ad (N : Nat) : ∀ (n : Nat) (F G : Vn Nat n → Q), JJ (J1 N) n (fun z => ratR.add (F z) (G z)) = ratR.add (JJ (J1 N) n F) (JJ (J1 N) n G)
  | 0, _, _ => rfl
  | n + 1, F, G => by
    have a := jj_cg N n (fun r => J1 N (fun x => ratR.add (F (x, r)) (G (x, r)))) (fun r => ratR.add (J1 N (fun x => F (x, r))) (J1 N (fun x => G (x, r)))) (fun r => j1_ad _ _ N)
    exact a.trans (jj_ad N n _ _)

section
variable (i : Q) (i0 : ratO.le ratR.zero i) (M : Nat) (h c : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat)
variable (p : Nat → Q) (p0 : ∀ k, ratO.le ratR.zero (p k)) (a : (n : Nat) → Vn Nat n → Q) (n G : Nat)

include i0 hB hε p0 in
/-- **from below** -/
theorem lower (T : T4 B ε N) (K : Q) (hK : ratO.le K B) (F : Vn Nat n → Q) (F0 : ∀ z, ratO.le ratR.zero (F z)) (d : Q) (d0 : ratO.le ratR.zero d)
    (H : ∀ z, Wi i M h c p a n z = ratR.zero ∨ (ratO.le (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))) K ∧
      ratO.le (ex N (ratR.add K (ratR.neg (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z)))))) (ratR.mul d (F z)))) :
    ratO.le (ratR.mul (ex N K) (JJ (J1 G) n (Wi i M h c p a n))) (ratR.mul (ratR.mul (cp ε (n * (M + 1) + 1)) d) (JJ (J1 G) n F)) := by
  have cn := cp_nn ε hε (n * (M + 1) + 1)
  rw [← jj_sc (J1 G) (mo G) (sc G), ← jj_sc (J1 G) (mo G) (sc G)]
  refine jj_mo (J1 G) (mo G) n _ _ (fun z => ?_)
  show ratO.le (ratR.mul (ex N K) (Wi i M h c p a n z)) (ratR.mul (ratR.mul (cp ε (n * (M + 1) + 1)) d) (F z))
  cases H z with
  | inl e =>
    rw [e]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cn d0) (F0 z))
    generalize ex N K = x
    lib_ring
  | inr e =>
    have u := ExpWei.up i i0 M h c B ε hB hε N T p p0 a n z K hK e.1
    have v := ExpProdTail.mul_le_l ratR ratO _ cn e.2
    rw [ratR.mul_comm (ex N K), ratR.mul_assoc]
    exact ratO.le_trans _ _ _ u v

include i0 hB hε p0 in
/-- **from above** -/
theorem upper (T : T4 B ε (N + 1)) (K g : Q) (K0 : ratO.le ratR.zero K) (hb : ratO.le (ratR.add K (ratR.add g g)) B) (F : Vn Nat n → Q) (d r : Q) (d0 : ratO.le ratR.zero d) (r0 : ratO.le ratR.zero r) (g0 : ratO.le ratR.zero g)
    (H : ∀ z, ratO.le (F z) r ∨ (al i h c (fun t => ratO.le (ratR.add t t) ratR.one) p a n z ∧ ratO.le (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))) K ∧
      ratO.le (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)) g ∧
      ratO.le (F z) (ratR.mul d (ex (N + 1) (ratR.add K (ratR.neg (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))))))))) :
    ratO.le (JJ (J1 G) n F) (ratR.add (ratR.mul (ratR.mul (ratR.mul (cp ε (n * (M + 1) + 1)) d) (ratR.mul (ex (N + 1) K) (ex (N + 1) (ratR.add g g)))) (JJ (J1 G) n (Wi i M h c p a n))) (ratR.mul r (JJ (J1 G) n (fun _ => ratR.one)))) := by
  have cn := cp_nn ε hε (n * (M + 1) + 1)
  have eK := ex_nn (N + 1) K K0
  have eg := ex_nn (N + 1) _ (nn_add ratR ratO _ _ g0 g0)
  have q0 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ cn d0) (ratO.mul_nonneg _ _ eK eg)
  rw [← jj_sc (J1 G) (mo G) (sc G), ← jj_sc (J1 G) (mo G) (sc G), ← jj_ad]
  refine jj_mo (J1 G) (mo G) n _ _ (fun z => ?_)
  show ratO.le (F z) (ratR.add (ratR.mul (ratR.mul (ratR.mul (cp ε (n * (M + 1) + 1)) d) (ratR.mul (ex (N + 1) K) (ex (N + 1) (ratR.add g g)))) (Wi i M h c p a n z)) (ratR.mul r ratR.one))
  have w0 := wi_nn i M h c p a n z
  cases H z with
  | inl e =>
    refine ratO.le_trans _ _ _ e (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ q0 w0) ?_)
    generalize ratR.mul (ratR.mul (ratR.mul (cp ε (n * (M + 1) + 1)) d) (ratR.mul (ex (N + 1) K) (ex (N + 1) (ratR.add g g)))) (Wi i M h c p a n z) = x
    lib_ring
  | inr e =>
    have s0 : ratO.le ratR.zero (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)) := by
      rw [← ExpWei.ls_2]
      exact TreeExp.s22_nn _
    have b1 : ratO.le (ratR.add (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)) (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z))) (ratR.add g g) := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ e.2.2.1) (to_sub ratR ratO _ _ e.2.2.1)) ?_
      generalize ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z) = x
      lib_ring
    have b2 : ratO.le (ratR.add K (ratR.add (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)) (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)))) B := by
      refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b1) ?_) hb
      generalize ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z) = x
      lib_ring
    have l := ExpWei.low i i0 M h c B ε hB hε N T p p0 a n z K e.1 e.2.1 b2
    have m := TrunStep.ex_mo (N + 1) _ _ (nn_add ratR ratO _ _ s0 s0) b1
    have k1 := ratO.mul_nonneg _ _ d0 (to_sub ratR ratO _ _ l)
    have k2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d0 cn) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ w0 eK) (to_sub ratR ratO _ _ m))
    refine ratO.le_trans _ _ _ e.2.2.2 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ k1 k2) r0) ?_)
    generalize ex (N + 1) (ratR.add K (ratR.neg (ratR.mul (cN ratR (M + 1)) (ratR.mul i (fo h c p a n z))))) = x1
    generalize ex (N + 1) (ratR.add (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z)) (ratR.mul (cN ratR (M + 1)) (f2 i h c p a n z))) = x2
    generalize ex (N + 1) (ratR.add g g) = x3
    generalize ex (N + 1) K = x4
    generalize cp ε (n * (M + 1) + 1) = x5
    generalize Wi i M h c p a n z = x6
    lib_ring
end

end SumWei
#print axioms SumWei.j1_ad
#print axioms SumWei.jj_cg
#print axioms SumWei.jj_ad
#print axioms SumWei.lower
#print axioms SumWei.upper
