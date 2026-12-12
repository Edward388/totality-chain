/-
  ns/StepStabE.lean — T37 cycle 1335 (goal G795a): stability form of the step-size comparison, over an ordered field.
    err_bound0   the split recursion without x₀ = 0:  x_n ≤ gⁿ·(x_0 + n·(1+k)k²C),  g = (1+k)G ≥ 1
    step_stab    StepCauchy.step_cauchy without Qe(a_0, b_0) = 0:
                   Qe(a_n, b_{2n}) ≤ gⁿ·(Qe(a_0, b_0) + n·(1+k)k²C)
  so two runs of steps 2k and k that start from nearby states stay nearby on bounded time intervals, with constants
  independent of the truncation. With EventH4 (all H¹…H⁴ small after a truncation-free time) this is the form of the
  convergence chain usable after the eventual-regularity time.

  Lean 4 core plus ns/StepCauchy, ns/ErrRec.
-/
import ns.StepCauchy

namespace StepStabE
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz SplitK ErrRec LipG StepCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem err_bound0 (k G C : R) (x L Δ : Nat → R) (hk : O.nn k) (hk0 : k ≠ K.zero) (hC : O.nn C)
    (hg : Le K O.toCone K.one (K.mul (K.add K.one k) G))
    (hsp : ∀ n, Le K O.toCone (K.mul k (x (n + 1))) (K.add (K.mul (K.mul k (K.add K.one k)) (L n)) (K.mul (K.add K.one k) (Δ n))))
    (hL : ∀ n, Le K O.toCone (L n) (K.mul G (x n))) (hΔ : ∀ n, Le K O.toCone (Δ n) (K.mul (K.mul k k) (K.mul k C))) (n : Nat) :
    Le K O.toCone (x n) (K.mul (pwr K (K.mul (K.add K.one k) G) n)
      (K.add (x 0) (K.mul (castN K n) (K.mul (K.add K.one k) (K.mul (K.mul k k) C))))) := by
  have n1k : O.nn (K.add K.one k) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) hk
  have step : ∀ n, Le K O.toCone (x (n + 1)) (K.add (K.mul (K.mul (K.add K.one k) G) (x n)) (K.mul (K.add K.one k) (K.mul (K.mul k k) C))) := by
    intro n
    have r := rec_split K O k G C (x n) (x (n + 1)) (L n) (Δ n) hk (hsp n) (hL n) (hΔ n)
    refine EnstGlobal.le_of_mul_le K O k _ _ hk hk0 (le_trans' K O.toCone _ _ _ r ⟨K.zero, O.nn_zero, ?_⟩)
    lib_ring
  exact rec_src K O _ _ x hg (O.nn_mul _ _ n1k (O.nn_mul _ _ (O.nn_sq k) hC)) step n

include mul_inv h10 in
theorem step_stab (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι k ν iν α C : R) (hk : O.nn k) (hk0 : k ≠ K.zero) (hν : O.nn ν) (hiν : K.mul ν iν = K.one) (hα : O.nn α) (hC : O.nn C)
    (a b Nb : Nat → I → V3 R) (c Nc : Nat → Nat → I → V3 R)
    (hc0 : ∀ n, c n 0 = a n)
    (hcs : ∀ n t r, Step K k ν (wt K kz r) (c n (t + 1) r) (c n t r) (Nc n t r))
    (hbs : ∀ t r, Step K k ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r))
    (hN : ∀ n t, Le K O.toCone (lsum K (fun r => dot3 K (sub3 K (Nc n t r) (Nb (2 * n + t) r)) (sub3 K (Nc n t r) (Nb (2 * n + t) r))) l)
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (c n t) (c n t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b (2 * n + t)) (b (2 * n + t)) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (c n t) (c n t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b (2 * n + t)) (b (2 * n + t)) r))) l))
    (hβ : ∀ n t, Le K O.toCone (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C2 K inv Rc t0) (Zs K l kz (c n) t))))
      (K.mul ν ν))
    (hαle : ∀ n t, Le K O.toCone (alpha K inv ι Rc l kz (c n) (fun s => b (2 * n + s)) t) α)
    (hΔ : ∀ n, Le K O.toCone (Qe K ν k l kz (a (n + 1)) (c n 2)) (K.mul (K.mul k k) (K.mul k C)))
    (n : Nat) :
    Le K O.toCone (Qe K ν k l kz (a n) (b (2 * n)))
      (K.mul (pwr K (K.mul (K.add K.one k) (GG K ν iν k α)) n)
        (K.add (Qe K ν k l kz (a 0) (b 0)) (K.mul (castN K n) (K.mul (K.add K.one k) (K.mul (K.mul k k) C))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hQn : ∀ u v, O.nn (Qe K ν k l kz u v) := fun u v =>
    O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (O.nn_mul _ _ hk (O.nn_sq ν)) (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))
  have hL : ∀ n, Le K O.toCone (Qe K ν k l kz (c n 2) (b (2 * n + 2))) (K.mul (GG K ν iν k α) (Qe K ν k l kz (a n) (b (2 * n)))) := by
    intro n
    have lp := lipschitz K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι k ν hk hν (c n) (fun s => b (2 * n + s)) (Nc n)
      (fun s => Nb (2 * n + s)) (hN n) (hcs n) (fun t r => hbs (2 * n + t) r) (hβ n) 2
    have lp' : Le K O.toCone (K.mul (K.mul ν ν) (Qe K ν k l kz (c n 2) (b (2 * n + 2))))
        (K.mul (K.mul (K.add ν (K.mul k (alpha K inv ι Rc l kz (c n) (fun s => b (2 * n + s)) 0)))
          (K.add ν (K.mul k (alpha K inv ι Rc l kz (c n) (fun s => b (2 * n + s)) 1)))) (Qe K ν k l kz (a n) (b (2 * n)))) := by
      rw [← hc0 n]
      refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ lp ⟨K.zero, O.nn_zero, ?_⟩)
      · show K.add (K.mul (K.mul ν ν) (Qe K ν k l kz (c n 2) (b (2 * n + 2)))) K.zero
          = K.mul (K.mul ν (K.mul ν K.one)) (Qe K ν k l kz (c n 2) (b (2 * n + 2)))
        lib_ring
      · show K.add (K.mul (K.mul (K.add ν (K.mul k (alpha K inv ι Rc l kz (c n) (fun s => b (2 * n + s)) 1)))
            (K.mul (K.add ν (K.mul k (alpha K inv ι Rc l kz (c n) (fun s => b (2 * n + s)) 0))) K.one))
            (Qe K ν k l kz (c n 0) (b (2 * n + 0)))) K.zero = _
        generalize alpha K inv ι Rc l kz (c n) (fun s => b (2 * n + s)) 0 = x0
        generalize alpha K inv ι Rc l kz (c n) (fun s => b (2 * n + s)) 1 = x1
        generalize Qe K ν k l kz (c n 0) (b (2 * n + 0)) = q
        lib_ring
    exact lip_G K O ν iν k α _ _ _ _ hν hiν hk (alpha_nn K O inv mul_inv h10 ι Rc l kz _ _ 0)
      (alpha_nn K O inv mul_inv h10 ι Rc l kz _ _ 1) (hαle n 0) (hαle n 1) (hQn _ _) lp'
  have gg := (G_ge_one K O ν iν k α hν hiν hk hα).2
  exact err_bound0 K O k (GG K ν iν k α) C (fun n => Qe K ν k l kz (a n) (b (2 * n)))
    (fun n => Qe K ν k l kz (c n 2) (b (2 * n + 2))) (fun n => Qe K ν k l kz (a (n + 1)) (c n 2)) hk hk0 hC gg
    (fun n => split_Qe K O ν k hν hk l kz (a (n + 1)) (c n 2) (b (2 * n + 2))) hL hΔ n

end Gen

end StepStabE

#print axioms StepStabE.err_bound0
#print axioms StepStabE.step_stab
