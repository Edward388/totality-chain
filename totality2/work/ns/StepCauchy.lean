/-
  ns/StepCauchy.lean — T37 cycle 1123 (goal G717d): the step-size Cauchy estimate for the implicit-viscosity
  Fourier–Galerkin scheme, over an ordered field. Let a be the scheme with step 2k, b the scheme with step k, and for
  each n let c n be the k-scheme started at a_n (c n 0 = a n). Measure errors in Qe(u, v) = νZ(u − v) + kν²A(u − v).
    split_Qe      k·Qe(u, v) ≤ k(1 + k)·Qe(c, v) + (1 + k)·Qe(u, c)              (SplitK)
    step_cauchy   if the local defect Qe(a_{n+1}, c n 2) ≤ k³C (DefectSum/DefectOrder), the k-scheme pairs satisfy
                  the hypotheses of EnstLipschitz with α_t ≤ α, and Qe(a_0, b_0) = 0, then for every n
                    Qe(a_n, b_{2n}) ≤ gⁿ·(n·(1 + k)k²C),   g = (1 + k)(ν + kα)²ν⁻²,
  i.e. O(k) on any interval nk ≤ T with a factor independent of the truncation (EnstLipschitz with T = 2, LipG,
  ErrRec.err_bound).

  Lean 4 core plus ns/EnstLipschitz, ns/SplitK, ns/ErrRec, ns/LipG.
-/
import ns.EnstLipschitz
import ns.SplitK
import ns.ErrRec
import ns.LipG

namespace StepCauchy
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz SplitK ErrRec LipG

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def Qe (ν k : R) (l : List I) (kz : I → Mode) (u v : I → V3 R) : R :=
  K.add (K.mul ν (lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K u v r) (dF K u v r))) l))
    (K.mul (K.mul k (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K u v r) (dF K u v r))) l))

theorem dF_split (u c v : I → V3 R) (r : I) : dF K u v r = add3 K (dF K c v r) (dF K u c r) := by
  show sub3 K (u r) (v r) = add3 K (sub3 K (c r) (v r)) (sub3 K (u r) (c r))
  apply v3_ext
  · show K.add (u r).x (K.neg (v r).x) = K.add (K.add (c r).x (K.neg (v r).x)) (K.add (u r).x (K.neg (c r).x)); lib_ring
  · show K.add (u r).y (K.neg (v r).y) = K.add (K.add (c r).y (K.neg (v r).y)) (K.add (u r).y (K.neg (c r).y)); lib_ring
  · show K.add (u r).z (K.neg (v r).z) = K.add (K.add (c r).z (K.neg (v r).z)) (K.add (u r).z (K.neg (c r).z)); lib_ring

theorem split_Qe (ν k : R) (hν : O.nn ν) (hk : O.nn k) (l : List I) (kz : I → Mode) (u c v : I → V3 R) :
    Le K O.toCone (K.mul k (Qe K ν k l kz u v))
      (K.add (K.mul (K.mul k (K.add K.one k)) (Qe K ν k l kz c v)) (K.mul (K.add K.one k) (Qe K ν k l kz u c))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have s1 := split_k_sum K O.toCone l k (wt K kz) hw (dF K c v) (dF K u c)
  have s2 := split_k_sum K O.toCone l k (fun r => K.mul (wt K kz r) (wt K kz r)) (fun r => O.nn_sq _) (dF K c v) (dF K u c)
  have e1 : lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K u v r) (dF K u v r))) l
      = lsum K (fun r => K.mul (wt K kz r) (dot3 K (add3 K (dF K c v r) (dF K u c r)) (add3 K (dF K c v r) (dF K u c r)))) l :=
    lsum_ext K _ _ (fun r => by rw [dF_split K u c v r]) l
  have e2 : lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K u v r) (dF K u v r))) l
      = lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (add3 K (dF K c v r) (dF K u c r)) (add3 K (dF K c v r) (dF K u c r)))) l :=
    lsum_ext K _ _ (fun r => by rw [dF_split K u c v r]) l
  have t := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone ν _ _ hν s1)
    (le_mul_nn K O.toCone (K.mul k (K.mul ν ν)) _ _ (O.nn_mul _ _ hk (O.nn_sq ν)) s2)
  unfold Qe
  rw [e1, e2]
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩)
  · generalize lsum K (fun r => K.mul (wt K kz r) (dot3 K (add3 K (dF K c v r) (dF K u c r)) (add3 K (dF K c v r) (dF K u c r)))) l = Z
    generalize lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (add3 K (dF K c v r) (dF K u c r)) (add3 K (dF K c v r) (dF K u c r)))) l = A
    lib_ring
  · show _ = K.add (K.mul (K.mul k (K.add K.one k))
        (K.add (K.mul ν (lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K c v r) (dF K c v r))) l))
          (K.mul (K.mul k (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K c v r) (dF K c v r))) l))))
      (K.mul (K.add K.one k)
        (K.add (K.mul ν (lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K u c r) (dF K u c r))) l))
          (K.mul (K.mul k (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K u c r) (dF K u c r))) l))))
    generalize lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K c v r) (dF K c v r))) l = Z1
    generalize lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K c v r) (dF K c v r))) l = A1
    generalize lsum K (fun r => K.mul (wt K kz r) (dot3 K (dF K u c r) (dF K u c r))) l = Z2
    generalize lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (dF K u c r) (dF K u c r))) l = A2
    lib_ring

/-- the rate α_t of EnstLipschitz for the pair (u, v) at time t -/
def alpha (ι : R) (Rc : Nat) (l : List I) (kz : I → Mode) (u v : Nat → I → V3 R) (t : Nat) : R :=
  K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) (Zs K l kz u t))))
    (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) (As K l kz v t))))

include mul_inv h10 in
theorem alpha_nn (ι : R) (Rc : Nat) (l : List I) (kz : I → Mode) (u v : Nat → I → V3 R) (t : Nat) :
    O.nn (alpha K inv ι Rc l kz u v t) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nC1 : O.nn (C1 K inv Rc) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (iv_nn K O inv mul_inv h10 Rc))
  exact O.nn_add _ _
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) (O.nn_mul _ _ nC1
      (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l))))
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135)
      (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))))

include mul_inv h10 in
theorem step_cauchy (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (hx0 : Qe K ν k l kz (a 0) (b 0) = K.zero) (n : Nat) :
    Le K O.toCone (Qe K ν k l kz (a n) (b (2 * n)))
      (K.mul (pwr K (K.mul (K.add K.one k) (GG K ν iν k α)) n)
        (K.mul (castN K n) (K.mul (K.add K.one k) (K.mul (K.mul k k) C)))) := by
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
  exact err_bound K O k (GG K ν iν k α) C (fun n => Qe K ν k l kz (a n) (b (2 * n)))
    (fun n => Qe K ν k l kz (c n 2) (b (2 * n + 2))) (fun n => Qe K ν k l kz (a (n + 1)) (c n 2)) hk hk0 hC gg hx0
    (fun n => split_Qe K O ν k hν hk l kz (a (n + 1)) (c n 2) (b (2 * n + 2))) hL hΔ n

end Gen

end StepCauchy

#print axioms StepCauchy.dF_split
#print axioms StepCauchy.split_Qe
#print axioms StepCauchy.alpha_nn
#print axioms StepCauchy.step_cauchy
