/-
  ns/StepUniformS.lean — T37 cycle 1842 (goal G858a — done): the time-uniform step-size estimate for the scheme.
  a = the 2k-scheme, b = the k-scheme, c_n = the k-scheme started at a_n (all Galerkin, forces Nl, on the modes l),
  Qe(u, v) = νZ(u − v) + kν²A(u − v). If for every n the pair (c_n, b_{2n+·}) has 2(α_t + β_t) ≤ ν² (doubled rates,
  small data), the local defect Qe(a_{n+1}, c_n(2)) ≤ k³C, iP·(2m)² = 1 (m = ν + kν²), G = iP·(2ν + kν²)² and
  (1 + k)G + d = 1, c·d = 1, then
    step_uniform_s   Qe(a_n, b_{2n}) ≤ Qe(a_0, b_0) + (1 + k)k²C·c   for every n
  (StepCauchy.split_Qe, StepContract.two_step, StepUniform.step_uniform): the step-size error does not grow in time.
  Lean 4 core plus ns/StepUniform, ns/StepContract, ns/StepCauchy.
-/
import ns.StepUniform
import ns.StepContract
import ns.StepCauchy

namespace StepUniformS
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect StepCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem step_uniform_s (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι k ν iP C d c : R) (hk : O.nn k) (hk0 : k ≠ K.zero) (hν : O.nn ν) (hiPn : O.nn iP) (hiP : K.mul iP (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul k (K.mul ν ν)))) 2) = K.one)
    (hC : O.nn C) (hdn : O.nn d) (hcn : O.nn c)
    (hr : K.add (K.mul (K.add K.one k) (K.mul iP (pwr K (K.add (K.add ν ν) (K.mul k (K.mul ν ν))) 2))) d = K.one) (hcd : K.mul c d = K.one)
    (a b : Nat → I → V3 R) (cc : Nat → Nat → I → V3 R) (hc0 : ∀ n, cc n 0 = a n)
    (hcs : ∀ n t r, Step K k ν (wt K kz r) (cc n (t + 1) r) (cc n t r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (cc n t) (cc n t) r))
    (hbs : ∀ t r, Step K k ν (wt K kz r) (b (t + 1) r) (b t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hab : ∀ n t, Le K O.toCone (K.mul (K.add K.one K.one) (K.add (alphaT K inv ι Rc l kz (cc n) (fun s => b (2 * n + s)) t)
      (betaT K inv ι Rc t0 l kz (cc n) t))) (K.mul ν ν))
    (hΔ : ∀ n, Le K O.toCone (Qe K ν k l kz (a (n + 1)) (cc n 2)) (K.mul (K.mul k k) (K.mul k C))) (n : Nat) :
    Le K O.toCone (Qe K ν k l kz (a n) (b (2 * n)))
      (K.add (Qe K ν k l kz (a 0) (b 0)) (K.mul (K.mul (K.add K.one k) (K.mul (K.mul k k) C)) c)) := by
  have hy : ∀ n, Le K O.toCone (Qe K ν k l kz (cc n 2) (b (2 * n + 2)))
      (K.mul (K.mul iP (pwr K (K.add (K.add ν ν) (K.mul k (K.mul ν ν))) 2)) (Qe K ν k l kz (a n) (b (2 * n)))) := by
    intro n
    have t := StepContract.two_step K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι k ν iP hk hν hiPn hiP (cc n)
      (fun s => b (2 * n + s)) (hcs n) (fun t r => hbs (2 * n + t) r) (hab n)
    rw [← hc0 n]
    exact t
  have hG : O.nn (K.mul iP (pwr K (K.add (K.add ν ν) (K.mul k (K.mul ν ν))) 2)) := O.nn_mul _ _ hiPn (EnstGronwall.pwr_nn K O _
    (O.nn_add _ _ (O.nn_add _ _ hν hν) (O.nn_mul _ _ hk (O.nn_sq ν))) 2)
  have hQn : ∀ u v, O.nn (Qe K ν k l kz u v) := fun u v =>
    O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (O.nn_mul _ _ hk (O.nn_sq ν)) (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))
  exact StepUniform.step_uniform K O k (K.mul iP (pwr K (K.add (K.add ν ν) (K.mul k (K.mul ν ν))) 2)) C d c (fun n => Qe K ν k l kz (a n) (b (2 * n)))
    (fun n => Qe K ν k l kz (cc n 2) (b (2 * n + 2))) (fun n => Qe K ν k l kz (a (n + 1)) (cc n 2))
    hk hk0 hG hC hdn hcn (hQn _ _) hr hcd
    (fun n => split_Qe K O ν k hν hk l kz (a (n + 1)) (cc n 2) (b (2 * n + 2))) hy hΔ n

end Gen
end StepUniformS

#print axioms StepUniformS.step_uniform_s
