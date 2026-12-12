/-
  ns/TruncDamp3.lean — T37 cycle 1812 (goal G857b): the time-uniform-rate truncation estimate for small data.
  With the hypotheses of TruncStart3 (small H² and H³ data, B_0 = A_0|_N) and the smallness condition
      α* + β* ≤ ν²,   α* = 8ι²C₁Aa + 4·135ι²Aa,   β* = 8ι²C₂Aa
  (which bounds alph + bet at every step), TruncDamp.trunc_damp gives
    trunc_damp3   Q_d(n) ≤ n·h·S,   S = 2[2(2ι²(Aa iR)C₁Aa + 2ι²(Bb iR)C₂Aa) + 2ι²Aa·135·Aa iR],  iR = 1/(R+1)²
  — no factor (ν + hα)^n: on [0, T] (nh = T) the truncation error is T·S = O(T/R²), uniformly in the fine
  truncation l.
  Lean 4 core plus ns/TruncDamp, ns/TruncStart3.
-/
import ns.TruncDamp
import ns.TruncStart3

namespace TruncDamp3
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_damp3 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa Bb iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (small3 : Le K O.toCone (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (QH3 K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQ3 : Le K O.toCone (QH3 K ν h kz l A 0) (K.mul ν Bb))
    (hB0 : B 0 = restr K (lowB Rc kz) (A 0))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) (n : Nat) :
    Le K O.toCone (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n)
      (K.mul (castN K n) (K.mul h (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Aa))))
          (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Bb iR) (K.mul (C2' K inv R' t0) Aa))))))
        (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))) := by
  have q := qh_restr K O ν h hν hh kz l (lowB Rc kz) A B hB0
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have smallB := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ ncH (O.nn_sq ι)) q) smallA
  have bA := a_bound K O inv mul_inv h10 l kz hd h1 M hM ι h ν Aa hh hν hν0 A hA smallA hQA
  have bB := a_bound K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz (pw_filter kz (lowB Rc kz) l hd) h1 M
    (fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)) ι h ν Aa hh hν hν0 B hB smallB (le_trans' K O.toCone _ _ _ q hQA)
  have b3 := b_bound K O inv mul_inv h10 l kz hd h1 M hM ι h ν Bb hh hν hν0 A hA small3 hQ3
  have n2 : O.nn (two' K) := two
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nii : O.nn (K.mul ι ι) := O.nn_sq ι
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (L : List I) (u : I → V3 R), O.nn (Zl K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) L
  have hAn : ∀ (L : List I) (u : I → V3 R), O.nn (Al K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L
  have hZa : ∀ t, Le K O.toCone (Zl K kz (l.filter (lowB Rc kz)) (restr K (lowB Rc kz) (A t))) Aa := fun t =>
    le_trans' K O.toCone _ _ _ (TruncRate.Z_restr_le K O l kz (lowB Rc kz) (A t)) (bA t).2
  have hZh : ∀ t, Le K O.toCone (Zl K kz l (hiF K (lowB Rc kz) (A t))) (K.mul Aa iR) := fun t =>
    TruncRate.Zh_le K O l kz Rc (A t) Aa (bA t).1 iR hiR hiRn
  have hAh : ∀ t, Le K O.toCone (Al K kz l (hiF K (lowB Rc kz) (A t))) (K.mul Bb iR) := fun t =>
    Ah_le K O l kz Rc (A t) Bb (b3 t) iR hiR hiRn
  have nZh : O.nn (K.mul Aa iR) := O.nn_mul _ _ hAa hiRn
  have hab : ∀ t, Le K O.toCone (K.add (alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t))
      (bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t)))) (K.mul ν ν) := fun t =>
    le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _
      (le_add' K O.toCone _ _ _ _
        (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (le_mul_nn K O.toCone _ _ _ nii
          (le_mul_nn K O.toCone _ _ _ nC1 (hZa t))))
        (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 n2) (le_mul_nn K O.toCone _ _ _ nii
          (le_mul_nn K O.toCone _ _ _ n135 (bB t).1))))
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2))
        (le_mul_nn K O.toCone _ _ _ nii (le_mul_nn K O.toCone _ _ _ nC2 (hZa t))))) hsm
  have hS : ∀ t, Le K O.toCone (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Aa))))
          (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Bb iR) (K.mul (C2' K inv R' t0) Aa))))))
        (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))) := by
    intro t
    refine le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (TruncRate.mm K O _ _ _ _ (hZn _ _) (O.nn_mul _ _ nC1 hAa) (hZh t) (le_mul_nn K O.toCone _ _ _ nC1 (bA t).2))))
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (TruncRate.mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ nC2 hAa) (hAh t) (le_mul_nn K O.toCone _ _ _ nC2 (bA t).2))))))
      (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
        (TruncRate.mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ n135 nZh) (bA t).1 (le_mul_nn K O.toCone _ _ _ n135 (hZh t))))))
  have t := TruncDamp.trunc_damp K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν _ hh hν A B hA
    (fun t r _ => hB t r) hab hS n
  rw [qd_zero K ν h kz (l.filter (lowB Rc kz)) (lowB Rc kz) A B hB0, zero_add' K] at t
  exact t

end Gen
end TruncDamp3

#print axioms TruncDamp3.trunc_damp3
