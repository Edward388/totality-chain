/-
  ns/TruncDampSum.lean — T37 cycle 1818 (goal G857d, piece 2): the truncation comparison with a time-dependent source.
  As TruncDamp3 but with the high-mode masses bounded by the fine scheme's own norms at time t,
      Z(hi_R A_t) ≤ A(A_t)/(R+1)²,   A(hi_R A_t) ≤ B(A_t)/(R+1)²,
  so the source is S_t = 2[2(2ι²(A(A_t) iR)C₁Aa + 2ι²(B(A_t) iR)C₂Aa) + 2ι²Aa·135·A(A_t) iR] and (DampSum.damp_sum)
    trunc_damp_sum   Q_d(n) ≤ Σ_{t<n} h·S_t
  — every term is iR times a time-integrable norm (Σ_t h·A(A_t), Σ_t h·B(A_t) are bounded by EnstDiss), so the
  bound is uniform in n once those sums are bounded (piece 3). No H³ hypothesis is needed here.
  Lean 4 core plus ns/TruncDamp3, ns/DampSum.
-/
import ns.TruncDamp3
import ns.DampSum

namespace TruncDampSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def St (kz : I → Mode) (l : List I) (R' t0 : Nat) (ι Aa iR : R) (A : Nat → I → V3 R) (t : Nat) : R :=
  K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul (Al K kz l (A t)) iR) (K.mul (C1' K inv R') Aa))))
      (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul (Bl K kz l (A t)) iR) (K.mul (C2' K inv R' t0) Aa))))))
    (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul (Al K kz l (A t)) iR))))))

include mul_inv h10 in
theorem trunc_damp_sum (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (hB0 : B 0 = restr K (lowB Rc kz) (A 0))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) (n : Nat) :
    Le K O.toCone (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n)
      (tsum K (fun t => K.mul h (St K inv kz l R' t0 ι Aa iR A t)) n) := by
  have q := qh_restr K O ν h hν hh kz l (lowB Rc kz) A B hB0
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have smallB := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ ncH (O.nn_sq ι)) q) smallA
  have bA := a_bound K O inv mul_inv h10 l kz hd h1 M hM ι h ν Aa hh hν hν0 A hA smallA hQA
  have bB := a_bound K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz (pw_filter kz (lowB Rc kz) l hd) h1 M
    (fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)) ι h ν Aa hh hν hν0 B hB smallB (le_trans' K O.toCone _ _ _ q hQA)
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
  have hZh : ∀ t, Le K O.toCone (Zl K kz l (hiF K (lowB Rc kz) (A t))) (K.mul (Al K kz l (A t)) iR) := fun t =>
    TruncRate.Zh_le K O l kz Rc (A t) (Al K kz l (A t)) (le_refl' K O.toCone _) iR hiR hiRn
  have hAh : ∀ t, Le K O.toCone (Al K kz l (hiF K (lowB Rc kz) (A t))) (K.mul (Bl K kz l (A t)) iR) := fun t =>
    Ah_le K O l kz Rc (A t) (Bl K kz l (A t)) (le_refl' K O.toCone _) iR hiR hiRn
  have nZh : ∀ t, O.nn (K.mul (Al K kz l (A t)) iR) := fun t => O.nn_mul _ _ (hAn _ _) hiRn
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
  have hS : ∀ t, Le K O.toCone (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) (St K inv kz l R' t0 ι Aa iR A t) := by
    intro t
    refine le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (TruncRate.mm K O _ _ _ _ (hZn _ _) (O.nn_mul _ _ nC1 hAa) (hZh t) (le_mul_nn K O.toCone _ _ _ nC1 (bA t).2))))
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (TruncRate.mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ nC2 hAa) (hAh t) (le_mul_nn K O.toCone _ _ _ nC2 (bA t).2))))))
      (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
        (TruncRate.mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ n135 (nZh t)) (bA t).1 (le_mul_nn K O.toCone _ _ _ n135 (hZh t))))))
  have t := DampSum.damp_sum K O ν h
    (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
    (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
    (fun t => alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t))
    (fun t => bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t)))
    (fun t => St K inv kz l R' t0 ι Aa iR A t) hh
    (fun t => O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 (hZn _ _))))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ nii (O.nn_mul _ _ n135 (hAn _ _)))))
    (fun t => hAn _ _) (fun t => EnstH2.Z_le_A K O kz h1 _ _) hab
    (fun s => le_trans' K O.toCone _ _ _
      (TruncStep.trunc_step K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν hh hν A B hA (fun t r _ => hB t r) s)
      (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) (le_mul_nn K O.toCone h _ _ hh (hS s)))) n
  rw [qd_zero K ν h kz (l.filter (lowB Rc kz)) (lowB Rc kz) A B hB0, zero_add' K] at t
  exact t

end Gen
end TruncDampSum

#print axioms TruncDampSum.trunc_damp_sum
