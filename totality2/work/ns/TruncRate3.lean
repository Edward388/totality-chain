/-
  ns/TruncRate3.lean — T37 cycle 1776 (goal G852i, piece a): the truncation Cauchy estimate with a source that decays
  in the cutoff R for fixed internal cutoffs R', t0. TruncRate bounded the high-mode H² mass Σ_{|k|>R} w²|A|² only by
  Aa, which leaves a term 2ι²·Aa·C₂·Zb in the source that does not vanish as R → ∞. With an H³ bound B(A_t) ≤ Bb
  (B = Σ w³|a|², EnstH3.h3_global for small data):
    high_A       (R+1)²·Σ w²|hi_R a|² ≤ Σ w³|hi_R a|²
    Ah_le        Σ w²|hi_R A|² ≤ Bb/(R+1)²
    trunc_rate3  ν^T Q_d(T) ≤ (ν + hα)^T (Q_d(0) + T·h·S),
                 S = 2[2(2ι²·(Aa/(R+1)²)·C₁·Zb + 2ι²·(Bb/(R+1)²)·C₂·Zb) + 2ι²·Aa·135·Aa/(R+1)²],
  so every term of S carries 1/(R+1)² while α does not depend on R: S = O(1/R²) at a fixed growth factor.
  Lean 4 core plus ns/TruncRate.
-/
import ns.TruncRate

namespace TruncRate3
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def Bl (kz : I → Mode) (L : List I) (u : I → V3 R) : R :=
  lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (u p) (u p))) L

theorem high_A (l : List I) (kz : I → Mode) (Rc : Nat) (a : I → V3 R) :
    Le K O.toCone (K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1)))
        (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l))
      (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l) := by
  rw [← lsum_mul_left]
  refine lsum_le K O.toCone _ _ (fun p => ?_) l
  show Le K O.toCone (K.mul _ (K.mul (K.mul (wt K kz p) (wt K kz p))
      (dot3 K (cond (lowB Rc kz p) (z3 K) (a p)) (cond (lowB Rc kz p) (z3 K) (a p)))))
    (K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
      (dot3 K (cond (lowB Rc kz p) (z3 K) (a p)) (cond (lowB Rc kz p) (z3 K) (a p))))
  cases hb : lowB Rc kz p with
  | true =>
    refine ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.mul _ (K.mul (K.mul (wt K kz p) (wt K kz p))
        (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) K.zero
      = K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero))
    lib_ring
  | false =>
    have hge : Rc + 1 ≤ nrm (kz p) := by
      cases Nat.lt_or_ge Rc (nrm (kz p)) with
      | inl lt => exact lt
      | inr ge => exact absurd (Nat.ble_eq_true_of_le ge) (by
          show ¬ Nat.ble (nrm (kz p)) Rc = true; rw [show Nat.ble (nrm (kz p)) Rc = lowB Rc kz p from rfl, hb]; exact Bool.noConfusion)
    have m := RatModel.cast_mono K O.toCone _ _ hge
    have sq := EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _) m
    have w1 := le_trans' K O.toCone _ _ _ sq (nrm_le_dot K O.toCone (kz p))
    have m2 := ForceSob.le_mul_right' K O.toCone w1
      (O.nn_mul _ _ (O.nn_sq (wt K kz p)) (dot3_nn K O.toCone (a p)))
    have e2 : K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p)))
        = K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a p) (a p)) := by
      show K.mul (wt K kz p) (K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) = _; lib_ring
    rw [e2] at m2
    exact m2

theorem Ah_le (l : List I) (kz : I → Mode) (Rc : Nat) (A : I → V3 R) (Bb : R)
    (hB : Le K O.toCone (Bl K kz l A) Bb) (iR : R)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one) (hiRn : O.nn iR) :
    Le K O.toCone (Al K kz l (hiF K (lowB Rc kz) A)) (K.mul Bb iR) := by
  have hz := high_A K O l kz Rc A
  have ha := lsum_le K O.toCone _ _ (fun p => partH_leW K O (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
    (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) A p (lowB Rc kz p)) l
  have h3 := le_trans' K O.toCone _ _ _ hz (le_trans' K O.toCone _ _ _ ha hB)
  have h4 := le_mul_nn K O.toCone iR _ _ hiRn h3
  show Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
    (dot3 K (hiF K (lowB Rc kz) A p) (hiF K (lowB Rc kz) A p))) l) _
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
    (dot3 K (hiF K (lowB Rc kz) A p) (hiF K (lowB Rc kz) A p))) l = Ah at h4 ⊢
  generalize castN K (Rc + 1) = c at h4 hiR
  have e : K.mul iR (K.mul (K.mul c c) Ah) = K.mul (K.mul (K.mul c c) iR) Ah := by lib_ring
  rw [e, hiR, K.mul_comm iR] at h4
  rw [show K.mul K.one Ah = Ah by lib_ring] at h4
  exact h4

include mul_inv h10 in
theorem trunc_rate3 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (hZA : ∀ t, Le K O.toCone (Zl K kz l (A t)) Zb) (hAA : ∀ t, Le K O.toCone (Al K kz l (A t)) Aa)
    (hAB : ∀ t, Le K O.toCone (Al K kz (l.filter (lowB Rc kz)) (B t)) Ab)
    (Bb : R) (hBb : O.nn Bb) (hBA : ∀ t, Le K O.toCone (Bl K kz l (A t)) Bb)
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν)) (T : Nat) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Bb iR) (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) := by
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nii : O.nn (K.mul ι ι) := O.nn_sq ι
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (L : List I) (u : I → V3 R), O.nn (Zl K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) L
  have hAn : ∀ (L : List I) (u : I → V3 R), O.nn (Al K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L
  have refl := fun (x : R) => le_refl' K O.toCone x
  have hZa : ∀ t, Le K O.toCone (Zl K kz (l.filter (lowB Rc kz)) (restr K (lowB Rc kz) (A t))) Zb := fun t =>
    le_trans' K O.toCone _ _ _ (Z_restr_le K O l kz (lowB Rc kz) (A t)) (hZA t)
  have hZh : ∀ t, Le K O.toCone (Zl K kz l (hiF K (lowB Rc kz) (A t))) (K.mul Aa iR) := fun t =>
    Zh_le K O l kz Rc (A t) Aa (hAA t) iR hiR hiRn
  have hAh : ∀ t, Le K O.toCone (Al K kz l (hiF K (lowB Rc kz) (A t))) (K.mul Bb iR) := fun t =>
    Ah_le K O l kz Rc (A t) Bb (hBA t) iR hiR hiRn
  have nBh : O.nn (K.mul Bb iR) := O.nn_mul _ _ hBb hiRn
  have nZh : O.nn (K.mul Aa iR) := O.nn_mul _ _ hAa hiRn
  refine TruncCauchy.trunc_cauchy K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν _ _ hh hν
    (O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hZb)))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ nii (O.nn_mul _ _ n135 hAb))))
    (O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_add _ _
        (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nZh (O.nn_mul _ _ nC1 hZb))))
        (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nBh (O.nn_mul _ _ nC2 hZb))))))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ hAa (O.nn_mul _ _ n135 nZh))))))
    A B hA hB ?_ ?_ ?_ T
  · intro t
    exact le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (le_mul_nn K O.toCone _ _ _ nii
        (le_mul_nn K O.toCone _ _ _ nC1 (hZa t))))
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 n2) (le_mul_nn K O.toCone _ _ _ nii
        (le_mul_nn K O.toCone _ _ _ n135 (hAB t))))
  · intro t
    exact le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2))
      (le_mul_nn K O.toCone _ _ _ nii (le_mul_nn K O.toCone _ _ _ nC2 (hZa t)))) hβc
  · intro t
    refine le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
      (le_mul_nn K O.toCone _ _ _ n2 (le_add' K O.toCone _ _ _ _
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (mm K O _ _ _ _ (hZn _ _) (O.nn_mul _ _ nC1 hZb) (hZh t) (le_mul_nn K O.toCone _ _ _ nC1 (hZA t)))))
        (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
          (mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ nC2 hZb) (hAh t) (le_mul_nn K O.toCone _ _ _ nC2 (hZA t)))))))
      (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nii
        (mm K O _ _ _ _ (hAn _ _) (O.nn_mul _ _ n135 nZh) (hAA t) (le_mul_nn K O.toCone _ _ _ n135 (hZh t))))))

end Gen
end TruncRate3

#print axioms TruncRate3.high_A
#print axioms TruncRate3.Ah_le
#print axioms TruncRate3.trunc_rate3
