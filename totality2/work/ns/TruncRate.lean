/-
  ns/TruncRate.lean — T37 cycle 1053 (goal G695): the truncation Cauchy estimate with explicit constants. If on the time
  interval the large-truncation solution A has Z(A_t) ≤ Zb and A(A_t) ≤ Aa (EnstLocalTime gives both), and the small
  one has A(B_t) ≤ Ab, and the cutoff constant satisfies 8ι²C₂·Zb ≤ ν², then (TruncCauchy.trunc_cauchy)
    ν^T Q_d(T) ≤ (ν + hα)^T (Q_d(0) + T·h·S),
    α = 8ι²C₁Zb + 4ι²·135·Ab,
    S = 2[2(2ι²·Zh·C₁·Zb + 2ι²·Aa·C₂·Zb) + 2ι²·Aa·135·Zh],   Zh = Aa/(R+1)²  (high-mode enstrophy bound).
  As R → ∞ (and C₂ → 0 by the internal cutoffs) the source S → 0: the discrete-time Galerkin family is Cauchy.

  Lean 4 core plus ns/TruncCauchy.
-/
import ns.TruncCauchy

namespace TruncRate
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- monotone in the restricted field: Z over the filtered list of A|_N ≤ Z over l of A -/
theorem Z_restr_le (l : List I) (kz : I → Mode) (inN : I → Bool) (A : I → V3 R) :
    Le K O.toCone (Zl K kz (l.filter inN) (restr K inN A)) (Zl K kz l A) := by
  have h1 := lsum_filter_le K O.toCone inN (fun p => K.mul (wt K kz p) (dot3 K (restr K inN A p) (restr K inN A p)))
    (fun p => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have h2 := lsum_le K O.toCone _ _ (fun p => part_leW K O (wt K kz p) (dot3_nn K O.toCone _) A p (inN p)) l
  exact le_trans' K O.toCone _ _ _ h1 h2

theorem Zh_le (l : List I) (kz : I → Mode) (Rc : Nat) (A : I → V3 R) (Aa : R)
    (hA : Le K O.toCone (Al K kz l A) Aa) (iR : R)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one) (hiRn : O.nn iR) :
    Le K O.toCone (Zl K kz l (hiF K (lowB Rc kz) A)) (K.mul Aa iR) := by
  have hz := high_Z K O l kz Rc A
  have ha := lsum_le K O.toCone _ _ (fun p => partH_leW K O (K.mul (wt K kz p) (wt K kz p)) (O.nn_sq _) A p (lowB Rc kz p)) l
  have h3 := le_trans' K O.toCone _ _ _ hz (le_trans' K O.toCone _ _ _ ha hA)
  have h4 := le_mul_nn K O.toCone iR _ _ hiRn h3
  show Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rc kz) A p) (hiF K (lowB Rc kz) A p))) l) _
  generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rc kz) A p) (hiF K (lowB Rc kz) A p))) l = Zh at h4 ⊢
  generalize castN K (Rc + 1) = c at h4 hiR
  have e : K.mul iR (K.mul (K.mul c c) Zh) = K.mul (K.mul (K.mul c c) iR) Zh := by lib_ring
  rw [e, hiR, K.mul_comm iR] at h4
  rw [show K.mul K.one Zh = Zh by lib_ring] at h4
  exact h4

theorem mm (x x' y y' : R) (hx : O.nn x) (hy' : O.nn y') (h1 : Le K O.toCone x x') (h2 : Le K O.toCone y y') :
    Le K O.toCone (K.mul x y) (K.mul x' y') :=
  le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone x _ _ hx h2) (ForceSob.le_mul_right' K O.toCone h1 hy')

theorem nn_of_le (x y : R) (hx : O.nn x) (h : Le K O.toCone x y) : O.nn y := by
  cases h with
  | intro d hd => rw [← hd.2]; exact O.nn_add _ _ hx hd.1

include mul_inv h10 in
theorem trunc_rate (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (hZA : ∀ t, Le K O.toCone (Zl K kz l (A t)) Zb) (hAA : ∀ t, Le K O.toCone (Al K kz l (A t)) Aa)
    (hAB : ∀ t, Le K O.toCone (Al K kz (l.filter (lowB Rc kz)) (B t)) Ab)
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
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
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
  have hAh : ∀ t, Le K O.toCone (Al K kz l (hiF K (lowB Rc kz) (A t))) Aa := fun t =>
    le_trans' K O.toCone _ _ _ (lsum_le K O.toCone _ _ (fun p => partH_leW K O (K.mul (wt K kz p) (wt K kz p)) (O.nn_sq _) (A t) p (lowB Rc kz p)) l) (hAA t)
  have nZh : O.nn (K.mul Aa iR) := O.nn_mul _ _ hAa hiRn
  refine trunc_cauchy K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν _ _ hh hν
    (O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hZb)))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ nii (O.nn_mul _ _ n135 hAb))))
    (O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_add _ _
        (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nZh (O.nn_mul _ _ nC1 hZb))))
        (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ hAa (O.nn_mul _ _ nC2 hZb))))))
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

end TruncRate

#print axioms TruncRate.Z_restr_le
#print axioms TruncRate.Zh_le
#print axioms TruncRate.mm
#print axioms TruncRate.nn_of_le
#print axioms TruncRate.trunc_rate
