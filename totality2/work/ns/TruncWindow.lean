/-
  ns/TruncWindow.lean — T37 cycle 1866 (goal G852e, restated): metastability from a convergence modulus.
  The window form 'for every ε and every F : ℕ → ℕ some window [N, F(N)] of cutoffs is ε-close' needs a rate; with
  the rate of TruncUniform (error ≤ iR·κ·2Q₂(A, 0), iR = 1/(R+1)², κ independent of R) it holds with N explicit:
    inv_anti      a ≤ b, a·ia = 1, b·ib = 1, ia, ib ≥ 0  ⇒  ib ≤ ia
    iR_anti       N ≤ R  ⇒  1/(R+1)² ≤ 1/(N+1)²
    trunc_tail    iN·κ·2Q₂ ≤ ε  ⇒  every cutoff R ≥ N has ν²·Q_d(n) ≤ ε for all times n
    trunc_window  for every F : ℕ → ℕ there is N₀ (= N) with every cutoff R in [N₀, F(N₀)] ε-close at all times
  (small data: the smallness hypotheses of TruncUniform). The window statement without a rate (from compactness
  alone) is the convergence question itself and stays with the main problem.
  Lean 4 core plus ns/TruncUniform.
-/
import ns.TruncUniform

namespace TruncWindow
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem inv_anti (a b ia ib : R) (hia : O.nn ia) (hib : O.nn ib) (hab : Le K O.toCone a b)
    (ha : K.mul a ia = K.one) (hb : K.mul b ib = K.one) : Le K O.toCone ib ia := by
  cases hab with
  | intro d hd =>
    refine ⟨K.mul (K.mul d ia) ib, O.nn_mul _ _ (O.nn_mul _ _ hd.1 hia) hib, ?_⟩
    have e1 : K.add ib (K.mul (K.mul d ia) ib) = K.add (K.mul (K.mul a ia) ib) (K.mul (K.mul d ia) ib) := by
      rw [ha]; lib_ring
    have e2 : K.add (K.mul (K.mul a ia) ib) (K.mul (K.mul d ia) ib) = K.mul (K.mul (K.add a d) ib) ia := by lib_ring
    rw [e1, e2, hd.2, hb]; lib_ring

theorem iR_anti (N Rc : Nat) (hN : N ≤ Rc) (iN iR : R) (hiNn : O.nn iN) (hiRn : O.nn iR)
    (hiN : K.mul (K.mul (castN K (N + 1)) (castN K (N + 1))) iN = K.one)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one) : Le K O.toCone iR iN :=
  inv_anti K O _ _ iN iR hiNn hiRn
    (EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _)
      (RatModel.cast_mono K O.toCone _ _ (Nat.succ_le_succ hN))) hiN hiR

include mul_inv h10 in
theorem trunc_tail (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (A : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν))
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l A 0))
      (K.mul ν (K.mul ν ν)))
    (N : Nat) (iN eps : R) (hiNn : O.nn iN) (hiN : K.mul (K.mul (castN K (N + 1)) (castN K (N + 1))) iN = K.one)
    (heps : Le K O.toCone (K.mul (K.mul iN (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l A 0))) eps) :
    ∀ Rc, N ≤ Rc → ∀ (iR : R), O.nn iR → K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one →
      ∀ (B : Nat → I → V3 R), (∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)) →
      B 0 = restr K (lowB Rc kz) (A 0) →
      ∀ n, Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n)) eps := by
  intro Rc hN iR hiRn hiR B hB hB0 n
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hQ0 : O.nn (QH K ν h kz l A 0) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
        (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l))
  have n2 : O.nn (two' K) := two
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nii : O.nn (K.mul ι ι) := O.nn_sq ι
  have nkap : O.nn (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135)))))) :=
    O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hAa)))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nC2 hAa))))) (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ hAa n135))))
  have u := trunc_uniform K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa hiRn hiR A B hA hB
    hQA hB0 hsm n small2
  have m := le_mul_right' K O.toCone (le_mul_right' K O.toCone (iR_anti K O N Rc hN iN iR hiNn hiRn hiN hiR) nkap)
    (O.nn_mul _ _ two hQ0)
  exact le_trans' K O.toCone _ _ _ u (le_trans' K O.toCone _ _ _ m heps)

include mul_inv h10 in
theorem trunc_window (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (A : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν))
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l A 0))
      (K.mul ν (K.mul ν ν)))
    (N : Nat) (iN eps : R) (hiNn : O.nn iN) (hiN : K.mul (K.mul (castN K (N + 1)) (castN K (N + 1))) iN = K.one)
    (heps : Le K O.toCone (K.mul (K.mul iN (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l A 0))) eps) :
    ∀ F : Nat → Nat, ∃ N0, ∀ Rc, N0 ≤ Rc → Rc ≤ F N0 → ∀ (iR : R), O.nn iR → K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one →
      ∀ (B : Nat → I → V3 R), (∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)) →
      B 0 = restr K (lowB Rc kz) (A 0) →
      ∀ n, Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n)) eps :=
  fun _ => ⟨N, fun Rc hN _ => trunc_tail K O inv mul_inv h10 l kz hd h1 M hM R' t0 hRM ι h ν Aa hh hν hν0 hAa A hA hQA
    hsm small2 N iN eps hiNn hiN heps Rc hN⟩

end Gen
end TruncWindow

#print axioms TruncWindow.inv_anti
#print axioms TruncWindow.iR_anti
#print axioms TruncWindow.trunc_tail
#print axioms TruncWindow.trunc_window
