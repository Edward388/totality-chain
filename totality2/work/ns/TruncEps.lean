/-
  ns/TruncEps.lean — T37 cycle 1782 (goal G852k): an explicit truncation rate. In TruncStart3 the source is
  S = iR·S₁ with S₁ independent of R (iR = 1/(R+1)²), so
    eps_le     cm·cj ≤ cR², cR²·iR = 1, cj·ε = 1  ⇒  cm·iR ≤ ε
    sq_ge      m(j+1) ≤ (m(j+1) + 1)²   in the ring
    trunc_eps  if gr^T·T·h·S₁ ≤ m (a natural bound, gr = ν + hα) then the cutoff R = m(j+1) gives
               ν^T·Q_d(T) ≤ 1/(j+1)
  for every fine truncation l: the coarse Galerkin truncations of small H²/H³ data are Cauchy with an explicit
  modulus (no extraction, no choice).
  Lean 4 core plus ns/TruncStart3, ns/LatticeSum (castN_mul).
-/
import ns.TruncStart3

namespace TruncEps
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem eps_le (cm cj cR iR eps : R) (hiRn : O.nn iR) (hepsn : O.nn eps) (hiR : K.mul (K.mul cR cR) iR = K.one)
    (heps : K.mul cj eps = K.one) (h : Le K O.toCone (K.mul cm cj) (K.mul cR cR)) :
    Le K O.toCone (K.mul cm iR) eps := by
  have m := ForceSob.le_mul_right' K O.toCone h (O.nn_mul _ _ hiRn hepsn)
  have e1 : K.mul (K.mul cm cj) (K.mul iR eps) = K.mul (K.mul cm iR) (K.mul cj eps) := by lib_ring
  have e2 : K.mul (K.mul cR cR) (K.mul iR eps) = K.mul (K.mul (K.mul cR cR) iR) eps := by lib_ring
  rw [e1, heps, e2, hiR] at m
  have e3 : K.mul (K.mul cm iR) K.one = K.mul cm iR := by lib_ring
  have e4 : K.mul K.one eps = eps := by lib_ring
  rw [e3, e4] at m
  exact m

theorem sq_ge (m j : Nat) :
    Le K O.toCone (K.mul (castN K m) (castN K (j + 1)))
      (K.mul (castN K (m * (j + 1) + 1)) (castN K (m * (j + 1) + 1))) := by
  rw [← castN_mul K m (j + 1)]
  generalize m * (j + 1) = x
  show Le K O.toCone (castN K x) (K.mul (K.add K.one (castN K x)) (K.add K.one (castN K x)))
  have hx : O.nn (castN K x) := RatModel.nn_cast K O.toCone x
  refine ⟨K.add (K.mul (castN K x) (castN K x)) (K.add (castN K x) K.one),
    O.nn_add _ _ (O.nn_sq _) (O.nn_add _ _ hx (RatModel.nn_one' K O.toCone)), ?_⟩
  generalize castN K x = X
  lib_ring

include mul_inv h10 in
theorem trunc_eps (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa Bb iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa) (hBb : O.nn Bb)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (small3 : Le K O.toCone (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (QH3 K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQ3 : Le K O.toCone (QH3 K ν h kz l A 0) (K.mul ν Bb))
    (gr S1 : R) (hgr : gr = (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa)))))))
    (hS1 : S1 = (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C1' K inv R') Aa))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Bb (K.mul (C2' K inv R' t0) Aa))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) Aa)))))))
    (hB0 : B 0 = restr K (lowB Rc kz) (A 0))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))
      (K.mul ν ν)) (T : Nat)
    (m jj : Nat) (eps : R) (hepsn : O.nn eps) (heps : K.mul (castN K (jj + 1)) eps = K.one) (hRc : Rc = m * (jj + 1))
    (hG : Le K O.toCone (K.mul (pwr K gr T) (K.mul (castN K T) (K.mul h S1))) (castN K m)) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      eps := by
  subst hRc
  have t := trunc_start3 K O inv mul_inv h10 l kz hd h1 M hM (m * (jj + 1)) R' t0 hRM ι h ν Aa Bb iR hh hν hν0 hAa hBb
    hiRn hiR A B hA hB smallA hQA small3 hQ3 hB0 hβc T
  have e : (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa)))))) T)
        (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Aa))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Bb iR) (K.mul (C2' K inv R' t0) Aa))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))
      = K.mul (K.mul (pwr K gr T) (K.mul (castN K T) (K.mul h S1))) iR := by
    rw [hgr, hS1]
    lib_ring
  rw [e] at t
  have g2 := ForceSob.le_mul_right' K O.toCone hG hiRn
  exact le_trans' K O.toCone _ _ _ t (le_trans' K O.toCone _ _ _ g2
    (eps_le K O (castN K m) (castN K (jj + 1)) (castN K (m * (jj + 1) + 1)) iR eps hiRn hepsn hiR heps (sq_ge K O m jj)))

end Gen
end TruncEps

#print axioms TruncEps.eps_le
#print axioms TruncEps.sq_ge
#print axioms TruncEps.trunc_eps
