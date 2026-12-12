/-
  lib/ADconvGe.lean — T46 shared library (G2702, general Landau-type lower bounds for Dirichlet convolutions):
    nn_add        NN x, NN y ⇒ NN (x + y)
    nn_sum_ge     all f(x) ≥ 0, x ∈ l  ⇒  Σ_l f = f(x) + R with R ≥ 0
    dconv_ge      f, g ≥ 0, n > 0, d ∣ n  ⇒  (f ⋆ g)(n) = f(d) g(n/d) + R with R ≥ 0
    dconv_ge_one  f, g ≥ 0, n > 0  ⇒  (f ⋆ g)(n) = f(1) g(n) + R with R ≥ 0
    rsL_sq_ge     Rankin–Selberg (a² ⋆ ν)(n²) = n² + R with R ≥ 0   (any form with a(1) = 1)
    rsL_sq_ge7, rsL_sq_ge163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSAll

namespace LibADconvGe
open DetChain LibInt LibSum LibDirConv LibDivSum LibARSPos LibARSGlobal LibSqInd LibARat LibNormPiA LibSignTable LibARamanujan
  LibAVPoly

theorem nn_add {x y : Int} (hx : NN x) (hy : NN y) : NN (x + y) := by
  obtain ⟨A, hA⟩ := hx; obtain ⟨B, hB⟩ := hy
  exact ⟨A + B, by rw [hA, hB]; rfl⟩

theorem nn_sum_ge (f : Nat → Int) (h : ∀ x, NN (f x)) :
    ∀ (l : List Nat) (x : Nat), x ∈ l → ∃ R, NN R ∧ sum (toSemi intR) f l = f x + R
  | a :: l, x, hm => by
    cases hm with
    | head => exact ⟨sum (toSemi intR) f l, nn_sum f h l, rfl⟩
    | tail _ hm' =>
      obtain ⟨R, hR, he⟩ := nn_sum_ge f h l x hm'
      refine ⟨f a + R, nn_add (h a) hR, ?_⟩
      show f a + sum (toSemi intR) f l = _
      rw [he]; generalize f a = A; generalize f x = X; lib_int

/-- **A single divisor term bounds a nonnegative Dirichlet convolution from below.** -/
theorem dconv_ge (f g : Nat → Int) (hf : ∀ x, NN (f x)) (hg : ∀ x, NN (g x)) {n d : Nat} (hn : 0 < n)
    (hd1 : 1 ≤ d) (hd : d ∣ n) : ∃ R, NN R ∧ dconv intR f g n = f d * g (cof n d) + R := by
  have hm := LibDivs.divs_of hn hd1 hd
  have hnn : ∀ x, NN ((fun t => intR.mul (f t) (g (cof n t))) x) := fun x => by
    obtain ⟨A, hA⟩ := hf x; obtain ⟨B, hB⟩ := hg (cof n x)
    exact ⟨A * B, by show f x * g (cof n x) = _; rw [hA, hB]; rfl⟩
  obtain ⟨R, hR, he⟩ := nn_sum_ge _ hnn (LibDivs.divs n) d hm
  exact ⟨R, hR, he⟩

theorem dconv_ge_one (f g : Nat → Int) (hf : ∀ x, NN (f x)) (hg : ∀ x, NN (g x)) {n : Nat} (hn : 0 < n) :
    ∃ R, NN R ∧ dconv intR f g n = f 1 * g n + R := by
  obtain ⟨R, hR, he⟩ := dconv_ge f g hf hg hn (Nat.le_refl 1) ⟨n, (Nat.one_mul n).symm⟩
  have c1 : cof n 1 = n := (Nat.one_mul _).symm.trans (cof_spec (Nat.lt_succ_self 0) ⟨n, (Nat.one_mul n).symm⟩)
  rw [c1] at he
  exact ⟨R, hR, he⟩

/-- **Rankin–Selberg coefficients at squares are at least n².** -/
theorem rsL_sq_ge (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {n : Nat} (hn0 : 0 < n) :
    ∃ R, NN R ∧ rsL k e (n * n) = ((n * n : Nat) : Int) + R := by
  obtain ⟨R, hR, he⟩ := dconv_ge_one (fun x => aZ k e x * aZ k e x) nu
    (fun x => ⟨_, (natAbs_mul_self' (aZ k e x)).symm⟩) nu_nn (Nat.mul_pos hn0 hn0)
  refine ⟨R, hR, ?_⟩
  show dconv intR (fun x => aZ k e x * aZ k e x) nu (n * n) = _
  rw [he, nu_sq ⟨n, rfl⟩]
  show aZ k e 1 * aZ k e 1 * ((n * n : Nat) : Int) + R = _
  rw [aZ_one k e h1d hn]
  generalize ((n * n : Nat) : Int) = X; show 1 * 1 * X + R = X + R; lib_int

theorem rsL_sq_ge7 {n : Nat} (hn0 : 0 < n) : ∃ R, NN R ∧ rsL 0 6 (n * n) = ((n * n : Nat) : Int) + R :=
  rsL_sq_ge 0 6 (by decide) (LibNormAll.split3 LibNormAll.t7).2.1 hn0

theorem rsL_sq_ge163 {n : Nat} (hn0 : 0 < n) : ∃ R, NN R ∧ rsL 39 162 (n * n) = ((n * n : Nat) : Int) + R :=
  rsL_sq_ge 39 162 (by decide) LibNormFactor.n163 hn0

end LibADconvGe

#print axioms LibADconvGe.nn_add
#print axioms LibADconvGe.nn_sum_ge
#print axioms LibADconvGe.dconv_ge
#print axioms LibADconvGe.dconv_ge_one
#print axioms LibADconvGe.rsL_sq_ge
#print axioms LibADconvGe.rsL_sq_ge7
#print axioms LibADconvGe.rsL_sq_ge163
