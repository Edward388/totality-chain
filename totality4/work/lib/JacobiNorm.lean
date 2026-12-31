/-
  lib/JacobiNorm.lean — T46 shared library, cycle 346 (G21, G22): norm of Jacobi sums, shift of additive characters.

  Setting of GaussJacobi·GaussNorm (values in a commutative ring E):
    chi_one       χ(1)χ̄(1) = 1, χ multiplicative ⇒ χ(1) = 1
    gauss_shift   a ≠ 0 ⇒ Σ_x χ(x)ψ(ax) = χ̄(a)·G(χ)                           (G22)
    gauss_sq      η² = 1 (x ≠ 0), Σ η = 0 ⇒ G(η)² = η(−1)·q                     (quadratic character)
    jacobi_norm   E an integral domain, q ≠ 0 in E, χ, λ, χλ nontrivial ⇒ J(χ,λ)·J(χ̄,λ̄) = q     (G21)
  Lean 4 core only, no axioms.
-/
import lib.GaussNorm

namespace LibJacobiNorm
open DetChain LibRing LibSum LibSemi LibLegSum LibPoly LibGaussJacobi

variable {R : Type} [DecidableEq R] (K : CRing R) {E : Type} (KE : CRing E)
  (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els)

omit [DecidableEq R] in
theorem chi_one (χ χb : R → E) (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y)) (a : KE.mul (χ K.one) (χb K.one) = KE.one) :
    χ K.one = KE.one := by
  have b : χ K.one = KE.mul (χ K.one) (χ K.one) := by rw [← hχ]; rw [show K.mul K.one K.one = K.one by lib_ring]
  calc χ K.one = KE.mul (χ K.one) (KE.mul (χ K.one) (χb K.one)) := by rw [a]; lib_ring
    _ = KE.mul (KE.mul (χ K.one) (χ K.one)) (χb K.one) := by lib_ring
    _ = KE.mul (χ K.one) (χb K.one) := by rw [← b]
    _ = KE.one := a

include hd hall in
/-- **Σ_x χ(x)ψ(ax) = χ̄(a) G(χ).** -/
theorem gauss_shift (χ χb ψ : R → E) (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y))
    (hinvχ : ∀ x, x ≠ K.zero → KE.mul (χ x) (χb x) = KE.one) (h10 : K.one ≠ K.zero)
    (a ai : R) (ha : a ≠ K.zero) (hai : K.mul a ai = K.one) :
    sum (toSemi KE) (fun x => KE.mul (χ x) (ψ (K.mul a x))) els = KE.mul (χb a) (G KE els ψ χ) := by
  have e := reindex_bij (toSemi KE) els (oh KE els hd hall) (fun y => K.mul ai y) (fun x => K.mul a x)
    (fun y => by show K.mul ai (K.mul a y) = y; rw [← K.mul_assoc, K.mul_comm ai a, hai]; lib_ring)
    (fun y => by show K.mul a (K.mul ai y) = y; rw [← K.mul_assoc, hai]; lib_ring)
    (fun x => KE.mul (χ x) (ψ (K.mul a x)))
  refine Eq.trans e.symm ?_
  unfold G
  refine Eq.trans ?_ (mul_sum (toSemi KE) _ _ els).symm
  have h1 := chi_one K KE χ χb hχ (hinvχ K.one h10)
  have hai' : χ ai = χb a := by
    have u : KE.mul (χ a) (χ ai) = KE.one := by rw [← hχ, hai, h1]
    calc χ ai = KE.mul (KE.mul (χ a) (χb a)) (χ ai) := by rw [hinvχ a ha]; lib_ring
      _ = KE.mul (KE.mul (χ a) (χ ai)) (χb a) := by lib_ring
      _ = χb a := by rw [u]; lib_ring
  apply sum_ext (toSemi KE); intro y
  show KE.mul (χ (K.mul ai y)) (ψ (K.mul a (K.mul ai y))) = KE.mul (χb a) (KE.mul (χ y) (ψ y))
  rw [hχ, hai', show K.mul a (K.mul ai y) = y by rw [← K.mul_assoc, hai]; lib_ring]; lib_ring

variable (ψ : R → E) (hψ : ∀ x y, ψ (K.add x y) = KE.mul (ψ x) (ψ y)) (hψ0 : ψ K.zero = KE.one)
  (hnt : ∀ c, c ≠ K.zero → sum (toSemi KE) (fun x => ψ (K.mul c x)) els = KE.zero)
  (hinv : ∀ t, t ≠ K.zero → ∃ ti, K.mul t ti = K.one) (h10 : K.one ≠ K.zero)

include hd hall hψ hψ0 hnt hinv h10 in
/-- **Quadratic character: G(η)² = η(−1)q.** -/
theorem gauss_sq (η : R → E) (hη : ∀ x y, η (K.mul x y) = KE.mul (η x) (η y)) (hη0 : η K.zero = KE.zero)
    (hηη : ∀ x, x ≠ K.zero → KE.mul (η x) (η x) = KE.one) (hs : sum (toSemi KE) η els = KE.zero) :
    KE.mul (G KE els ψ η) (G KE els ψ η) = KE.mul (η (K.neg K.one)) (sum (toSemi KE) (fun _ => KE.one) els) :=
  LibGaussNorm.gauss_norm K KE els hd hall η η ψ hη hη hη0 hηη hs hψ hψ0 hnt hinv h10

omit [DecidableEq R] in
theorem sq_neg_one (χ χb : R → E) (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y)) (a : KE.mul (χ K.one) (χb K.one) = KE.one) :
    KE.mul (χ (K.neg K.one)) (χ (K.neg K.one)) = KE.one := by
  rw [← hχ, show K.mul (K.neg K.one) (K.neg K.one) = K.one by lib_ring, chi_one K KE χ χb hχ a]

include hd hall hψ hψ0 hnt hinv h10 in
/-- **J(χ,λ)·J(χ̄,λ̄) = q.** -/
theorem jacobi_norm (hE : NoZD KE) (hq : sum (toSemi KE) (fun _ => KE.one) els ≠ KE.zero)
    (χ χb l lb : R → E)
    (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y)) (hχb : ∀ x y, χb (K.mul x y) = KE.mul (χb x) (χb y))
    (hl : ∀ x y, l (K.mul x y) = KE.mul (l x) (l y)) (hlb : ∀ x y, lb (K.mul x y) = KE.mul (lb x) (lb y))
    (hχ0 : χ K.zero = KE.zero) (hχb0 : χb K.zero = KE.zero) (hl0 : l K.zero = KE.zero)
    (iχ : ∀ x, x ≠ K.zero → KE.mul (χ x) (χb x) = KE.one) (il : ∀ x, x ≠ K.zero → KE.mul (l x) (lb x) = KE.one)
    (sχb : sum (toSemi KE) χb els = KE.zero) (slb : sum (toSemi KE) lb els = KE.zero)
    (s1 : sum (toSemi KE) (fun x => KE.mul (χ x) (l x)) els = KE.zero)
    (s2 : sum (toSemi KE) (fun x => KE.mul (χb x) (lb x)) els = KE.zero) :
    KE.mul (J K KE els χ l) (J K KE els χb lb) = sum (toSemi KE) (fun _ => KE.one) els := by
  have A := gauss_jacobi K KE els hd hall χ l ψ hχ hl hχ0 hψ hinv s1
  have B := gauss_jacobi K KE els hd hall χb lb ψ hχb hlb hχb0 hψ hinv s2
  have N1 := LibGaussNorm.gauss_norm K KE els hd hall χ χb ψ hχ hχb hχ0 iχ sχb hψ hψ0 hnt hinv h10
  have N2 := LibGaussNorm.gauss_norm K KE els hd hall l lb ψ hl hlb hl0 il slb hψ hψ0 hnt hinv h10
  have N3 := LibGaussNorm.gauss_norm K KE els hd hall (fun x => KE.mul (χ x) (l x)) (fun x => KE.mul (χb x) (lb x)) ψ
    (fun x y => by show KE.mul (χ (K.mul x y)) (l (K.mul x y)) = _; rw [hχ, hl]; lib_ring)
    (fun x y => by show KE.mul (χb (K.mul x y)) (lb (K.mul x y)) = _; rw [hχb, hlb]; lib_ring)
    (by show KE.mul (χ K.zero) (l K.zero) = KE.zero; rw [hχ0]; lib_ring)
    (fun x hx => by
      show KE.mul (KE.mul (χ x) (l x)) (KE.mul (χb x) (lb x)) = KE.one
      have a := iχ x hx; have b := il x hx
      calc KE.mul (KE.mul (χ x) (l x)) (KE.mul (χb x) (lb x)) = KE.mul (KE.mul (χ x) (χb x)) (KE.mul (l x) (lb x)) := by lib_ring
        _ = KE.one := by rw [a, b]; lib_ring)
    s2 hψ hψ0 hnt hinv h10
  have c1 := sq_neg_one K KE χ χb hχ (iχ K.one h10)
  have c2 := sq_neg_one K KE l lb hl (il K.one h10)
  -- (G χ G l)(G χb G lb) in two ways
  have key : KE.mul (KE.mul (G KE els ψ χ) (G KE els ψ χb)) (KE.mul (G KE els ψ l) (G KE els ψ lb))
      = KE.mul (KE.mul (J K KE els χ l) (J K KE els χb lb))
          (KE.mul (G KE els ψ (fun x => KE.mul (χ x) (l x))) (G KE els ψ (fun x => KE.mul (χb x) (lb x)))) := by
    calc _ = KE.mul (KE.mul (G KE els ψ χ) (G KE els ψ l)) (KE.mul (G KE els ψ χb) (G KE els ψ lb)) := by lib_ring
      _ = _ := by rw [A, B]; lib_ring
  rw [N1, N2, N3] at key
  show _ = sum (toSemi KE) (fun _ => KE.one) els
  generalize sum (toSemi KE) (fun _ => KE.one) els = q at key hq ⊢
  generalize KE.mul (J K KE els χ l) (J K KE els χb lb) = jj at key ⊢
  generalize χ (K.neg K.one) = u at key c1
  generalize l (K.neg K.one) = v at key c2
  -- u v q q = jj u v q, (uv)² = 1 ⇒ q q = jj q
  have k2 : KE.mul q (KE.add q (KE.neg jj)) = KE.zero := by
    have : KE.mul (KE.mul u v) (KE.mul u v) = KE.one := by
      calc KE.mul (KE.mul u v) (KE.mul u v) = KE.mul (KE.mul u u) (KE.mul v v) := by lib_ring
        _ = KE.one := by rw [c1, c2]; lib_ring
    calc KE.mul q (KE.add q (KE.neg jj))
        = KE.mul (KE.mul (KE.mul u v) (KE.mul u v)) (KE.mul q (KE.add q (KE.neg jj))) := by rw [this]; lib_ring
      _ = KE.mul (KE.mul u v) (KE.add (KE.mul (KE.mul u q) (KE.mul v q)) (KE.neg (KE.mul jj (KE.mul (KE.mul u v) q)))) := by lib_ring
      _ = KE.zero := by rw [key]; lib_ring
  cases hE _ _ k2 with
  | inl h => exact absurd h hq
  | inr h => calc jj = KE.add jj (KE.add q (KE.neg jj)) := by rw [h]; lib_ring
      _ = q := by lib_ring

end LibJacobiNorm

#print axioms LibJacobiNorm.chi_one
#print axioms LibJacobiNorm.gauss_shift
#print axioms LibJacobiNorm.gauss_sq
#print axioms LibJacobiNorm.jacobi_norm

#print axioms LibJacobiNorm.sq_neg_one
