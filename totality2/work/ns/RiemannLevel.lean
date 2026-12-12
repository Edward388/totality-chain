/-
  ns/RiemannLevel.lean — T37 cycle 1904 (goal G860e, piece b3): RiemannInst's four cell hypotheses from four simpler
  per-level bounds (2h = 1, every k, m):
    qa  (A_{j+1}(2k) − A_j(k))² ≤ α·hʲ        coefficient, same time      (StepUniformS via QeComp)
    qf  (F_{j+1}(2k) − F_j(k))² ≤ φ·hʲ        force, same time            (ForceLipZ + QeComp + StepUniformS)
    sa  (A_{j+1}(m+1) − A_{j+1}(m))² ≤ β·hʲ   one fine step               (TimeLip.comp_lip)
    sf  (F_{j+1}(m+1) − F_{j+1}(m))² ≤ ψ·hʲ   force over one fine step    (ForceLipZ + TimeLip)
    tri_sq        (x − z)² ≤ 2(x − y)² + 2(y − z)²
    riemann_level ⇒ the Riemann sums of F − c·A(+1) are Cauchy   (RiemannInst with P = 2φ + 2ψ, Q = 2α + 2β)
  Lean 4 core plus ns/RiemannInst.
-/
import ns.RiemannInst

namespace RiemannLevel
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealArch EnstGronwall DyadicLarge
  RiemannStep RealLinear RealSqrtRate RiemannCauchySq RiemannInst

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem tri_sq (x y z : R) :
    Le K O.toCone (K.mul (sub K x z) (sub K x z))
      (K.add (K.mul (tw K) (K.mul (sub K x y) (sub K x y))) (K.mul (tw K) (K.mul (sub K y z) (sub K y z)))) :=
  ⟨K.mul (sub K (K.add x z) (K.add y y)) (sub K (K.add x z) (K.add y y)), O.nn_sq _, by unfold sub tw; lib_ring⟩

theorem two_bound (x y z u v : R) (hu : Le K O.toCone (K.mul (sub K x y) (sub K x y)) u)
    (hv : Le K O.toCone (K.mul (sub K y z) (sub K y z)) v) :
    Le K O.toCone (K.mul (sub K x z) (sub K x z)) (K.add (K.mul (tw K) u) (K.mul (tw K) v)) := by
  have ntw : O.nn (tw K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  exact le_trans' K O.toCone _ _ _ (tri_sq K O x y z)
    (le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ ntw hu) (le_mul_nn K O.toCone _ _ _ ntw hv))

theorem sq_symm (x y : R) : K.mul (sub K x y) (sub K x y) = K.mul (sub K y x) (sub K y x) := by unfold sub; lib_ring

theorem widen (s a b h : R) (hb : O.nn b) (hh : O.nn h) (ha : Le K O.toCone s (K.mul a h)) :
    Le K O.toCone s (K.mul (K.add a b) h) :=
  le_trans' K O.toCone _ _ _ ha ⟨K.mul b h, O.nn_mul _ _ hb hh, by lib_ring⟩

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include mul_inv in
theorem riemann_level (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (F A : Nat → Nat → R) (c α φ β ψ h T' : R)
    (n : Nat → Nat) (hp : Nat → R) (hα : O.nn α) (hφ : O.nn φ) (hβ : O.nn β) (hψ : O.nn ψ) (hh : O.nn h)
    (hh2 : K.mul h (tw K) = K.one) (hpn : ∀ j, O.nn (hp j)) (hnT : ∀ j, K.mul (castN K (n j)) (hp j) = T')
    (hn2 : ∀ j, n (j + 1) = 2 * n j) (hp2 : ∀ j, K.add (hp (j + 1)) (hp (j + 1)) = hp j)
    (qa : ∀ j k, Le K O.toCone (K.mul (sub K (A (j + 1) (2 * k)) (A j k)) (sub K (A (j + 1) (2 * k)) (A j k))) (K.mul α (pwr K h j)))
    (qf : ∀ j k, Le K O.toCone (K.mul (sub K (F (j + 1) (2 * k)) (F j k)) (sub K (F (j + 1) (2 * k)) (F j k))) (K.mul φ (pwr K h j)))
    (sa : ∀ j m, Le K O.toCone (K.mul (sub K (A (j + 1) (m + 1)) (A (j + 1) m)) (sub K (A (j + 1) (m + 1)) (A (j + 1) m))) (K.mul β (pwr K h j)))
    (sf : ∀ j m, Le K O.toCone (K.mul (sub K (F (j + 1) (m + 1)) (F (j + 1) m)) (sub K (F (j + 1) (m + 1)) (F (j + 1) m))) (K.mul ψ (pwr K h j))) :
    Cauchy K (posO K O) (fun j => sumN K (fun k => K.mul (K.add (hp j) (hp j)) (sub K (F j k) (K.mul c (A j (k + 1))))) (n j)) := by
  have ntw : O.nn (tw K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nP : O.nn (K.add (K.mul (tw K) φ) (K.mul (tw K) ψ)) := O.nn_add _ _ (O.nn_mul _ _ ntw hφ) (O.nn_mul _ _ ntw hψ)
  have nQ : O.nn (K.add (K.mul (tw K) α) (K.mul (tw K) β)) := O.nn_add _ _ (O.nn_mul _ _ ntw hα) (O.nn_mul _ _ ntw hβ)
  have ph : ∀ j, O.nn (pwr K h j) := pwr_nn K O h hh
  -- the two-term bound, rearranged to (2u + 2v)·hʲ
  have tb : ∀ (j : Nat) (x y z u v : R), Le K O.toCone (K.mul (sub K x y) (sub K x y)) (K.mul u (pwr K h j)) →
      Le K O.toCone (K.mul (sub K y z) (sub K y z)) (K.mul v (pwr K h j)) →
      Le K O.toCone (K.mul (sub K x z) (sub K x z)) (K.mul (K.add (K.mul (tw K) u) (K.mul (tw K) v)) (pwr K h j)) := by
    intro j x y z u v h1 h2
    refine le_trans' K O.toCone _ _ _ (two_bound K O x y z _ _ h1 h2) ⟨K.zero, O.nn_zero, ?_⟩
    lib_ring
  refine riemann_inst K O inv mul_inv arch F A c (K.add (K.mul (tw K) φ) (K.mul (tw K) ψ))
    (K.add (K.mul (tw K) α) (K.mul (tw K) β)) h T' n hp nP nQ hh hh2 hpn hnT hn2 hp2 ?_ ?_ ?_ ?_
  · -- hF0
    intro j k _
    refine le_trans' K O.toCone _ _ _ (widen K O _ φ (K.add φ (K.mul (tw K) ψ)) _ (O.nn_add _ _ hφ (O.nn_mul _ _ ntw hψ)) (ph j) (qf j k))
      ⟨K.zero, O.nn_zero, ?_⟩
    unfold tw; lib_ring
  · -- hF1: via F_{j+1}(2k)
    intro j k _
    exact tb j _ _ _ ψ φ (sf j (2 * k)) (qf j k) |> fun t => le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, by lib_ring⟩
  · -- hA0: via A_{j+1}(2k+2)
    intro j k _
    have q := qa j (k + 1)
    have s := sa j (2 * k + 1)
    rw [sq_symm K (A (j + 1) (2 * k + 1 + 1)) (A (j + 1) (2 * k + 1))] at s
    exact le_trans' K O.toCone _ _ _ (tb j _ (A (j + 1) (2 * k + 1 + 1)) _ β α s q) ⟨K.zero, O.nn_zero, by lib_ring⟩
  · -- hA1
    intro j k _
    have q : Le K O.toCone (K.mul (sub K (A (j + 1) (2 * k + 1 + 1)) (A j (k + 1))) (sub K (A (j + 1) (2 * k + 1 + 1)) (A j (k + 1))))
        (K.mul α (pwr K h j)) := qa j (k + 1)
    refine le_trans' K O.toCone _ _ _ (widen K O _ α (K.add α (K.mul (tw K) β)) _ (O.nn_add _ _ hα (O.nn_mul _ _ ntw hβ)) (ph j) q)
      ⟨K.zero, O.nn_zero, ?_⟩
    unfold tw; lib_ring

end Gen
end RiemannLevel

#print axioms RiemannLevel.tri_sq
#print axioms RiemannLevel.two_bound
#print axioms RiemannLevel.riemann_level
