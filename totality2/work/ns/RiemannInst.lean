/-
  ns/RiemannInst.lean — T37 cycle 1896 (goal G860e, piece a): Riemann sums of an integrand f_j(k) = F_j(k) − c·A_j(k+1)
  (force minus implicit dissipation) converge when F and A have squared level-to-level differences O(hʲ) (2h = 1):
    sq_diff2      (x − c y)² ≤ 2x² + 2c²y²
    g             g 0 = g 1 = 1, g (j+2) = h·g j   (g j = h^⌊j/2⌋, no division)
    g_lower       hʲ ≤ (g j)²;   g_upper  (g j)² ≤ 2hʲ
    riemann_inst  hypotheses: n_j cells of width 2h'_j with n_j·h'_j = T', and for k < n_j
                    (F_{j+1}(2k) − F_j(k))², (F_{j+1}(2k+1) − F_j(k))² ≤ P·hʲ,
                    (A_{j+1}(2k+1) − A_j(k+1))², (A_{j+1}(2k+2) − A_j(k+1))² ≤ Q·hʲ
                  ⇒  S_j = Σ_{k<n_j} 2h'_j f_j(k) is Cauchy   (ε_j = δ_j = (M + 1)·g j, M = 2P + 2c²Q;
                  RiemannCauchySq with D = 8T'²(M + 1)²).
  Lean 4 core plus ns/RiemannCauchySq.
-/
import ns.RiemannCauchySq

namespace RiemannInst
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealArch EnstGronwall DyadicLarge
  RiemannStep RealLinear RealSqrtRate RiemannCauchySq

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sq_diff2 (x y c : R) :
    Le K O.toCone (K.mul (sub K x (K.mul c y)) (sub K x (K.mul c y)))
      (K.add (K.mul (tw K) (K.mul x x)) (K.mul (tw K) (K.mul (K.mul c c) (K.mul y y)))) :=
  ⟨K.mul (K.add x (K.mul c y)) (K.add x (K.mul c y)), O.nn_sq _, by unfold sub tw; lib_ring⟩

def g (h : R) : Nat → R
  | 0 => K.one
  | 1 => K.one
  | j + 2 => K.mul h (g h j)

theorem g_nn (h : R) (hh : O.nn h) : ∀ j, O.nn (g K h j)
  | 0 => RatModel.nn_one' K O.toCone
  | 1 => RatModel.nn_one' K O.toCone
  | j + 2 => O.nn_mul _ _ hh (g_nn h hh j)

theorem g_lower (h : R) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one) : ∀ j, Le K O.toCone (pwr K h j) (K.mul (g K h j) (g K h j))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add K.one K.zero = K.mul K.one K.one; lib_ring⟩
  | 1 => by
    have a := h_le_one K O h hh hh2
    show Le K O.toCone (K.mul h K.one) (K.mul K.one K.one)
    rw [show K.mul h K.one = h by lib_ring, show K.mul K.one K.one = K.one by lib_ring]; exact a
  | j + 2 => by
    have a := le_mul_nn K O.toCone (K.mul h h) _ _ (O.nn_sq h) (g_lower h hh hh2 j)
    show Le K O.toCone (K.mul h (K.mul h (pwr K h j))) (K.mul (K.mul h (g K h j)) (K.mul h (g K h j)))
    rw [show K.mul h (K.mul h (pwr K h j)) = K.mul (K.mul h h) (pwr K h j) by lib_ring,
      show K.mul (K.mul h (g K h j)) (K.mul h (g K h j)) = K.mul (K.mul h h) (K.mul (g K h j) (g K h j)) by lib_ring]
    exact a

theorem g_upper (h : R) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one) :
    ∀ j, Le K O.toCone (K.mul (g K h j) (g K h j)) (K.mul (tw K) (pwr K h j))
  | 0 => ⟨K.one, RatModel.nn_one' K O.toCone, by show K.add (K.mul K.one K.one) K.one = K.mul (tw K) K.one; unfold tw; lib_ring⟩
  | 1 => ⟨K.zero, O.nn_zero, by
      show K.add (K.mul K.one K.one) K.zero = K.mul (tw K) (K.mul h K.one)
      rw [show K.mul (tw K) (K.mul h K.one) = K.mul h (tw K) by lib_ring, hh2]; lib_ring⟩
  | j + 2 => by
    have a := le_mul_nn K O.toCone (K.mul h h) _ _ (O.nn_sq h) (g_upper h hh hh2 j)
    show Le K O.toCone (K.mul (K.mul h (g K h j)) (K.mul h (g K h j))) (K.mul (tw K) (K.mul h (K.mul h (pwr K h j))))
    rw [show K.mul (K.mul h (g K h j)) (K.mul h (g K h j)) = K.mul (K.mul h h) (K.mul (g K h j) (g K h j)) by lib_ring,
      show K.mul (tw K) (K.mul h (K.mul h (pwr K h j))) = K.mul (K.mul h h) (K.mul (tw K) (pwr K h j)) by lib_ring]
    exact a

theorem sumN_const (x : R) : ∀ n, sumN K (fun _ => x) n = K.mul (castN K n) x
  | 0 => by show K.zero = K.mul K.zero x; lib_ring
  | n + 1 => by
    show K.add (sumN K (fun _ => x) n) x = K.mul (K.add K.one (castN K n)) x
    rw [sumN_const x n]; lib_ring

/-- a local cell bound from squared bounds on F and A -/
theorem cell_close (x x' y y' c P Q e : R) (hP : Le K O.toCone (K.mul (sub K x' x) (sub K x' x)) P)
    (hQ : Le K O.toCone (K.mul (sub K y' y) (sub K y' y)) Q) (he : O.nn e)
    (hM : Le K O.toCone (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) (K.mul e e)) :
    Close K (posO K O) e (sub K x' (K.mul c y')) (sub K x (K.mul c y)) := by
  have ntw : O.nn (tw K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have s := sq_diff2 K O (sub K x' x) (sub K y' y) c
  rw [show sub K (sub K x' x) (K.mul c (sub K y' y)) = sub K (sub K x' (K.mul c y')) (sub K x (K.mul c y)) by unfold sub; lib_ring] at s
  refine close_of_sq K O _ _ _ he (le_trans' K O.toCone _ _ _ s (le_trans' K O.toCone _ _ _ ?_ hM))
  exact le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ ntw hP)
    (le_mul_nn K O.toCone _ _ _ ntw (le_mul_nn K O.toCone _ _ _ (O.nn_sq c) hQ))

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include mul_inv in
theorem riemann_inst (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (F A : Nat → Nat → R) (c P Q h T' : R)
    (n : Nat → Nat) (hp : Nat → R) (hP : O.nn P) (hQ : O.nn Q) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one)
    (hpn : ∀ j, O.nn (hp j)) (hnT : ∀ j, K.mul (castN K (n j)) (hp j) = T')
    (hn2 : ∀ j, n (j + 1) = 2 * n j) (hp2 : ∀ j, K.add (hp (j + 1)) (hp (j + 1)) = hp j)
    (hF0 : ∀ j k, k < n j → Le K O.toCone (K.mul (sub K (F (j + 1) (2 * k)) (F j k)) (sub K (F (j + 1) (2 * k)) (F j k))) (K.mul P (pwr K h j)))
    (hF1 : ∀ j k, k < n j → Le K O.toCone (K.mul (sub K (F (j + 1) (2 * k + 1)) (F j k)) (sub K (F (j + 1) (2 * k + 1)) (F j k))) (K.mul P (pwr K h j)))
    (hA0 : ∀ j k, k < n j → Le K O.toCone (K.mul (sub K (A (j + 1) (2 * k + 1)) (A j (k + 1))) (sub K (A (j + 1) (2 * k + 1)) (A j (k + 1)))) (K.mul Q (pwr K h j)))
    (hA1 : ∀ j k, k < n j → Le K O.toCone (K.mul (sub K (A (j + 1) (2 * k + 1 + 1)) (A j (k + 1))) (sub K (A (j + 1) (2 * k + 1 + 1)) (A j (k + 1)))) (K.mul Q (pwr K h j))) :
    Cauchy K (posO K O) (fun j => sumN K (fun k => K.mul (K.add (hp j) (hp j)) (sub K (F j k) (K.mul c (A j (k + 1))))) (n j)) := by
  have ntw : O.nn (tw K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  -- M = 2P + 2c²Q, e_j = (M + 1)·g j
  have hM : O.nn (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) :=
    O.nn_add _ _ (O.nn_mul _ _ ntw hP) (O.nn_mul _ _ ntw (O.nn_mul _ _ (O.nn_sq c) hQ))
  have hM1 : O.nn (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) :=
    O.nn_add _ _ hM (RatModel.nn_one' K O.toCone)
  have he : ∀ j, O.nn (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j)) :=
    fun j => O.nn_mul _ _ hM1 (g_nn K O h hh j)
  -- the local bound: (2P + 2c²Q)·hʲ ≤ ((M + 1)·g j)²
  have hloc : ∀ j, Le K O.toCone
      (K.add (K.mul (tw K) (K.mul P (pwr K h j))) (K.mul (tw K) (K.mul (K.mul c c) (K.mul Q (pwr K h j)))))
      (K.mul (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j))
        (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j))) := by
    intro j
    have a := le_mul_nn K O.toCone (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) _ _ hM (g_lower K O h hh hh2 j)
    have b := sq_bound K O (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) (g K h j) hM
    rw [show K.add (K.mul (tw K) (K.mul P (pwr K h j))) (K.mul (tw K) (K.mul (K.mul c c) (K.mul Q (pwr K h j))))
        = K.mul (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) (pwr K h j) by lib_ring]
    exact le_trans' K O.toCone _ _ _ a b
  refine riemann_cauchy_sq K O inv mul_inv arch _ n hp
    (fun j => K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j))
    (fun j => K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j))
    (fun j k => sub K (F j k) (K.mul c (A j (k + 1))))
    (K.mul (K.mul (K.mul (tw K) (tw K)) (K.mul (tw K) (K.mul T' T')))
      (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one)
        (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one)))
    h (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ ntw ntw) (O.nn_mul _ _ ntw (O.nn_sq T'))) (O.nn_sq _)) hh hh2 hpn
    (fun j => rfl) (fun j => by show _ = _; rw [hn2 j, hp2 j])
    (fun j k hk => cell_close K O _ _ _ _ c _ _ _ (hF0 j k hk) (hA0 j k hk) (he j) (hloc j))
    (fun j k hk => cell_close K O _ _ _ _ c _ _ _ (hF1 j k hk) (hA1 j k hk) (he j) (hloc j)) (fun j => ?_)
  rw [sumN_const K _ (n j)]
  rw [show K.mul (castN K (n j)) (K.mul (hp j) (K.add
        (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j))
        (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j))))
      = K.mul (K.mul (castN K (n j)) (hp j)) (K.mul (tw K)
        
        (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one) (g K h j))) by unfold tw; lib_ring, hnT j]
  have u := le_mul_nn K O.toCone (K.mul (K.mul (K.mul (tw K) (tw K)) (K.mul T' T'))
      (K.mul (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one)
        (K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one))) _ _
    (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ ntw ntw) (O.nn_sq T')) (O.nn_sq _)) (g_upper K O h hh hh2 j)
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ u ⟨K.zero, O.nn_zero, ?_⟩)
  · generalize g K h j = G
    generalize K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one = M1
    lib_ring
  · generalize g K h j = G
    generalize K.add (K.add (K.mul (tw K) P) (K.mul (tw K) (K.mul (K.mul c c) Q))) K.one = M1
    lib_ring

end Gen
end RiemannInst

#print axioms RiemannInst.sq_diff2
#print axioms RiemannInst.g_lower
#print axioms RiemannInst.g_upper
#print axioms RiemannInst.cell_close
#print axioms RiemannInst.riemann_inst
