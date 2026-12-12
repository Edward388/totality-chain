/-
  ym/GaussMom — T45, G56e-4b5 [T1] (R2a-7): block bounds for Gaussian sums.
      sum_shift   Σ_{i<k+L} f = Σ_{i<k} f + Σ_{i<L} f(k+i)
      block       f(L·j + r) ≤ B_j  (r < L)  ⇒  Σ_{i<L·n} f(i) ≤ Σ_{j<n} L·B_j
      gauss_le    0 ≤ q ≤ 1  ⇒  q^{(Lj+r)²} ≤ (q^{L²})^j
      gauss_le2   0 ≤ q ≤ 1  ⇒  q^{(Lj+r)²} ≤ (q^{L²})^{j²}
      bern_up     (1 + N·x)(1 − x)^N ≤ 1
      gmom        Σ_{i<Ln} i^a q^{i²} ≤ Σ_{j<n} L·(Lj + L)^a·(q^{L²})^{j²}
  With q^{L²} ≤ 1/2 (Bernoulli, L²(1 − q) ≥ 1) the Gaussian weight of block j is at most 2^{−j}, so
  Σ_i i^m q^{i²} ≤ L^{m+1}·Σ_j (j+1)^m 2^{−j}.  Lean 4 core only, no axioms.
-/
import ym.ConeBound
import ym.GKS
import ym.N0CellC
import ym.QBinom
import ym.SU2CharExp
import ym.AreaLower
import ym.ConeGap

namespace GaussMom

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_shift (f : Nat → R) (k : Nat) : ∀ L, sumN K f (k + L) = K.add (sumN K f k) (sumN K (fun i => f (k + i)) L)
  | 0 => by
    show sumN K f k = K.add (sumN K f k) K.zero
    lib_ring
  | L + 1 => by
    show K.add (sumN K f (k + L)) (f (k + L)) = K.add (sumN K f k) (K.add (sumN K (fun i => f (k + i)) L) (f (k + L)))
    rw [sum_shift f k L]
    lib_ring

theorem sum_le_lt (f g : Nat → R) : ∀ n, (∀ i, i < n → O.le (f i) (g i)) → O.le (sumN K f n) (sumN K g n)
  | 0, _ => O.le_refl _
  | n + 1, h => O.add_le_add _ _ _ _ (sum_le_lt f g n (fun i hi => h i (Nat.lt.step hi))) (h n (Nat.lt_succ_self n))

theorem block (f B : Nat → R) (L : Nat) (hf : ∀ j r, r < L → O.le (f (L * j + r)) (B j)) :
    ∀ n, O.le (sumN K f (L * n)) (sumN K (fun j => K.mul (cN K L) (B j)) n)
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le (sumN K f (L * n + L)) (K.add (sumN K (fun j => K.mul (cN K L) (B j)) n) (K.mul (cN K L) (B n)))
    rw [sum_shift K f (L * n) L, ← N0CellC.sumN_const K (B n) L]
    exact O.add_le_add _ _ _ _ (block f B L hf n) (sum_le_lt K O _ _ L (fun r hr => hf n r hr))

theorem pw_pow (q : R) (a : Nat) : ∀ j, pwR K q (a * j) = pwR K (pwR K q a) j
  | 0 => rfl
  | j + 1 => by
    show pwR K q (a * j + a) = K.mul (pwR K (pwR K q a) j) (pwR K q a)
    rw [GKS.pwR_add, pw_pow q a j]

theorem sq_ge (L j r : Nat) : L * L * j ≤ (L * j + r) * (L * j + r) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ k => exact Nat.le.intro (k := L * L * (k + 1) * k + 2 * (L * (k + 1)) * r + r * r) (by lib_nat)

theorem gauss_le (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (L j r : Nat) :
    O.le (pwR K q ((L * j + r) * (L * j + r))) (pwR K (pwR K q (L * L)) j) := by
  rw [← pw_pow K q (L * L) j]
  exact ConeBound.pw_anti K O h1 q hq0 hq1 _ _ (sq_ge L j r)

theorem sq_ge2 (L j r : Nat) : L * L * (j * j) ≤ (L * j + r) * (L * j + r) :=
  Nat.le.intro (k := 2 * (L * j) * r + r * r) (by lib_nat)

/-- the Gaussian block bound: q^{(Lj+r)²} ≤ (q^{L²})^{j²} -/
theorem gauss_le2 (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (L j r : Nat) :
    O.le (pwR K q ((L * j + r) * (L * j + r))) (pwR K (pwR K q (L * L)) (j * j)) := by
  rw [← pw_pow K q (L * L) (j * j)]
  exact ConeBound.pw_anti K O h1 q hq0 hq1 _ _ (sq_ge2 L j r)

theorem le_eq (a b : R) (h : a = b) : O.le a b := by rw [h]; exact O.le_refl _

theorem mul_le2 (a b c d : R) (ha : O.le K.zero a) (hc : O.le K.zero c) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := by
  have hb : O.le K.zero b := O.le_trans _ _ _ ha hab
  have m1 := O.mul_le_mul_right _ _ _ hab hc
  have m2 := O.mul_le_mul_right _ _ _ hcd hb
  rw [K.mul_comm d b, K.mul_comm c b] at m2
  exact O.le_trans _ _ _ m1 m2

theorem pw_le (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) :
    ∀ n, O.le (pwR K a n) (pwR K b n)
  | 0 => O.le_refl _
  | n + 1 => mul_le2 K O _ _ _ _ (AreaLower.pw_nn K O a ha h1 n) ha (pw_le h1 a b ha hab n) hab

theorem cN_mono (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) : O.le (cN K a) (cN K b) := by
  obtain ⟨c, e⟩ := Nat.le.dest h
  rw [← e, cN_add K a c]
  have := O.add_le_add _ _ _ _ (O.le_refl (cN K a)) (SU2CharExp.cN_nn K O h1 c)
  rw [DetChain.add_zero'] at this
  exact this

/-- Gaussian moment by blocks of length L:
    Σ_{i<Ln} i^a q^{i²} ≤ Σ_{j<n} L·(Lj + L)^a·(q^{L²})^{j²} -/
theorem gmom (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (L a n : Nat) :
    O.le (sumN K (fun i => K.mul (pwR K (cN K i) a) (pwR K q (i * i))) (L * n))
      (sumN K (fun j => K.mul (cN K L) (K.mul (pwR K (cN K (L * j + L)) a) (pwR K (pwR K q (L * L)) (j * j)))) n) :=
  block K O _ (fun j => K.mul (pwR K (cN K (L * j + L)) a) (pwR K (pwR K q (L * L)) (j * j))) L
    (fun j r hr => mul_le2 K O _ _ _ _ (AreaLower.pw_nn K O _ (SU2CharExp.cN_nn K O h1 _) h1 a)
      (AreaLower.pw_nn K O q hq0 h1 _)
      (pw_le K O h1 _ _ (SU2CharExp.cN_nn K O h1 _) (cN_mono K O h1 _ _ (Nat.add_le_add_left (Nat.le_of_lt hr) _)) a)
      (gauss_le2 K O h1 q hq0 hq1 L j r)) n

/-- Bernoulli from above: (1 + N·x)·(1 − x)^N ≤ 1 for 0 ≤ x ≤ 1 -/
theorem bern_up (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : ∀ N,
    O.le (K.mul (K.add K.one (K.mul (cN K N) x)) (pwR K (K.add K.one (K.neg x)) N)) K.one
  | 0 => by
    have c0 : cN K 0 = K.zero := by unfold cN; lib_ring
    rw [c0]
    exact le_eq K O _ _ (by show K.mul (K.add K.one (K.mul K.zero x)) K.one = K.one; lib_ring)
  | N + 1 => by
    have ih := bern_up h1 x hx0 hx1 N
    have hq0 : O.le K.zero (K.add K.one (K.neg x)) := by
      have t := O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg x))
      have e1 : K.add x (K.neg x) = K.zero := by lib_ring
      rw [e1] at t
      exact t
    have hq1 : O.le (K.add K.one (K.neg x)) K.one := by
      have t := O.add_le_add _ _ _ _ (O.le_refl K.one) (ConeGap.neg_le K O _ _ hx0)
      have e1 : K.add K.one (K.neg K.zero) = K.one := by lib_ring
      rw [e1] at t
      exact t
    have hP0 := AreaLower.pw_nn K O _ hq0 h1 N
    have hP1 : O.le (pwR K (K.add K.one (K.neg x)) N) K.one :=
      ConeBound.pw_anti K O h1 _ hq0 hq1 N 0 (Nat.zero_le N)
    have c1 : cN K (N + 1) = K.add (cN K N) K.one := by rw [cN_add K N 1]; unfold cN; lib_ring
    rw [c1]
    generalize cN K N = c at ih ⊢
    show O.le (K.mul (K.add K.one (K.mul (K.add c K.one) x))
      (K.mul (pwR K (K.add K.one (K.neg x)) N) (K.add K.one (K.neg x)))) K.one
    generalize pwR K (K.add K.one (K.neg x)) N = P at ih hP0 hP1 ⊢
    have a1 := O.mul_le_mul_right _ _ _ hP1 hx0
    have s := O.add_le_add _ _ _ _ ih a1
    have t := O.mul_le_mul_right _ _ _ s hq0
    have xx := O.mul_nonneg _ _ hx0 hx0
    have u := O.add_le_add _ _ _ _ (O.le_refl K.one) (ConeGap.neg_le K O _ _ xx)
    exact O.le_trans _ _ _ (le_eq K O _ _ (by lib_ring))
      (O.le_trans _ _ _ t (O.le_trans _ _ _ (le_eq K O _ _ (by lib_ring))
        (O.le_trans _ _ _ u (le_eq K O _ _ (by lib_ring)))))

end GaussMom

#print axioms GaussMom.sum_shift
#print axioms GaussMom.sum_le_lt
#print axioms GaussMom.block
#print axioms GaussMom.pw_pow
#print axioms GaussMom.sq_ge
#print axioms GaussMom.gauss_le
#print axioms GaussMom.sq_ge2
#print axioms GaussMom.gauss_le2
#print axioms GaussMom.mul_le2
#print axioms GaussMom.pw_le
#print axioms GaussMom.cN_mono
#print axioms GaussMom.gmom
#print axioms GaussMom.bern_up
