/-
  ns/RealSqrtRate.lean — T37 cycle 1890 (goal G860d2c, rate √(1/2)): a squared linear rate still gives a Cauchy
  sequence. The step-size estimate (StepUniformS) bounds squared distances by O(k_j) = O(2^{−j}), so coefficient
  differences per level are O(2^{−j/2}) — irrational ratio. Grouping levels in pairs avoids square roots:
    sq_bound     D·h^{2i} ≤ ((D + 1)·hⁱ)²   (D ≥ 0)
    pwr_le_one   0 ≤ h, 2h = 1  ⇒  hᵏ ≤ 1;   pwr_anti  h^{N+k} ≤ hᴺ
    parity       every m is i + i or i + i + 1;  half_ge   N + N ≤ m = i + i (+1)  ⇒  N ≤ i
    cauchy_sq    (s_{j+1} − s_j)² ≤ D·hʲ for all j (2h = 1, Archimedean)  ⇒  s is Cauchy
  (even subsequence t_i = s_{2i} has the linear rate 2(D + 1)hⁱ → RealLinear.close_geo; odd terms are within
  (D + 1)hⁱ of the even ones).
  Lean 4 core plus ns/RealLinear.
-/
import ns.RealLinear

namespace RealSqrtRate
open DetChain NSChain DyadicSmallGlobal LibRing LibCS LibGron LibCauchy RealBridge RealArch EnstGronwall DyadicLarge
  RiemannStep RealLinear

theorem parity : ∀ m : Nat, ∃ i, m = i + i ∨ m = i + i + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | m + 1 => by
    cases parity m with
    | intro i h =>
      cases h with
      | inl h => exact ⟨i, Or.inr (by rw [h])⟩
      | inr h => exact ⟨i + 1, Or.inl (by rw [h]; exact congrArg Nat.succ (Nat.succ_add i i).symm)⟩

theorem half_ge (N m i : Nat) (hm : N + N ≤ m) (h : m = i + i ∨ m = i + i + 1) : N ≤ i := by
  cases Nat.lt_or_ge i N with
  | inr g => exact g
  | inl l =>
    exfalso
    have a : (i + 1) + (i + 1) ≤ N + N := Nat.add_le_add l l
    have e : (i + 1) + (i + 1) = i + i + 1 + 1 := congrArg Nat.succ (Nat.succ_add i i)
    have hm' : m ≤ i + i + 1 := by
      cases h with
      | inl h => rw [h]; exact Nat.le_succ _
      | inr h => rw [h]; exact Nat.le_refl _
    rw [e] at a
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hm' (Nat.lt_succ_self _)) (Nat.le_trans a hm))

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sq_bound (D x : R) (hD : O.nn D) :
    Le K O.toCone (K.mul D (K.mul x x)) (K.mul (K.mul (K.add D K.one) x) (K.mul (K.add D K.one) x)) :=
  ⟨K.mul (K.add (K.mul D D) (K.add D K.one)) (K.mul x x),
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_sq D) (O.nn_add _ _ hD (RatModel.nn_one' K O.toCone))) (O.nn_sq x), by lib_ring⟩

theorem h_le_one (h : R) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one) : Le K O.toCone h K.one :=
  ⟨h, hh, by rw [← hh2]; unfold tw; lib_ring⟩

theorem pwr_le_one (h : R) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one) : ∀ k, Le K O.toCone (pwr K h k) K.one
  | 0 => le_refl' K O.toCone _
  | k + 1 => by
    have a := le_mul_nn K O.toCone h _ _ hh (pwr_le_one h hh hh2 k)
    rw [show K.mul h K.one = h by lib_ring] at a
    exact le_trans' K O.toCone _ _ _ a (h_le_one K O h hh hh2)

theorem pwr_anti (h : R) (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one) (N k : Nat) :
    Le K O.toCone (pwr K h (N + k)) (pwr K h N) := by
  rw [pwr_add' K h N k]
  have a := le_mul_nn K O.toCone (pwr K h N) _ _ (pwr_nn K O h hh N) (pwr_le_one K O h hh hh2 k)
  rw [show K.mul (pwr K h N) K.one = pwr K h N by lib_ring] at a
  exact a

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include mul_inv in
theorem cauchy_sq (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n)) (s : Nat → R) (D h : R) (hD : O.nn D)
    (hh : O.nn h) (hh2 : K.mul h (tw K) = K.one)
    (hs : ∀ j, Le K O.toCone (K.mul (sub K (s (j + 1)) (s j)) (sub K (s (j + 1)) (s j))) (K.mul D (pwr K h j))) :
    Cauchy K (posO K O) s := by
  have hq : O.nn (K.add D K.one) := O.nn_add _ _ hD (RatModel.nn_one' K O.toCone)
  have ntw : O.nn (tw K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  -- odd step: |s_{2i+1} − s_{2i}| ≤ q hⁱ;  even step: |s_{2i+2} − s_{2i+1}| ≤ q hⁱ
  have c1 : ∀ i, Close K (posO K O) (K.mul (K.add D K.one) (pwr K h i)) (s (i + i + 1)) (s (i + i)) := by
    intro i
    refine close_of_sq K O _ _ _ (O.nn_mul _ _ hq (pwr_nn K O h hh i)) (le_trans' K O.toCone _ _ _ (hs (i + i)) ?_)
    rw [pwr_add' K h i i]; exact sq_bound K O D (pwr K h i) hD
  have c2 : ∀ i, Close K (posO K O) (K.mul (K.add D K.one) (pwr K h i)) (s (i + i + 1 + 1)) (s (i + i + 1)) := by
    intro i
    refine close_of_sq K O _ _ _ (O.nn_mul _ _ hq (pwr_nn K O h hh i)) (le_trans' K O.toCone _ _ _ (hs (i + i + 1)) ?_)
    refine le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone D _ _ hD (pwr_anti K O h hh hh2 (i + i) 1)) ?_
    rw [pwr_add' K h i i]; exact sq_bound K O D (pwr K h i) hD
  -- the even subsequence t_i = s_{2i} has the linear rate (tw·q)·hⁱ
  have ct : ∀ i, Close K (posO K O) (K.mul (K.mul (tw K) (K.add D K.one)) (pwr K h i)) (s ((i + 1) + (i + 1))) (s (i + i)) := by
    intro i
    have c := close_tri K (posO K O) (c2 i) (c1 i)
    rw [show (i + 1) + (i + 1) = i + i + 1 + 1 from congrArg Nat.succ (Nat.succ_add i i)]
    rw [show K.add (K.mul (K.add D K.one) (pwr K h i)) (K.mul (K.add D K.one) (pwr K h i))
        = K.mul (K.mul (tw K) (K.add D K.one)) (pwr K h i) by unfold tw; lib_ring] at c
    exact c
  have geo := fun N J => close_geo K O (fun i => s (i + i)) (K.mul (tw K) (K.add D K.one)) h
    (O.nn_mul _ _ ntw hq) hh hh2 ct N J
  -- choose N with Kc·hᴺ ≤ e, Kc = (q + tw·(tw·q)) + (tw·(tw·q) + q)
  intro e he
  have hen : O.nn e := he.1
  have hy := mul_inv e he.2
  cases arch (K.mul (K.mul (tw K) (K.add (K.add D K.one) (K.mul (tw K) (K.mul (tw K) (K.add D K.one))))) (inv e)) with
  | intro N hN =>
    have h1 := le_trans' K O.toCone _ _ _ hN (cast_le_pow K O N).2
    have m1 := le_mul_nn K O.toCone (K.mul e (pwr K h N)) _ _ (O.nn_mul _ _ hen (pwr_nn K O h hh N)) h1
    have e2 : K.mul (K.mul e (pwr K h N)) (pwr K (tw K) N) = K.mul e (pwr K (K.mul h (tw K)) N) := by
      rw [← pwr_mul2 K h (tw K) N]; lib_ring
    rw [e2, hh2, pwr_one', show K.mul e K.one = e by lib_ring,
      show K.mul (K.mul e (pwr K h N)) (K.mul (K.mul (tw K) (K.add (K.add D K.one) (K.mul (tw K) (K.mul (tw K) (K.add D K.one))))) (inv e))
        = K.mul (K.mul (K.mul (tw K) (K.add (K.add D K.one) (K.mul (tw K) (K.mul (tw K) (K.add D K.one))))) (pwr K h N)) (K.mul e (inv e)) by lib_ring,
      hy, show K.mul (K.mul (K.mul (tw K) (K.add (K.add D K.one) (K.mul (tw K) (K.mul (tw K) (K.add D K.one))))) (pwr K h N)) K.one
        = K.mul (K.mul (tw K) (K.add (K.add D K.one) (K.mul (tw K) (K.mul (tw K) (K.add D K.one))))) (pwr K h N) by lib_ring] at m1
    -- every index m ≥ N + N is within q·hᴺ + tw·(tw·q)·hᴺ of s_{2N}
    have near : ∀ m, N + N ≤ m → Close K (posO K O)
        (K.add (K.mul (K.add D K.one) (pwr K h N)) (K.mul (tw K) (K.mul (K.mul (tw K) (K.add D K.one)) (pwr K h N)))) (s m) (s (N + N)) := by
      intro m hm
      cases parity m with
      | intro i hi =>
        have hNi := half_ge N m i hm hi
        cases le_dest' hNi with
        | intro J hJ =>
          have g := geo N J
          rw [hJ] at g
          have g' : Close K (posO K O) (K.mul (tw K) (K.mul (K.mul (tw K) (K.add D K.one)) (pwr K h N))) (s (i + i)) (s (N + N)) := g
          have qa : Le K O.toCone (K.mul (K.add D K.one) (pwr K h i)) (K.mul (K.add D K.one) (pwr K h N)) := by
            rw [← hJ]; exact le_mul_nn K O.toCone _ _ _ hq (pwr_anti K O h hh hh2 N J)
          cases hi with
          | inl e0 =>
            rw [e0]
            exact close_mono K (posO K O) g' (le_of_Le K O ⟨K.mul (K.add D K.one) (pwr K h N),
              O.nn_mul _ _ hq (pwr_nn K O h hh N), by lib_ring⟩)
          | inr e1 =>
            rw [e1]
            have c := close_tri K (posO K O) (close_mono K (posO K O) (c1 i) (le_of_Le K O qa)) g'
            exact c
    refine ⟨N + N, fun m n hm hn => ?_⟩
    have c := close_tri K (posO K O) (near m hm) (close_symm K (posO K O) (near n hn))
    refine close_mono K (posO K O) c (le_of_Le K O (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m1))
    unfold tw; lib_ring

end Gen
end RealSqrtRate

#print axioms RealSqrtRate.parity
#print axioms RealSqrtRate.half_ge
#print axioms RealSqrtRate.sq_bound
#print axioms RealSqrtRate.pwr_anti
#print axioms RealSqrtRate.cauchy_sq
