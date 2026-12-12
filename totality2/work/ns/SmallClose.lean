/-
  ns/SmallClose.lean — T37 goal G795-C2s/C3 (small data): closeness of two runs on [0, nh] when the run whose H² norm
  enters the rate (Z₂, A₂) has small data, over an ordered field. small_h2 (H2Small) bounds its H² time sum by the
  data, and that bound is the EA of the window closeness gron_window (RateSum):
    xs_shift     Σ_{t<n+1} x_t = x₀ + Σ_{t<n} x_{t+1}
    xs_le_shift  x ≥ 0  ⇒  Σ_{t<n} x_t ≤ x₀ + Σ_{t<n} x_{t+1}
    xs_scale     Σ (h·k)·y_t = k·Σ h·y_t
    small_ea     2c·Q₂(0) ≤ ν³  ⇒  Σ_{t<n} hA₂(t) ≤ hA₂(0) + iν²·(νZ₂(0) + Q₂(0))   (every n)
    small_close  with EZ from the energy inequality:  Q_n·(1 − c') ≤ Q_0 + n·h·Sb,
                 c' = iν(p·EZ + q·(hA₂(0) + iν²(νZ₂(0) + Q₂(0)))), whenever 1 − c' ≥ 0
  Lean 4 core plus ns/RateSum, ns/H2Small.
-/
import ns.RateSum
import ns.H2Small

namespace SmallClose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron GoodSum
  RateSum H2Small

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem xs_shift (x : Nat → R) : ∀ n, xs K x (n + 1) = K.add (x 0) (xs K (fun t => x (t + 1)) n)
  | 0 => by
    show K.add (x 0) K.zero = K.add (x 0) K.zero
    rfl
  | n + 1 => by
    show K.add (x (n + 1)) (xs K x (n + 1)) = K.add (x 0) (K.add (x (n + 1)) (xs K (fun t => x (t + 1)) n))
    rw [xs_shift x n]
    generalize x (n + 1) = a
    generalize x 0 = b
    generalize xs K (fun t => x (t + 1)) n = s
    lib_ring

theorem xs_le_shift (x : Nat → R) (hx : ∀ t, O.nn (x t)) (n : Nat) :
    Le K O.toCone (xs K x n) (K.add (x 0) (xs K (fun t => x (t + 1)) n)) := by
  rw [← xs_shift K x n]
  refine ⟨x n, hx n, ?_⟩
  show K.add (xs K x n) (x n) = K.add (x n) (xs K x n)
  generalize xs K x n = s
  generalize x n = a
  lib_ring

theorem xs_scale (h k : R) (y : Nat → R) : ∀ n,
    xs K (fun t => K.mul (K.mul h k) (y t)) n = K.mul k (xs K (fun t => K.mul h (y t)) n)
  | 0 => by
    show K.zero = K.mul k K.zero
    lib_ring
  | n + 1 => by
    show K.add (K.mul (K.mul h k) (y n)) (xs K (fun t => K.mul (K.mul h k) (y t)) n)
      = K.mul k (K.add (K.mul h (y n)) (xs K (fun t => K.mul h (y t)) n))
    rw [xs_scale h k y n]
    generalize xs K (fun t => K.mul h (y t)) n = s
    generalize y n = a
    lib_ring

/-- The H² time sum of a small-data run, bounded by its data. -/
theorem small_ea (ν iν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : K.mul ν iν = K.one)
    (hiν : O.nn iν) (hh : O.nn h) (hc : O.nn c) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small2 : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) (n : Nat) :
    Le K O.toCone (xs K (fun t => K.mul h (A t)) n)
      (K.add (K.mul h (A 0)) (K.mul (K.mul iν iν) (K.add (K.mul ν (Z 0)) (Q K ν h Z A 0)))) := by
  have sm := small_h2 K O ν h c Z A hν hν0 hh hc hZ hA step small2 n
  have hΦ : O.nn (K.add (K.mul ν (Z n)) (Q K ν h Z A n)) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ n))
      (O.nn_add _ _ (O.nn_mul _ _ hν (hZ n)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA n)))
  -- drop the nonnegative Φ_n
  have s1 : Le K O.toCone (xs K (fun t => K.mul (K.mul h (K.mul ν ν)) (A (t + 1))) n)
      (K.add (K.mul ν (Z 0)) (Q K ν h Z A 0)) := by
    refine le_trans' K O.toCone _ _ _ ⟨K.add (K.mul ν (Z n)) (Q K ν h Z A n), hΦ, ?_⟩ sm
    generalize K.add (K.mul ν (Z n)) (Q K ν h Z A n) = P
    generalize xs K (fun t => K.mul (K.mul h (K.mul ν ν)) (A (t + 1))) n = S
    lib_ring
  rw [xs_scale K h (K.mul ν ν) (fun t => A (t + 1)) n] at s1
  -- divide by ν²
  have s2 := le_mul_nn K O.toCone (K.mul iν iν) _ _ (O.nn_mul _ _ hiν hiν) s1
  have e : ∀ S : R, K.mul (K.mul iν iν) (K.mul (K.mul ν ν) S) = S := by
    intro S
    have e1 : K.mul (K.mul iν iν) (K.mul (K.mul ν ν) S) = K.mul (K.mul (K.mul ν iν) (K.mul ν iν)) S := by lib_ring
    rw [e1, hνi]
    lib_ring
  rw [e] at s2
  have hx : ∀ t, O.nn (K.mul h (A t)) := fun t => O.nn_mul _ _ hh (hA t)
  exact le_trans' K O.toCone _ _ _ (xs_le_shift K O (fun t => K.mul h (A t)) hx n)
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) s2)

/-- **Small-data closeness on [0, nh]**: the window bound of RateSum with EA supplied by the data of the reference run. -/
theorem small_close (ν iν h Sb p q c EZ : R) (Z A Z₂ A₂ β S : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero)
    (hνi : K.mul ν iν = K.one) (hiν : O.nn iν) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hZ₂ : ∀ t, O.nn (Z₂ t)) (hA₂ : ∀ t, O.nn (A₂ t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hS : ∀ t, Le K O.toCone (S t) Sb) (hSb : O.nn Sb)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (K.add (K.mul p (Z₂ t)) (K.mul q (A₂ t))) (Z t))
        (K.mul (β t) (A t))))) (K.mul h (S t))))
    (step₂ : ∀ t, Le K O.toCone (Q K ν h Z₂ A₂ (t + 1))
      (K.add (K.mul ν (Z₂ t)) (K.mul (K.mul h c) (K.mul (A₂ t) (Z₂ t)))))
    (small2 : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z₂ A₂ 0)) (K.mul ν (K.mul ν ν)))
    (n : Nat) (hEZ : Le K O.toCone (xs K (fun t => K.mul h (Z₂ t)) n) EZ)
    (hc' : O.nn (K.add K.one (K.neg (K.mul iν (K.add (K.mul p EZ) (K.mul q
      (K.add (K.mul h (A₂ 0)) (K.mul (K.mul iν iν) (K.add (K.mul ν (Z₂ 0)) (Q K ν h Z₂ A₂ 0)))))))))) :
    Le K O.toCone (K.mul (Q K ν h Z A n) (K.add K.one (K.neg (K.mul iν (K.add (K.mul p EZ) (K.mul q
      (K.add (K.mul h (A₂ 0)) (K.mul (K.mul iν iν) (K.add (K.mul ν (Z₂ 0)) (Q K ν h Z₂ A₂ 0))))))))))
      (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb))) :=
  gron_window K O ν iν h Sb p q EZ _ Z A Z₂ A₂ β S hν hν0 hνi hiν hh hp hq hZ hA hZ₂ hA₂ hβ hS hSb step n hEZ
    (small_ea K O ν iν h c Z₂ A₂ hν hν0 hνi hiν hh hc hZ₂ hA₂ step₂ small2 n) hc'

end Gen
end SmallClose

#print axioms SmallClose.xs_shift
#print axioms SmallClose.xs_le_shift
#print axioms SmallClose.xs_scale
#print axioms SmallClose.small_ea
#print axioms SmallClose.small_close
