/-
  ns/GoodSum.lean — T37 goal G795-C1c (piece 1): the product of the Gronwall factors through their sum, without the
  exponential, over an ordered field. For x_t ≥ 0, S_n = Σ_{t<n} x_t and G_n = Π_{t<n}(1 + x_t):
    prod_sum   G_n·(1 − S_n) ≤ 1
  and with x_t = hα_t/ν (ν·iν = 1) in GoodGron.gron_var:
    gron_sum   if 1 − S_n ≥ 0:  Q_n·(1 − S_n) ≤ Q_0 + n·h·Sb
  So the enstrophy difference of two runs stays ≤ 2(Q_0 + nhSb) as long as Σ_{t<n} hα_t/ν ≤ 1/2: the time window is
  cut where the summed rate (energy + CNPalin on good steps, bad_step_palin on bad steps) reaches 1/2.
  Lean 4 core plus ns/GoodGron.
-/
import ns.GoodGron

namespace GoodSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- S_n = Σ_{t<n} x_t -/
def xs (x : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (x n) (xs x n)

/-- the factor 1 + x_t -/
def g1 (x : Nat → R) (t : Nat) : R := K.add K.one (x t)

theorem xs_nn (x : Nat → R) (hx : ∀ t, O.nn (x t)) : ∀ n, O.nn (xs K x n)
  | 0 => O.nn_zero
  | n + 1 => O.nn_add _ _ (hx n) (xs_nn x hx n)

theorem cast_nn : ∀ n, O.nn (castN K n)
  | 0 => O.nn_zero
  | n + 1 => O.nn_add _ _ (RatModel.nn_one' K O.toCone) (cast_nn n)

theorem one_le_g1 (x : Nat → R) (hx : ∀ t, O.nn (x t)) (t : Nat) : Le K O.toCone K.one (g1 K x t) :=
  ⟨x t, hx t, rfl⟩

/-- **Π(1 + x_t)·(1 − Σx_t) ≤ 1.** -/
theorem prod_sum (x : Nat → R) (hx : ∀ t, O.nn (x t)) :
    ∀ n, Le K O.toCone (K.mul (gprod K (g1 K x) n) (K.add K.one (K.neg (xs K x n)))) K.one
  | 0 => ⟨K.zero, O.nn_zero, by
      show K.add (K.mul K.one (K.add K.one (K.neg K.zero))) K.zero = K.one
      lib_ring⟩
  | n + 1 => by
    have ih := prod_sum x hx n
    have hP : O.nn (gprod K (g1 K x) n) :=
      TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (one_le_gprod K O (g1 K x) (one_le_g1 K O x hx) n)
    have hS := xs_nn K O x hx n
    refine le_trans' K O.toCone _ _ _ ⟨K.add (K.mul (x n) (K.mul (gprod K (g1 K x) n) (xs K x n)))
      (K.mul (K.mul (x n) (x n)) (gprod K (g1 K x) n)),
      O.nn_add _ _ (O.nn_mul _ _ (hx n) (O.nn_mul _ _ hP hS)) (O.nn_mul _ _ (O.nn_sq _) hP), ?_⟩ ih
    show K.add (K.mul (K.mul (K.add K.one (x n)) (gprod K (g1 K x) n)) (K.add K.one (K.neg (K.add (x n) (xs K x n)))))
        (K.add (K.mul (x n) (K.mul (gprod K (g1 K x) n) (xs K x n))) (K.mul (K.mul (x n) (x n)) (gprod K (g1 K x) n)))
      = K.mul (gprod K (g1 K x) n) (K.add K.one (K.neg (xs K x n)))
    generalize gprod K (g1 K x) n = P
    generalize xs K x n = S
    generalize x n = q
    lib_ring

/-- **Gronwall through the summed rate.** -/
theorem gron_sum (ν iν h Sb : R) (Z A α β S : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : K.mul ν iν = K.one)
    (hiν : O.nn iν) (hh : O.nn h)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hα : ∀ t, O.nn (α t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hS : ∀ t, Le K O.toCone (S t) Sb) (hSb : O.nn Sb)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t))))
    (n : Nat) (h1 : O.nn (K.add K.one (K.neg (xs K (fun t => K.mul (K.mul h (α t)) iν) n)))) :
    Le K O.toCone (K.mul (Q K ν h Z A n) (K.add K.one (K.neg (xs K (fun t => K.mul (K.mul h (α t)) iν) n))))
      (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb))) := by
  have hx : ∀ t, O.nn (K.mul (K.mul h (α t)) iν) := fun t => O.nn_mul _ _ (O.nn_mul _ _ hh (hα t)) hiν
  have hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (α t)))
      (K.mul ν (g1 K (fun t => K.mul (K.mul h (α t)) iν) t)) := by
    intro t
    refine ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add ν (K.mul h (α t))) K.zero = K.mul ν (K.add K.one (K.mul (K.mul h (α t)) iν))
    have e : K.mul ν (K.add K.one (K.mul (K.mul h (α t)) iν)) = K.add ν (K.mul (K.mul ν iν) (K.mul h (α t))) := by
      generalize α t = a
      lib_ring
    rw [e, hνi]
    generalize α t = a
    lib_ring
  have g := gron_var K O ν h Sb (g1 K (fun t => K.mul (K.mul h (α t)) iν)) Z A α β S hν hν0 hh hZ hA hα hβ
    (one_le_g1 K O _ hx) hαg hS hSb step n
  have hQ0 : O.nn (Q K ν h Z A 0) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ 0)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA 0))
  have hC : O.nn (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb))) :=
    O.nn_add _ _ hQ0 (O.nn_mul _ _ (cast_nn K O n) (O.nn_mul _ _ hh hSb))
  have a := ForceSob.le_mul_right' K O.toCone g h1
  have b := le_mul_nn K O.toCone _ _ _ hC (prod_sum K O _ hx n)
  refine le_trans' K O.toCone _ _ _ a (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ b ⟨K.zero, O.nn_zero, ?_⟩))
  · generalize gprod K (g1 K (fun t => K.mul (K.mul h (α t)) iν)) n = P
    generalize xs K (fun t => K.mul (K.mul h (α t)) iν) n = T
    generalize K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb)) = C
    lib_ring
  · generalize K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb)) = C
    lib_ring

end Gen
end GoodSum

#print axioms GoodSum.xs_nn
#print axioms GoodSum.cast_nn
#print axioms GoodSum.one_le_g1
#print axioms GoodSum.prod_sum
#print axioms GoodSum.gron_sum
