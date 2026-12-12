/-
  ns/GronSum — G795-C3 (conditional closeness): Grönwall with a time-dependent factor and a summed source.
  ns/GoodGron.gron_var bounds the source by a uniform S_b, which gives n·h·S_b. Here the source enters only through
  its time sum:
      x_{n+1} ≤ g_n x_n + s_n (g ≥ 1, s ≥ 0)  ⇒  x_n ≤ Π_{t<n} g_t · (x_0 + Σ_{t<n} s_t),
  so the truncation defect, whose time sum is at most a constant times the time-integrated tail (ns/TailTime:
  ≤ S_A/4^J), contributes a term that vanishes as the cutoff grows, once Σ h·A′ ≤ S_A (the open bound of G795-C2).
    rec_src     the recursion above
    gron_src    gron_var with Σ_{t<n} h·S_t in place of n·h·S_b
  Lean 4 core plus ns/GoodGron.
-/
import ns.GoodGron

namespace GronSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem rec_src (g s x : Nat → R) (hg : ∀ t, Le K O.toCone K.one (g t)) (hs : ∀ t, O.nn (s t))
    (step : ∀ n, Le K O.toCone (x (n + 1)) (K.add (K.mul (g n) (x n)) (s n))) :
    ∀ n, Le K O.toCone (x n) (K.mul (gprod K g n) (K.add (x 0) (sumN K s n)))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (x 0) K.zero = K.mul K.one (K.add (x 0) K.zero); lib_ring⟩
  | n + 1 => by
    have ih := rec_src g s x hg hs step n
    have hgn : O.nn (g n) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (hg n)
    have a := le_mul_nn K O.toCone (g n) _ _ hgn ih
    have p1 := one_le_gprod K O g hg (n + 1)
    have b := ForceSob.le_mul_right' K O.toCone p1 (hs n)
    have c := le_add' K O.toCone _ _ _ _ a b
    have c' := le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, (by lib_ring :
      K.add (K.add (K.mul (g n) (x n)) (s n)) K.zero = K.add (K.mul (g n) (x n)) (K.mul K.one (s n)))⟩ c
    refine le_trans' K O.toCone _ _ _ (step n) (le_trans' K O.toCone _ _ _ c' ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add (K.mul (g n) (K.mul (gprod K g n) (K.add (x 0) (sumN K s n))))
        (K.mul (K.mul (g n) (gprod K g n)) (s n))) K.zero
      = K.mul (K.mul (g n) (gprod K g n)) (K.add (x 0) (K.add (sumN K s n) (s n)))
    generalize gprod K g n = P
    generalize sumN K s n = c
    generalize g n = q
    generalize s n = r
    lib_ring

/-- **Grönwall with a summed source** for the enstrophy difference. -/
theorem gron_src (ν h : R) (g Z A α β S : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hα : ∀ t, O.nn (α t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hg : ∀ t, Le K O.toCone K.one (g t)) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (α t))) (K.mul ν (g t)))
    (hS : ∀ t, O.nn (S t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    ∀ n, Le K O.toCone (Q K ν h Z A n)
      (K.mul (gprod K g n) (K.add (Q K ν h Z A 0) (sumN K (fun t => K.mul h (S t)) n))) := by
  have hQ : ∀ t, O.nn (Q K ν h Z A t) := fun t =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t))
  apply rec_src K O g (fun t => K.mul h (S t)) (Q K ν h Z A) hg (fun t => O.nn_mul _ _ hh (hS t))
  intro t
  have o := one_step_src K O ν h Z A α β S hν hh hA hα hβ step t
  have c1 := ForceSob.le_mul_right' K O.toCone (hαg t) (hQ t)
  have c := le_trans' K O.toCone _ _ _ o (le_add' K O.toCone _ _ _ _ c1 (le_refl' K O.toCone _))
  apply EnstGlobal.le_of_mul_le K O ν _ _ hν hν0
  refine le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul (K.mul ν (g t)) (Q K ν h Z A t)) (K.mul ν (K.mul h (S t)))) K.zero
    = K.mul ν (K.add (K.mul (g t) (Q K ν h Z A t)) (K.mul h (S t)))
  generalize g t = q
  generalize Q K ν h Z A t = w
  generalize S t = r
  lib_ring

end Gen
end GronSum

#print axioms GronSum.rec_src
#print axioms GronSum.gron_src
