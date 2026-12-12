/-
  ns/GronSumN.lean — T37 goal G795-C3L-3d-5 (tool): ns/GronSum with every time-dependent hypothesis asked only
  for t < N; the bound for Q_n, n ≤ N, then needs window estimates only.
    rec_srcN    x_{t+1} ≤ g_t x_t + s_t for t < N  ⇒  x_n ≤ Π_{t<n} g_t·(x_0 + Σ_{t<n} s_t), n ≤ N
    gron_srcN   GronSum.gron_src with hypotheses before N
  Lean 4 core plus ns/GoodGronN.
-/
import ns.GoodGronN

namespace GronSumN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron GoodGronN

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem rec_srcN (g s x : Nat → R) (N : Nat) (hg : ∀ t, t < N → Le K O.toCone K.one (g t))
    (hs : ∀ t, t < N → O.nn (s t))
    (step : ∀ n, n < N → Le K O.toCone (x (n + 1)) (K.add (K.mul (g n) (x n)) (s n))) :
    ∀ n, n ≤ N → Le K O.toCone (x n) (K.mul (gprod K g n) (K.add (x 0) (sumN K s n)))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (x 0) K.zero = K.mul K.one (K.add (x 0) K.zero); lib_ring⟩
  | n + 1, hn => by
    have ih := rec_srcN g s x N hg hs step n (Nat.le_of_succ_le hn)
    have hgn : O.nn (g n) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (hg n hn)
    have a := le_mul_nn K O.toCone (g n) _ _ hgn ih
    have p1 := one_le_gprodN K O g N hg (n + 1) hn
    have b := ForceSob.le_mul_right' K O.toCone p1 (hs n hn)
    have c := le_add' K O.toCone _ _ _ _ a b
    have c' := le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, (by lib_ring :
      K.add (K.add (K.mul (g n) (x n)) (s n)) K.zero = K.add (K.mul (g n) (x n)) (K.mul K.one (s n)))⟩ c
    refine le_trans' K O.toCone _ _ _ (step n hn) (le_trans' K O.toCone _ _ _ c' ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add (K.mul (g n) (K.mul (gprod K g n) (K.add (x 0) (sumN K s n))))
        (K.mul (K.mul (g n) (gprod K g n)) (s n))) K.zero
      = K.mul (K.mul (g n) (gprod K g n)) (K.add (x 0) (K.add (sumN K s n) (s n)))
    generalize gprod K g n = P
    generalize sumN K s n = c
    generalize g n = q
    generalize s n = r
    lib_ring

/-- **Grönwall with a summed source, hypotheses only before N.** -/
theorem gron_srcN (ν h : R) (g Z A α β S : Nat → R) (N : Nat) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hα : ∀ t, t < N → O.nn (α t))
    (hβ : ∀ t, t < N → Le K O.toCone (β t) (K.mul ν ν))
    (hg : ∀ t, t < N → Le K O.toCone K.one (g t))
    (hαg : ∀ t, t < N → Le K O.toCone (K.add ν (K.mul h (α t))) (K.mul ν (g t)))
    (hS : ∀ t, t < N → O.nn (S t))
    (step : ∀ t, t < N → Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    ∀ n, n ≤ N → Le K O.toCone (Q K ν h Z A n)
      (K.mul (gprod K g n) (K.add (Q K ν h Z A 0) (sumN K (fun t => K.mul h (S t)) n))) := by
  have hQ : ∀ t, O.nn (Q K ν h Z A t) := fun t =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t))
  apply rec_srcN K O g (fun t => K.mul h (S t)) (Q K ν h Z A) N hg (fun t ht => O.nn_mul _ _ hh (hS t ht))
  intro t ht
  have o := one_step_at K O ν h Z A α β S hν hh t (hA t) (hα t ht) (hβ t ht) (step t ht)
  have c1 := ForceSob.le_mul_right' K O.toCone (hαg t ht) (hQ t)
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
end GronSumN

#print axioms GronSumN.rec_srcN
#print axioms GronSumN.gron_srcN
