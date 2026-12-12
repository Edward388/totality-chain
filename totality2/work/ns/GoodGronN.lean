/-
  ns/GoodGronN.lean — T37 goal G795-C3L-3d-5 (tool): ns/GoodGron with every time-dependent hypothesis asked only
  for t < N. The bound for Q_n, n ≤ N, uses the steps t < n only, so window estimates (LocalFilter: levels for
  t ≤ n) can feed the Gronwall bound directly.
    one_step_at    the one-step inequality of GronwallSrc.one_step_src at a single t
    one_le_gprodN  1 ≤ G_n for n ≤ N
    rec_varN       x_{t+1} ≤ g_t x_t + s for t < N  ⇒  x_n ≤ G_n·(x_0 + n·s) for n ≤ N
    gron_varN      Q_n ≤ G_n·(Q_0 + n·h·Sb) for n ≤ N
  Lean 4 core plus ns/GoodGron.
-/
import ns.GoodGron

namespace GoodGronN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- GronwallSrc.one_step_src at one time t -/
theorem one_step_at (ν h : R) (Z A α β S : Nat → R) (hν : O.nn ν) (hh : O.nn h) (t : Nat) (hAt : O.nn (A t))
    (hαt : O.nn (α t)) (hβt : Le K O.toCone (β t) (K.mul ν ν))
    (stept : Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    Le K O.toCone (K.mul ν (Q K ν h Z A (t + 1)))
      (K.add (K.mul (K.add ν (K.mul h (α t))) (Q K ν h Z A t)) (K.mul ν (K.mul h (S t)))) := by
  have b1 := ForceSob.le_mul_right' K O.toCone hβt hAt
  have b2 := le_mul_nn K O.toCone h _ _ hh (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (α t) (Z t))) b1)
  have s1 := le_trans' K O.toCone _ _ _ stept
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z t))) b2)
      (le_refl' K O.toCone (K.mul h (S t))))
  have s2 := le_mul_nn K O.toCone ν _ _ hν s1
  refine le_trans' K O.toCone _ _ _ s2 ⟨K.mul (K.mul h (α t)) (K.mul (K.mul h (K.mul ν ν)) (A t)),
    O.nn_mul _ _ (O.nn_mul _ _ hh hαt) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hAt), ?_⟩
  show K.add (K.mul ν (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (K.mul ν ν) (A t)))))
        (K.mul h (S t))))
      (K.mul (K.mul h (α t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
    = K.add (K.mul (K.add ν (K.mul h (α t))) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))))
        (K.mul ν (K.mul h (S t)))
  lib_ring

theorem one_le_gprodN (g : Nat → R) (N : Nat) (hg : ∀ t, t < N → Le K O.toCone K.one (g t)) :
    ∀ n, n ≤ N → Le K O.toCone K.one (gprod K g n)
  | 0, _ => le_refl' K O.toCone _
  | n + 1, hn => by
    have ih := one_le_gprodN g N hg n (Nat.le_of_succ_le hn)
    have m := TruncRate.mm K O _ _ _ _ (RatModel.nn_one' K O.toCone)
      (TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) ih) (hg n hn) ih
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m
    lib_ring

theorem rec_varN (g : Nat → R) (s : R) (x : Nat → R) (N : Nat) (hg : ∀ t, t < N → Le K O.toCone K.one (g t))
    (hs : O.nn s) (step : ∀ n, n < N → Le K O.toCone (x (n + 1)) (K.add (K.mul (g n) (x n)) s)) :
    ∀ n, n ≤ N → Le K O.toCone (x n) (K.mul (gprod K g n) (K.add (x 0) (K.mul (castN K n) s)))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (x 0) K.zero = K.mul K.one (K.add (x 0) (K.mul K.zero s)); lib_ring⟩
  | n + 1, hn => by
    have ih := rec_varN g s x N hg hs step n (Nat.le_of_succ_le hn)
    have hgn : O.nn (g n) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (hg n hn)
    have a := le_mul_nn K O.toCone (g n) _ _ hgn ih
    have p1 := one_le_gprodN K O g N hg (n + 1) hn
    have b := ForceSob.le_mul_right' K O.toCone p1 hs
    have c := le_add' K O.toCone _ _ _ _ a b
    have c' := le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, (by lib_ring :
      K.add (K.add (K.mul (g n) (x n)) s) K.zero = K.add (K.mul (g n) (x n)) (K.mul K.one s))⟩ c
    refine le_trans' K O.toCone _ _ _ (step n hn) (le_trans' K O.toCone _ _ _ c' ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add (K.mul (g n) (K.mul (gprod K g n) (K.add (x 0) (K.mul (castN K n) s))))
        (K.mul (K.mul (g n) (gprod K g n)) s)) K.zero
      = K.mul (K.mul (g n) (gprod K g n)) (K.add (x 0) (K.mul (K.add K.one (castN K n)) s))
    generalize gprod K g n = P
    generalize castN K n = c
    generalize g n = q
    lib_ring

/-- **Gronwall with a time-dependent factor, hypotheses only before N.** -/
theorem gron_varN (ν h Sb : R) (g Z A α β S : Nat → R) (N : Nat) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hα : ∀ t, t < N → O.nn (α t))
    (hβ : ∀ t, t < N → Le K O.toCone (β t) (K.mul ν ν))
    (hg : ∀ t, t < N → Le K O.toCone K.one (g t))
    (hαg : ∀ t, t < N → Le K O.toCone (K.add ν (K.mul h (α t))) (K.mul ν (g t)))
    (hS : ∀ t, t < N → Le K O.toCone (S t) Sb) (hSb : O.nn Sb)
    (step : ∀ t, t < N → Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    ∀ n, n ≤ N → Le K O.toCone (Q K ν h Z A n)
      (K.mul (gprod K g n) (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb)))) := by
  have hQ : ∀ t, O.nn (Q K ν h Z A t) := fun t =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t))
  apply rec_varN K O g (K.mul h Sb) (Q K ν h Z A) N hg (O.nn_mul _ _ hh hSb)
  intro t ht
  have o := one_step_at K O ν h Z A α β S hν hh t (hA t) (hα t ht) (hβ t ht) (step t ht)
  have c1 := ForceSob.le_mul_right' K O.toCone (hαg t ht) (hQ t)
  have c2 := le_mul_nn K O.toCone ν _ _ hν (le_mul_nn K O.toCone h _ _ hh (hS t ht))
  have c := le_trans' K O.toCone _ _ _ o (le_add' K O.toCone _ _ _ _ c1 c2)
  apply EnstGlobal.le_of_mul_le K O ν _ _ hν hν0
  refine le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩
  generalize g t = q
  lib_ring

end Gen
end GoodGronN

#print axioms GoodGronN.one_step_at
#print axioms GoodGronN.one_le_gprodN
#print axioms GoodGronN.rec_varN
#print axioms GoodGronN.gron_varN
