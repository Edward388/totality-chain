/-
  ns/GoodGron.lean — T37 goal G795-C1b: the enstrophy-difference Gronwall bound with a time-dependent factor, over an
  ordered field. With Q_t = νZ_t + hν²A_t, the step of GronwallSrc / ForcedDiffStep with rates α_t, β_t ≤ ν², and
  ν + hα_t ≤ νg_t, 1 ≤ g_t, S_t ≤ Sb:
    gprod         G_n = g_{n−1}·…·g_0
    one_le_gprod  1 ≤ G_n
    rec_var       x_{n+1} ≤ g_n x_n + s  ⇒  x_n ≤ G_n·(x_0 + n·s)
    gron_var      Q_n ≤ G_n·(Q_0 + n·h·Sb)
  The factor g_t may be large on a few steps and close to 1 elsewhere (good / bad steps of G795-C1, C2).
  Lean 4 core plus ns/GronwallSrc (one_step_src), ns/ErrRec.
-/
import ns.GronwallSrc

namespace GoodGron
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- the product g_{n−1}·…·g_0 -/
def gprod (g : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (g n) (gprod g n)

theorem one_le_gprod (g : Nat → R) (hg : ∀ t, Le K O.toCone K.one (g t)) : ∀ n, Le K O.toCone K.one (gprod K g n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => by
    have ih := one_le_gprod g hg n
    have m := TruncRate.mm K O _ _ _ _ (RatModel.nn_one' K O.toCone)
      (TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) ih) (hg n) ih
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m
    lib_ring

theorem rec_var (g : Nat → R) (s : R) (x : Nat → R) (hg : ∀ t, Le K O.toCone K.one (g t)) (hs : O.nn s)
    (step : ∀ n, Le K O.toCone (x (n + 1)) (K.add (K.mul (g n) (x n)) s)) :
    ∀ n, Le K O.toCone (x n) (K.mul (gprod K g n) (K.add (x 0) (K.mul (castN K n) s)))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (x 0) K.zero = K.mul K.one (K.add (x 0) (K.mul K.zero s)); lib_ring⟩
  | n + 1 => by
    have ih := rec_var g s x hg hs step n
    have hgn : O.nn (g n) := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (hg n)
    have a := le_mul_nn K O.toCone (g n) _ _ hgn ih
    have p1 := one_le_gprod K O g hg (n + 1)
    have b := ForceSob.le_mul_right' K O.toCone p1 hs
    have c := le_add' K O.toCone _ _ _ _ a b
    have c' := le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, (by lib_ring :
      K.add (K.add (K.mul (g n) (x n)) s) K.zero = K.add (K.mul (g n) (x n)) (K.mul K.one s))⟩ c
    refine le_trans' K O.toCone _ _ _ (step n) (le_trans' K O.toCone _ _ _ c' ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add (K.mul (g n) (K.mul (gprod K g n) (K.add (x 0) (K.mul (castN K n) s))))
        (K.mul (K.mul (g n) (gprod K g n)) s)) K.zero
      = K.mul (K.mul (g n) (gprod K g n)) (K.add (x 0) (K.mul (K.add K.one (castN K n)) s))
    generalize gprod K g n = P
    generalize castN K n = c
    generalize g n = q
    lib_ring

/-- **Gronwall with a time-dependent factor** for the enstrophy difference. -/
theorem gron_var (ν h Sb : R) (g Z A α β S : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hα : ∀ t, O.nn (α t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hg : ∀ t, Le K O.toCone K.one (g t)) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (α t))) (K.mul ν (g t)))
    (hS : ∀ t, Le K O.toCone (S t) Sb) (hSb : O.nn Sb)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    ∀ n, Le K O.toCone (Q K ν h Z A n)
      (K.mul (gprod K g n) (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb)))) := by
  have hQ : ∀ t, O.nn (Q K ν h Z A t) := fun t =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t))
  apply rec_var K O g (K.mul h Sb) (Q K ν h Z A) hg (O.nn_mul _ _ hh hSb)
  intro t
  have o := one_step_src K O ν h Z A α β S hν hh hA hα hβ step t
  have c1 := ForceSob.le_mul_right' K O.toCone (hαg t) (hQ t)
  have c2 := le_mul_nn K O.toCone ν _ _ hν (le_mul_nn K O.toCone h _ _ hh (hS t))
  have c := le_trans' K O.toCone _ _ _ o (le_add' K O.toCone _ _ _ _ c1 c2)
  apply EnstGlobal.le_of_mul_le K O ν _ _ hν hν0
  refine le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩
  generalize g t = q
  lib_ring

end Gen
end GoodGron

#print axioms GoodGron.one_le_gprod
#print axioms GoodGron.rec_var
#print axioms GoodGron.gron_var
