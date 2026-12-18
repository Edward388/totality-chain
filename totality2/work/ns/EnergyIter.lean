/-
  ns/EnergyIter.lean — T37 goal G795cnB-E (the energy part of the bound, iteration): over an ordered ring, a
  sequence with u(t+1) <= (1 + a) u(t) + b (a, b >= 0) satisfies u(t) <= (1 + a)^t (u(0) + t b), and with the
  Gronwall factor ns/GronwallFactor.factor_pow, for t <= m k and 2 m a <= 1: u(t) <= 2^k (u(0) + t b). With the
  one-step energy bound of an approximate Crank-Nicolson step (ns/CNResid3, Young parameter c = h, so a ~ 4h,
  b ~ h^3) this gives an energy bound uniform in the step for t <= T N.
    le_mul_l       x <= y, c >= 0  gives  c x <= c y
    one_le_pwr     1 <= (1 + a)^t
    pwr_mono       (1 + a)^s <= (1 + a)^t for s <= t
    iter           u(t) <= (1 + a)^t (u(0) + t b)
    iter_two       u(t) <= 2^k (u(0) + t b)  for t <= m k, 2 m a <= 1
  Lean 4 core plus ns/GronwallFactor. Proofs by hand.
-/
import ns.GronwallFactor

namespace EnergyIter
open DetChain NSChain DyadicSmallGlobal LibRing EnstGronwall

section Gen
variable {R : Type} (K : CRing R)

theorem le_mul_l (P : Cone K) (c x y : R) (hc : P.nn c) (h : Le K P x y) : Le K P (K.mul c x) (K.mul c y) := by
  obtain ⟨d, hd, e⟩ := h
  refine ⟨K.mul c d, P.nn_mul _ _ hc hd, ?_⟩
  rw [← e]
  lib_ring

theorem one_le_pwr (P : Cone K) (a : R) (ha : P.nn a) : ∀ t, Le K P K.one (pwr K (K.add K.one a) t)
  | 0 => le_refl' K P _
  | t + 1 => by
    obtain ⟨d, hd, e⟩ := one_le_pwr P a ha t
    refine ⟨K.add (K.add d a) (K.mul a d), P.nn_add _ _ (P.nn_add _ _ hd ha) (P.nn_mul _ _ ha hd), ?_⟩
    show _ = K.mul (K.add K.one a) (pwr K (K.add K.one a) t)
    rw [← e]
    lib_ring

theorem pwr_mono (P : Cone K) (a : R) (ha : P.nn a) (s : Nat) : ∀ j, Le K P (pwr K (K.add K.one a) s)
    (pwr K (K.add K.one a) (s + j))
  | 0 => le_refl' K P _
  | j + 1 => by
    have ih := pwr_mono P a ha s j
    obtain ⟨d, hd, e⟩ := ih
    have p0 : P.nn (pwr K (K.add K.one a) (s + j)) := by
      obtain ⟨d1, hd1, e1⟩ := one_le_pwr K P a ha (s + j)
      rw [← e1]
      exact P.nn_add _ _ (RatModel.nn_one' K P) hd1
    refine ⟨K.add d (K.mul a (pwr K (K.add K.one a) (s + j))), P.nn_add _ _ hd (P.nn_mul _ _ ha p0), ?_⟩
    show _ = K.mul (K.add K.one a) (pwr K (K.add K.one a) (s + j))
    rw [← e]
    lib_ring

/-- **The iteration bound.** -/
theorem iter (P : Cone K) (u : Nat → R) (a b : R) (ha : P.nn a) (hb : P.nn b)
    (step : ∀ t, Le K P (u (t + 1)) (K.add (K.mul (K.add K.one a) (u t)) b)) :
    ∀ t, Le K P (u t) (K.mul (pwr K (K.add K.one a) t) (K.add (u 0) (K.mul (castN K t) b)))
  | 0 => ⟨K.zero, P.nn_zero, by
      show K.add (u 0) K.zero = K.mul K.one (K.add (u 0) (K.mul K.zero b))
      lib_ring⟩
  | t + 1 => by
    have ih := iter P u a b ha hb step t
    have h1 := le_mul_l K P (K.add K.one a) _ _ (P.nn_add _ _ (RatModel.nn_one' K P) ha) ih
    obtain ⟨d1, hd1, e1⟩ := h1
    obtain ⟨d2, hd2, e2⟩ := step t
    obtain ⟨d3, hd3, e3⟩ := one_le_pwr K P a ha (t + 1)
    refine ⟨K.add (K.add d2 d1) (K.mul d3 b), P.nn_add _ _ (P.nn_add _ _ hd2 hd1) (P.nn_mul _ _ hd3 hb), ?_⟩
    have ut1 : u (t + 1) = K.add (K.add (K.mul (K.add K.one a) (u t)) b) (K.neg d2) := by
      rw [← e2]
      lib_ring
    have uta : K.mul (K.add K.one a) (u t) = K.add (K.mul (K.mul (K.add K.one a) (pwr K (K.add K.one a) t))
        (K.add (u 0) (K.mul (castN K t) b))) (K.neg d1) :=
      calc K.mul (K.add K.one a) (u t) = K.add (K.add (K.mul (K.add K.one a) (u t)) d1) (K.neg d1) := by lib_ring
        _ = K.add (K.mul (K.add K.one a) (K.mul (pwr K (K.add K.one a) t) (K.add (u 0) (K.mul (castN K t) b))))
            (K.neg d1) := by rw [e1]
        _ = _ := by lib_ring
    have P1 : K.mul (K.add K.one a) (pwr K (K.add K.one a) t) = K.add K.one d3 := e3.symm
    show K.add (u (t + 1)) _ = K.mul (K.mul (K.add K.one a) (pwr K (K.add K.one a) t))
      (K.add (u 0) (K.mul (K.add K.one (castN K t)) b))
    rw [ut1, uta, P1]
    lib_ring

end Gen

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **The iteration bound with the Gronwall factor.** -/
theorem iter_two (u : Nat → R) (a b : R) (ha : O.nn a) (hb : O.nn b) (hu0 : O.nn (u 0))
    (step : ∀ t, Le K O.toCone (u (t + 1)) (K.add (K.mul (K.add K.one a) (u t)) b)) (m k t : Nat)
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) a)) K.one) (j : Nat) (ht : t + j = m * k) :
    Le K O.toCone (u t) (K.mul (pwr K (K.add K.one K.one) k) (K.add (u 0) (K.mul (castN K t) b))) := by
  have h1 := iter K O.toCone u a b ha hb step t
  have hX : O.nn (K.add (u 0) (K.mul (castN K t) b)) :=
    O.nn_add _ _ hu0 (O.nn_mul _ _ (RatModel.nn_cast K O.toCone t) hb)
  have h2 := pwr_mono K O.toCone a ha t j
  rw [ht] at h2
  have h3 := GronwallFactor.factor_pow K O a ha m hm k
  have h4 := le_trans' K O.toCone _ _ _ h2 h3
  obtain ⟨d, hd, e⟩ := h4
  obtain ⟨d1, hd1, e1⟩ := h1
  refine ⟨K.add d1 (K.mul d (K.add (u 0) (K.mul (castN K t) b))), O.nn_add _ _ hd1 (O.nn_mul _ _ hd hX), ?_⟩
  have ut : u t = K.add (K.mul (pwr K (K.add K.one a) t) (K.add (u 0) (K.mul (castN K t) b))) (K.neg d1) := by
    rw [← e1]
    lib_ring
  rw [ut, ← e]
  lib_ring

end Ord

end EnergyIter

#print axioms EnergyIter.le_mul_l
#print axioms EnergyIter.one_le_pwr
#print axioms EnergyIter.pwr_mono
#print axioms EnergyIter.iter
#print axioms EnergyIter.iter_two
