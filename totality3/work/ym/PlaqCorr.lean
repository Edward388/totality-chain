/-
  ym/PlaqCorr — T45C-g5 step c3: the correlation of two time-like plaquettes at the same spatial position depends
  only on the difference of their base times (periodic box H = K + 1, every gauge group G with a Haar integral).
      Z_N(T_s · T_t) = Z_N(T_{s+k} · T_{t+k})      (s + k, t + k < 2H),
  and the symmetry of the reflection form on plaquettes: for lower base times a₁ ≤ a₂ with mirrors b₁, b₂
  (aᵢ + bᵢ + 1 = 2H),  Z_N(T_{a₁} · T_{b₂}) = Z_N(T_{a₂} · T_{b₁}).
    TT            the product of the plaquettes at base times s and t
    zng_step      one translation without wrap-around
    zng_k         k translations
    zng_sym       the symmetry above
  Lean 4 core only, no axioms.
-/
import ym.PlaqShift

namespace PlaqCorr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP WSplit TorusSh TimeShift PlaqShift

/-- the product of the time-like plaquettes at base times s and t (same spatial site and direction) -/
def TT (N H s t c1 c2 c3 ν d1 d2 d3 : Nat) : MP :=
  mpMul (Tq N H s c1 c2 c3 ν d1 d2 d3) (Tq N H t c1 c2 c3 ν d1 d2 d3)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem zng_step (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (s t : Nat) (hs : s + 1 < 2 * K + 2) (ht : t + 1 < 2 * K + 2) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4) :
    ZNG G h (K + 1) β (TT G.N (K + 1) s t c1 c2 c3 ν d1 d2 d3) N =
      ZNG G h (K + 1) β (TT G.N (K + 1) (s + 1) (t + 1) c1 c2 c3 ν d1 d2 d3) N := by
  obtain ⟨ilt, _, _⟩ := rho_all (2 * K + 1)
  have e := zng_TT G h hh hgrp hOX K β N s t (Nat.lt_of_succ_lt hs) (Nat.lt_of_succ_lt ht)
    c1 c2 c3 d1 d2 d3 ν c1 c2 c3 d1 d2 d3 ν h1 h2 h3 k1 k2 k3 hν h1 h2 h3 k1 k2 k3 hν
  rw [ilt s (Nat.lt_of_succ_lt_succ hs), ilt t (Nat.lt_of_succ_lt_succ ht)] at e
  exact e

include hh in
theorem zng_k (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4) (s t : Nat) :
    ∀ k, s + k < 2 * K + 2 → t + k < 2 * K + 2 →
    ZNG G h (K + 1) β (TT G.N (K + 1) s t c1 c2 c3 ν d1 d2 d3) N =
      ZNG G h (K + 1) β (TT G.N (K + 1) (s + k) (t + k) c1 c2 c3 ν d1 d2 d3) N
  | 0, _, _ => rfl
  | k + 1, hs, ht => by
    have hs' : s + k + 1 < 2 * K + 2 := hs
    have ht' : t + k + 1 < 2 * K + 2 := ht
    rw [zng_k hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν s t k (Nat.lt_of_succ_lt hs')
      (Nat.lt_of_succ_lt ht')]
    exact zng_step G h hh hgrp hOX K β N (s + k) (t + k) hs' ht' c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν

theorem mul_comm_peq (A B : MP) : PEq (mpMul A B) (mpMul B A) := fun ρ => by
  rw [evP_mul, evP_mul]
  generalize evP ρ A = a; generalize evP ρ B = b
  q_ring

include hh in
/-- **symmetry of the reflection form on plaquettes** -/
theorem zng_sym (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (K : Nat) (β : Q) (N : Nat)
    (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν : ν < 4)
    (a1 a2 b1 b2 k : Nat) (hk : a1 + k = a2) (e1 : a1 + b1 + 1 = 2 * K + 2) (e2 : a2 + b2 + 1 = 2 * K + 2) :
    ZNG G h (K + 1) β (TT G.N (K + 1) a1 b2 c1 c2 c3 ν d1 d2 d3) N =
      ZNG G h (K + 1) β (TT G.N (K + 1) a2 b1 c1 c2 c3 ν d1 d2 d3) N := by
  have eb : b2 + k = b1 := by
    apply TorusIdx.add_right_cancel' (a1 + 1)
    rw [show b2 + k + (a1 + 1) = (a1 + k) + b2 + 1 by lib_nat, hk, e2, ← e1]; lib_nat
  have ha : a1 + k < 2 * K + 2 := by
    rw [hk, ← e2, Nat.add_assoc]; exact LatPlaq.lt_add_pos a2 (b2 + 1) (Nat.succ_pos b2)
  have hb : b2 + k < 2 * K + 2 := by
    rw [eb, ← e1, Nat.add_assoc, Nat.add_comm a1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b1) (Nat.le_add_right _ _)
  rw [zng_k G h hh hgrp hOX K β N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν a1 b2 k ha hb, hk, eb]

end

end PlaqCorr

#print axioms PlaqCorr.zng_step
#print axioms PlaqCorr.zng_k
#print axioms PlaqCorr.mul_comm_peq
#print axioms PlaqCorr.zng_sym
