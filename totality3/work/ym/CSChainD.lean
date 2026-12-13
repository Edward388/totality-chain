/-
  ym/CSChainD — T45C-g5 step 6d(i), second half: the hypothesis `hcs` of CSErr.cs_iter_err for the plaquette chain
  at a fixed truncation order.  Fix a lower base time a with mirror b (a + b + 1 = 2H) and upper times u j with
      u 0 + 1 = b,   u (j+1) + 2ʲ = u j      (so u j = b − 2ʲ).
  Put c₀ = Z_N(w_a · w_b), cⱼ = Z_N(w_a · w_{u j}) and, for an error E ≥ T_N (E > 0) and a bound cⱼ ≤ M,
      Aⱼ = cⱼ + 2E,   C₀ = c₀ + 2E,   δ = 4EM + 4E².
  Then for every j with a + 2ʲ < H:   Aⱼ² ≤ C₀ Aⱼ₊₁ + δ.
    shift_cs      the algebra: c² ≤ (c₀ + 2E)(c′ + 2E), c ≤ M ⇒ (c + 2E)² ≤ (c₀ + 2E)(c′ + 2E) + (4EM + 4E²)
    u_mirror      u j + 2ʲ = b
    chain_cs      the inequality Aⱼ² ≤ C₀ Aⱼ₊₁ + δ
  Lean 4 core only, no axioms.
-/
import ym.CSPlaqD

namespace CSChainD

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP WSplit TorusSh TorusRefl LatPlaq Open.YangMillsC.RatORing
  PlaqShift QForm LatVars ThetaDep CSPlaq CSGap

/-- the shifted Cauchy–Schwarz step (pure rational algebra) -/
theorem shift_cs (c0 c c' E M : Q) (hE : ratPos.nn E) (hcM : ratO.le c M)
    (h : ratO.le (ratR.mul c c) (ratR.mul (ratR.add c0 (ratR.add E E)) (ratR.add c' (ratR.add E E)))) :
    ratO.le (ratR.mul (ratR.add c (ratR.add E E)) (ratR.add c (ratR.add E E)))
      (ratR.add (ratR.mul (ratR.add c0 (ratR.add E E)) (ratR.add c' (ratR.add E E)))
        (ratR.add (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) E))) := by
  have d := ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hE hE) (ratPos.nn_add _ _ hE hE)) hcM
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ h d)

/-- the upper times are the mirror minus 2ʲ: u j + 2ʲ = b -/
theorem u_mirror (u : Nat → Nat) (b : Nat) (h0 : u 0 + 1 = b) (n : Nat)
    (hu : ∀ j, j < n → u (j + 1) + (ee j + 1) = u j) :
    ∀ j, j ≤ n → u j + (ee j + 1) = b
  | 0, _ => h0
  | j + 1, hj => by
    have ih := u_mirror u b h0 n hu j (Nat.le_of_succ_le hj)
    have s := ee_succ j
    have e1 : u (j + 1) + (ee (j + 1) + 1) = u (j + 1) + (ee j + 1) + (ee j + 1) := by
      rw [s]; lib_nat
    rw [e1, hu j hj]
    exact ih

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the Cauchy–Schwarz chain of the plaquette correlations**: Aⱼ² ≤ C₀ Aⱼ₊₁ + δ -/
theorem chain_cs (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (u : Nat → Nat) (h0 : u 0 + 1 = b)
    (n : Nat) (hu : ∀ j, j < n → u (j + 1) + (ee j + 1) = u j)
    (E M : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (LatLimU.TN (K + 1) β N) E)
    (hM : ∀ j, j < n → ratO.le (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
      (wT G.N (K + 1) (u j) c1 c2 c3 ν d1 d2 d3)) N) M)
    (j : Nat) (hjn : j < n) (hj : a + (ee j + 1) < K + 1) :
    ratO.le
      (ratR.mul (ratR.add (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
          (wT G.N (K + 1) (u j) c1 c2 c3 ν d1 d2 d3)) N) (ratR.add E E))
        (ratR.add (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
          (wT G.N (K + 1) (u j) c1 c2 c3 ν d1 d2 d3)) N) (ratR.add E E)))
      (ratR.add (ratR.mul (ratR.add (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
          (wT G.N (K + 1) b c1 c2 c3 ν d1 d2 d3)) N) (ratR.add E E))
        (ratR.add (ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3)
          (wT G.N (K + 1) (u (j + 1)) c1 c2 c3 ν d1 d2 d3)) N) (ratR.add E E)))
        (ratR.add (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) E))) := by
  have hb := u_mirror u b h0 n hu j (Nat.le_of_lt hjn)
  have e : a + (u (j + 1) + (ee j + 1) + (ee j + 1)) + 1 = 2 * K + 2 := by
    rw [hu j hjn, hb]; exact eab
  have cs := CSPlaqD.plaq_cs_err G h hh hgrp hOX hN K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
    a (ee j + 1) (u (j + 1)) hj e E hE hE0 hTE
  rw [hu j hjn, hb] at cs
  exact shift_cs _ _ _ E M hE (hM j hjn) cs

end

end CSChainD

#print axioms CSChainD.shift_cs
#print axioms CSChainD.u_mirror
#print axioms CSChainD.chain_cs
