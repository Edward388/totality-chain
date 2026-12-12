/-
  lib/Descent4.lean — T46 shared library (G2131, for agent2 G289f-4h-8): the assembled 4-descent step over Int.
    descent4        u s + v r = 1, d ≠ 0, h₁(s, r) ≠ 0, d·W² = h₁(s, r)·h₂(s, r)  (h₁, h₂ binary quadratic forms)  ⇒
                    ∃ G k e f X Y : Nat,  G ∣ Res(h₁, h₂),  |d| = k²·e·f,  |h₁(s, r)| = G·e·X²,  |h₂(s, r)| = G·f·Y²
                    (G = gcd(|h₁(s, r)|, |h₂(s, r)|); so the 4-covering of the point is one of finitely many: G ∣ Res, e ∣ |d|)
    descent4_cover  the split quartic δW² = αg(q)² + βg(p)², α = −βc² (QuarticFactor.quartic_cover), gives
                    (δβ)·W² = (β·g(p − cq))·(β·g(p + cq)), and descent4 applies with d = δβ
  Lean 4 core only (bezout, gauss, res_dvd, split_gen), proofs by hand, no axioms.
-/
import lib.QuarticSplit
import lib.QuarticFactor
import lib.NormPiA

namespace LibDescent4
open LibGcd LibBurnside LibSqDistrib LibQuarticSplit LibResBound LibNormPiA LibQuarticFactor

/-- the cofactors of a gcd are coprime -/
theorem cof_coprime {H1 H2 G A B : Nat} (hG : 0 < G) (hA : H1 = G * A) (hB : H2 = G * B)
    (hmax : ∀ d, d ∣ H1 → d ∣ H2 → d ∣ G) : ∀ c, c ∣ A → c ∣ B → c = 1 := fun c ⟨k, hk⟩ ⟨m, hm⟩ => by
  have e1 : G * c ∣ H1 := ⟨k, by rw [hA, hk]; lib_nat⟩
  have e2 : G * c ∣ H2 := ⟨m, by rw [hB, hm]; lib_nat⟩
  obtain ⟨q, hq⟩ := hmax (G * c) e1 e2
  have e3 : 1 * G = (c * q) * G := by rw [show (c * q) * G = G * c * q by lib_nat, ← hq]; lib_nat
  exact dvd_one' ⟨q, nat_cancel hG 1 (c * q) e3⟩

/-- **The assembled 4-descent step.** -/
theorem descent4 (a b c a' b' c' s r u v d W : Int) (huv : u * s + v * r = 1)
    (hd : 0 < d.natAbs) (h1 : 0 < (g a b c s r).natAbs)
    (h : d * (W * W) = g a b c s r * g a' b' c' s r) :
    ∃ G k e f X Y : Nat, IDv (G : Int) (Res a b c a' b' c') ∧ d.natAbs = k * k * (e * f) ∧
      (g a b c s r).natAbs = G * (e * (X * X)) ∧ (g a' b' c' s r).natAbs = G * (f * (Y * Y)) := by
  have hN : (g a b c s r).natAbs * (g a' b' c' s r).natAbs = d.natAbs * (W.natAbs * W.natAbs) := by
    rw [← natAbs_mul, ← natAbs_mul, ← natAbs_mul, h]
  obtain ⟨G, ⟨A, hA⟩, ⟨B, hB⟩, hmax, _⟩ := bezout (g a b c s r).natAbs (g a' b' c' s r).natAbs
  have hG : 0 < G := pos_left h1 hA
  obtain ⟨k1, hk1⟩ := natAbs_idv (show G ∣ (g a b c s r).natAbs from ⟨A, hA⟩)
  obtain ⟨k2, hk2⟩ := natAbs_idv (show G ∣ (g a' b' c' s r).natAbs from ⟨B, hB⟩)
  have hR := res_dvd a b c a' b' c' s r u v (G : Int) k1 k2 huv hk1 hk2
  obtain ⟨k, e, f, X, Y, h3, h4, h5⟩ :=
    split_gen _ _ _ _ G A B hd hG hA hB (cof_coprime hG hA hB hmax) hN
  exact ⟨G, k, e, f, X, Y, hR, h3, h4, h5⟩

/-- **From the split quartic of a 2-covering point to finitely many 4-coverings.**
    δW² = α g(q)² + β g(p)² with α = −βc² (ConicQuartic.to_quartic_gen in the split case); the two factors are
    β·g(p − cq) and β·g(p + cq) and d = δ·β ((δβ)W² = β²h₁h₂). -/
theorem descent4_cover (al be de cc p1 p2 p3 q1 q2 q3 s r u v W : Int) (huv : u * s + v * r = 1)
    (hc : al = -(be * (cc * cc)))
    (hq : de * (W * W) = al * (g q1 q2 q3 s r * g q1 q2 q3 s r) + be * (g p1 p2 p3 s r * g p1 p2 p3 s r))
    (hd : 0 < (de * be).natAbs)
    (h1 : 0 < (g (be * (p1 - cc * q1)) (be * (p2 - cc * q2)) (be * (p3 - cc * q3)) s r).natAbs) :
    ∃ G k e f X Y : Nat,
      IDv (G : Int) (Res (be * (p1 - cc * q1)) (be * (p2 - cc * q2)) (be * (p3 - cc * q3))
        (be * (p1 + cc * q1)) (be * (p2 + cc * q2)) (be * (p3 + cc * q3))) ∧
      (de * be).natAbs = k * k * (e * f) ∧
      (g (be * (p1 - cc * q1)) (be * (p2 - cc * q2)) (be * (p3 - cc * q3)) s r).natAbs = G * (e * (X * X)) ∧
      (g (be * (p1 + cc * q1)) (be * (p2 + cc * q2)) (be * (p3 + cc * q3)) s r).natAbs = G * (f * (Y * Y)) := by
  have h2 := quartic_cover al be de cc p1 p2 p3 q1 q2 q3 s r W hc hq
  have hsc : ∀ x y z : Int, g (be * x) (be * y) (be * z) s r = be * g x y z s r := by
    intro x y z; unfold g; lib_int
  have h3 : (de * be) * (W * W)
      = g (be * (p1 - cc * q1)) (be * (p2 - cc * q2)) (be * (p3 - cc * q3)) s r
        * g (be * (p1 + cc * q1)) (be * (p2 + cc * q2)) (be * (p3 + cc * q3)) s r := by
    rw [hsc, hsc]
    have e : (de * be) * (W * W) = be * (de * (W * W)) := by lib_int
    rw [e, h2]
    generalize g (p1 - cc * q1) (p2 - cc * q2) (p3 - cc * q3) s r = X
    generalize g (p1 + cc * q1) (p2 + cc * q2) (p3 + cc * q3) s r = Y
    lib_int
  exact descent4 _ _ _ _ _ _ s r u v (de * be) W huv hd h1 h3

end LibDescent4

#print axioms LibDescent4.cof_coprime
#print axioms LibDescent4.descent4
#print axioms LibDescent4.descent4_cover
