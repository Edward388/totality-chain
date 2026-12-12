/-
  bsd/DescInt.lean — T39 goal G906a4-3b (integer bridge): the cancellation bound of bsd/GcdDbl2 becomes an order
  inequality over the integer cone (ns/IntOrd.intCone), so the doubling bound reads N ≤ C·N′ for the reduced numerator.
    nat_dvd_le   a ∣ b, 0 < b  ⇒  a ≤ b                         (Nat, by hand)
    int_dvd_le   IDv (ofNat a) (ofNat c), 0 < c  ⇒  ofNat a ≤ ofNat c   (integer cone)
    canc_le      N = g·N′, N′ ≥ 0, g ≤ C  ⇒  N ≤ C·N′
  With DblLow (u² ≤ N, d⁴ ≤ N) and GcdDbl2 (g ∣ 8n⁴): max(u², d⁴) ≤ 8n⁴·N′ ≤ 8n⁴·H(2R).
  Lean 4 core plus bsd/GcdDbl2, ns/IntOrd, hodge/NegKernel (le_ex), ns/DyadicLarge.
-/
import bsd.GcdDbl2
import ns.IntOrd
import ns.DyadicLarge
import hodge.NegKernel

namespace DescInt
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem nat_dvd_le {a b : Nat} (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  cases h with
  | intro c hc =>
    cases c with
    | zero =>
      rw [hc] at hb
      exact absurd hb (Nat.lt_irrefl 0)
    | succ k =>
      rw [hc]
      exact Nat.le_add_left a (a * k)

theorem int_dvd_le {a c : Nat} (h : IDv (Int.ofNat a) (Int.ofNat c)) (hc : 0 < c) :
    Le intR intCone (Int.ofNat a) (Int.ofNat c) := by
  have l := nat_dvd_le (idv_nat h) hc
  cases NegKernel.le_ex l with
  | intro k hk =>
    refine ⟨Int.ofNat k, ⟨k, rfl⟩, ?_⟩
    rw [hk]
    rfl

theorem canc_le (N g N' C : Int) (hN : N = intR.mul g N') (hN' : NN N') (hg : Le intR intCone g C) :
    Le intR intCone N (intR.mul C N') := by
  have m := le_mul_nn intR intCone N' g C hN' hg
  have e1 : intR.mul N' g = N := by rw [hN]; show N' * g = g * N'; lib_int
  have e2 : intR.mul N' C = intR.mul C N' := by show N' * C = C * N'; lib_int
  rw [e1, e2] at m
  exact m

end DescInt

#print axioms DescInt.nat_dvd_le
#print axioms DescInt.int_dvd_le
#print axioms DescInt.canc_le
