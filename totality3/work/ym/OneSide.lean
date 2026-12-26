/-
  ym/OneSide — T45, CL1-b3, step 4b, route 3, step 3-5b1g: doubling the time side, a gain of the flux ratio with exponent one.
  In the picture of ym/FluxSpec the two partition functions are A + B and A − B, sums over the even and the odd sector of the centre flux.
  Here the eigenvalues, raised to the power n, are given in pairs (a, b), a from the even and b from the odd sector, a, b ≥ 0.
    S1, D1     Σ (a + b) and Σ (a − b);  S2, D2: Σ (a² + b²) and Σ (a² − b²), the same sums at the time 2 n
    pair_dbl   **if a − b ≥ c (a + b) for every pair, 0 ≤ c ≤ 1, then D2 / S2 ≥ 2 c / (1 + c²)**, written without division
    one_pair   for one pair with a − b = c (a + b) this is an equality
    bad        two pairs with a ≥ b for which D2 / S2 = 1/9 is smaller than D1 / S1 = 1/5: the order a ≥ b alone gives no gain
  For small c the factor is close to 2.  The bound of ym/SideStep has the square of the ratio instead and loses at small c.
  Status: statements about finite lists of numbers.  That the sectors of the lattice theory can be paired in this way is not proved.
  Lean 4 core only, no axioms.
-/
import ym.FluxSpec

namespace OneSide

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open SU2Char (cN)

/-- a sum over the pairs -/
def su (f : Q × Q → Q) : List (Q × Q) → Q
  | [] => ratR.zero
  | p :: l => ratR.add (f p) (su f l)

def S1 : List (Q × Q) → Q := su (fun p => ratR.add p.1 p.2)
def D1 : List (Q × Q) → Q := su (fun p => ratR.add p.1 (ratR.neg p.2))
def S2 : List (Q × Q) → Q := su (fun p => ratR.add (ratR.mul p.1 p.1) (ratR.mul p.2 p.2))
def D2 : List (Q × Q) → Q := su (fun p => ratR.add (ratR.mul p.1 p.1) (ratR.neg (ratR.mul p.2 p.2)))

/-- one pair -/
theorem pair_one (c a b : Q) (hc : ratO.le ratR.zero c) (h1 : ratO.le c ratR.one) (hb : ratO.le ratR.zero b)
    (hd : ratO.le ratR.zero (ratR.add a (ratR.neg b))) (h : ratO.le (ratR.mul c (ratR.add a b)) (ratR.add a (ratR.neg b))) :
    ratO.le (ratR.mul (ratR.add c c) (ratR.add (ratR.mul a a) (ratR.mul b b))) (ratR.mul (ratR.add ratR.one (ratR.mul c c)) (ratR.add (ratR.mul a a) (ratR.neg (ratR.mul b b)))) := by
  have u := UVRec.to_sub ratR ratO _ _ h
  -- a + b − c (a − b) = 2 b + (1 − c)(a − b)
  have v := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ hb hb) (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h1) hd)
  exact UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ u v) (by lib_ring)

/-- **the gain of the ratio when the time side is doubled** -/
theorem pair_dbl (c : Q) (hc : ratO.le ratR.zero c) (h1 : ratO.le c ratR.one) : ∀ l : List (Q × Q),
    (∀ p, p ∈ l → ratO.le ratR.zero p.2 ∧ ratO.le ratR.zero (ratR.add p.1 (ratR.neg p.2)) ∧ ratO.le (ratR.mul c (ratR.add p.1 p.2)) (ratR.add p.1 (ratR.neg p.2))) →
    ratO.le (ratR.mul (ratR.add c c) (S2 l)) (ratR.mul (ratR.add ratR.one (ratR.mul c c)) (D2 l))
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul (ratR.add c c) ratR.zero = ratR.mul (ratR.add ratR.one (ratR.mul c c)) ratR.zero
      lib_ring)
  | p :: l, h => by
    obtain ⟨b0, d0, q⟩ := h p (List.Mem.head _)
    have x := UVRec.to_sub ratR ratO _ _ (pair_one c p.1 p.2 hc h1 b0 d0 q)
    have y := UVRec.to_sub ratR ratO _ _ (pair_dbl c hc h1 l (fun r hr => h r (List.Mem.tail _ hr)))
    show ratO.le (ratR.mul (ratR.add c c) (ratR.add (ratR.add (ratR.mul p.1 p.1) (ratR.mul p.2 p.2)) (S2 l)))
      (ratR.mul (ratR.add ratR.one (ratR.mul c c)) (ratR.add (ratR.add (ratR.mul p.1 p.1) (ratR.neg (ratR.mul p.2 p.2))) (D2 l)))
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ x y) ?_
    generalize S2 l = s
    generalize D2 l = d
    generalize p.1 = a
    generalize p.2 = b
    lib_ring

/-- one pair with the ratio c exactly: a = 1 + c, b = 1 − c -/
theorem one_pair (c t : Q) :
    ratR.mul (ratR.add c c) (S2 [(ratR.mul t (ratR.add ratR.one c), ratR.mul t (ratR.add ratR.one (ratR.neg c)))]) =
      ratR.mul (ratR.add ratR.one (ratR.mul c c)) (D2 [(ratR.mul t (ratR.add ratR.one c), ratR.mul t (ratR.add ratR.one (ratR.neg c)))]) := by
  dsimp only [S2, D2, su]
  lib_ring

/-- the pairs (2, 2) and (1, 0) -/
def ex : List (Q × Q) := [(cN ratR 2, cN ratR 2), (cN ratR 1, ratR.zero)]

/-- **the order of the pairs alone gives no gain** -/
theorem bad : D1 ex = ratR.one ∧ S1 ex = cN ratR 5 ∧ D2 ex = ratR.one ∧ S2 ex = cN ratR 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [D1, S1, D2, S2, su, ex, cN] <;> lib_ring

end OneSide

#print axioms OneSide.pair_one
#print axioms OneSide.pair_dbl
#print axioms OneSide.one_pair
#print axioms OneSide.bad
