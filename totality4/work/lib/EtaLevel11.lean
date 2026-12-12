/-
  lib/EtaLevel11.lean — T46 shared library (G2045–G2046, for agent1 T51 / G4 (b2)): coefficients of the weight-2
  level-11 eta product f = η(z)²η(11z)² = q·Π_{n≥1} (1 − qⁿ)²(1 − q^{11n})², computed by the kernel.

    eStep d s k        [(d·s, −1), (d·(s+1), −1), …, (d·(s+k−1), −1)]   (factors 1 − q^{dn})
    allGt_eStep        T < d·s ⇒ every factor of eStep d s k has exponent > T
    lvl11 / lvl11_20   the factor list Π_{n≤20}(1−qⁿ)² (1−q¹¹)² and its first 20 coefficients by `decide +kernel`
    level11_coef       for any further factors with exponents ≥ 20 appended, the coefficients of q^t, t < 20, are
                       1, −2, −1, 2, 1, 2, −2, 0, −2, −2, 1, −2, 4, 4, −1, −4, −2, 4, 0, 2
                       (so a_n = [q^{n−1}]: a₂ = −2, a₃ = −1, a₅ = 1, a₇ = −2, a₁₁ = 1, a₁₃ = 4, a₁₇ = −2, a₁₉ = 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvEuler

namespace LibEtaLevel11
open DetChain LibRing LibConvAnti LibConvTrunc LibConvProd LibConvList LibConvEuler

def eStep (d s : Nat) : Nat → List (Nat × Int)
  | 0 => []
  | k + 1 => (d * s, -1) :: eStep d (s + 1) k

theorem allGt_eStep (T d : Nat) : ∀ k s, T < d * s → AllGt T (eStep d s k)
  | 0, _, _ => trivial
  | k + 1, s, h => ⟨h, allGt_eStep T d k (s + 1) (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left d (Nat.le_succ s)))⟩

def lvl11 : List (Nat × Int) := eStep 1 1 20 ++ eStep 1 1 20 ++ eStep 11 1 1 ++ eStep 11 1 1

def c11 : List Int := [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4, -1, -4, -2, 4, 0, 2]

theorem lvl11_20 : prodL 20 [1] lvl11 = c11 := by decide +kernel

/-- **Level-11 eta product, first 20 coefficients**, with any higher factors appended. -/
theorem level11_coef (extra : List (Nat × Int)) (hx : AllGt 19 extra) (t : Nat) (ht : t < 20) :
    prodF LibInt.intR (nthD [1]) (lvl11 ++ extra) t = nthD c11 t := by
  rw [prefix_stable LibInt.intR 19 _ _ _ hx t (Nat.le_of_lt_succ ht),
    ← prodL_sound 20 lvl11 [1] (nthD [1]) (fun _ _ => rfl) t ht, lvl11_20]

/-- e.g. the 21st and higher factors 1 − qⁿ (n ≥ 21) and 1 − q^{11n} (n ≥ 2) may be appended. -/
theorem level11_more (k m : Nat) (t : Nat) (ht : t < 20) :
    prodF LibInt.intR (nthD [1]) (lvl11 ++ (eStep 1 21 k ++ eStep 11 2 m)) t = nthD c11 t := by
  refine level11_coef _ ?_ t ht
  exact allGt_append (allGt_eStep 19 1 k 21 (by decide)) (allGt_eStep 19 11 m 2 (by decide))
where
  allGt_append {a b : List (Nat × Int)} (ha : AllGt 19 a) (hb : AllGt 19 b) : AllGt 19 (a ++ b) := by
    induction a with
    | nil => exact hb
    | cons p a ih => exact ⟨ha.1, ih ha.2⟩

end LibEtaLevel11

#print axioms LibEtaLevel11.allGt_eStep
#print axioms LibEtaLevel11.lvl11_20
#print axioms LibEtaLevel11.level11_coef
#print axioms LibEtaLevel11.level11_more
