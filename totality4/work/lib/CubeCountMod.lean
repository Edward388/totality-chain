/-
  lib/CubeCountMod.lean — T46 shared library, cycle 51: character form of the number of cube roots (mod p) and point counts of y² = x³ + D.

  p ≡ 1 (mod 3), p = 2m + 3, p − 1 = 3e, 𝔽_p = LibMod.znR (k m):
    one_chi_chi2      1 + χ₃(c) + χ₃(c)² = 3·[χ₃(c) = 1]  (c ≠ 0;  if χ₃(c) ≠ 1 it is a primitive cube root of unity, giving 0)
    count_mod         in 𝔽_p,  #{x : x³ = c} = 1 + χ₃(c) + χ₃(c)²       (all c)
    castN_sum         castN (Σ nᵢ) = Σ castN nᵢ
    point_count_mod   #{(x, y) : y² = x³ + D} ≡ Σ_y χ₃(y² − D) + Σ_y χ₃(y² − D)²   (mod p)
  (Computing a_p mod p à la HasseCM via cubic character sums.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CubeCount

namespace LibCubeMod
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibDist LibCubic LibCubicCrit LibCubeCount

variable (m e : Nat) (hp : Prime1 (k m)) (he : k m = 3 * e)

theorem castN_sum {A : Type} (f : A → Nat) : ∀ l : List A,
    castN (F m) (sum natS f l) = sum (toSemi (F m)) (fun a => castN (F m) (f a)) l
  | [] => rfl
  | a :: l => by
    show castN (F m) (f a + sum natS f l) = (F m).add (castN (F m) (f a)) (sum (toSemi (F m)) (fun a => castN (F m) (f a)) l)
    rw [LibBinom.castN_add, castN_sum f l]

include hp he

/-- c ≠ 0 ⇒ 1 + χ + χ² = 3·[χ = 1]. -/
theorem one_chi_chi2 (c : ZN (k m)) (hc : c ≠ (F m).zero) :
    (F m).add ((F m).add (F m).one (chi3 m e c)) ((F m).mul (chi3 m e c) (chi3 m e c))
      = castN (F m) (3 * indK natS (decide (chi3 m e c = (F m).one))) := by
  let K := F m
  by_cases h : chi3 m e c = K.one
  · rw [decide_eq_true h, h]
    show K.add (K.add K.one K.one) (K.mul K.one K.one) = K.add K.one (K.add K.one (K.add K.one K.zero))
    lib_ring
  · rw [decide_eq_false h]
    show _ = K.zero
    exact (omega_props m e hp he c hc h).2

/-- **In 𝔽_p, #{x³ = c} = 1 + χ₃(c) + χ₃(c)².** -/
theorem count_mod (c : ZN (k m)) :
    castN (F m) (cntCube m c) = (F m).add ((F m).add (F m).one (chi3 m e c)) ((F m).mul (chi3 m e c) (chi3 m e c)) := by
  let K := F m
  by_cases hc : c = K.zero
  · rw [hc, count_zero m hp]
    have z : chi3 m e K.zero = K.zero := (chi3_isChar m e he).zero
    rw [z]
    show K.add K.one K.zero = K.add (K.add K.one K.zero) (K.mul K.zero K.zero); lib_ring
  · rw [count_by_chi m e hp he c hc, one_chi_chi2 m e hp he c hc]

/-- **Point count mod p.** #{(x, y) : y² = x³ + D} ≡ Σ_y χ₃(y² − D) + Σ_y χ₃(y² − D)². -/
theorem point_count_mod (D : ZN (k m)) :
    castN (F m) (sum natS (fun y => cntCube m (sub (F m) ((F m).mul y y) D)) (allZN m))
      = (F m).add (sum (toSemi (F m)) (fun y => chi3 m e (sub (F m) ((F m).mul y y) D)) (allZN m))
          (sum (toSemi (F m)) (fun y => (F m).mul (chi3 m e (sub (F m) ((F m).mul y y) D)) (chi3 m e (sub (F m) ((F m).mul y y) D))) (allZN m)) := by
  rw [castN_sum, sum_ext (toSemi (F m)) _ _ (fun y => count_mod m e hp he _)]
  rw [show sum (toSemi (F m)) (fun y => (F m).add ((F m).add (F m).one (chi3 m e (sub (F m) ((F m).mul y y) D))) ((F m).mul (chi3 m e (sub (F m) ((F m).mul y y) D)) (chi3 m e (sub (F m) ((F m).mul y y) D)))) (allZN m)
      = (F m).add ((F m).add (sum (toSemi (F m)) (fun _ => (F m).one) (allZN m)) (sum (toSemi (F m)) (fun y => chi3 m e (sub (F m) ((F m).mul y y) D)) (allZN m)))
          (sum (toSemi (F m)) (fun y => (F m).mul (chi3 m e (sub (F m) ((F m).mul y y) D)) (chi3 m e (sub (F m) ((F m).mul y y) D))) (allZN m)) by
    rw [show sum (toSemi (F m)) (fun y => (F m).add ((F m).add (F m).one (chi3 m e (sub (F m) ((F m).mul y y) D))) ((F m).mul (chi3 m e (sub (F m) ((F m).mul y y) D)) (chi3 m e (sub (F m) ((F m).mul y y) D)))) (allZN m)
        = (F m).add (sum (toSemi (F m)) (fun y => (F m).add (F m).one (chi3 m e (sub (F m) ((F m).mul y y) D))) (allZN m))
            (sum (toSemi (F m)) (fun y => (F m).mul (chi3 m e (sub (F m) ((F m).mul y y) D)) (chi3 m e (sub (F m) ((F m).mul y y) D))) (allZN m))
        from sum_add (toSemi (F m)) _ _ _,
      show sum (toSemi (F m)) (fun y => (F m).add (F m).one (chi3 m e (sub (F m) ((F m).mul y y) D))) (allZN m)
        = (F m).add (sum (toSemi (F m)) (fun _ => (F m).one) (allZN m)) (sum (toSemi (F m)) (fun y => chi3 m e (sub (F m) ((F m).mul y y) D)) (allZN m))
        from sum_add (toSemi (F m)) _ _ _]]
  -- Σ_y 1 = p = 0 in 𝔽_p
  have hp0 : sum (toSemi (F m)) (fun _ => (F m).one) (allZN m) = (F m).zero := by
    have : sum (toSemi (F m)) (fun _ => (F m).one) (allZN m) = castN (F m) (allZN m).length := by
      generalize allZN m = l
      induction l with
      | nil => rfl
      | cons a l ih => show (F m).add (F m).one (sum (toSemi (F m)) (fun _ => (F m).one) l) = (F m).add (F m).one (castN (F m) l.length); rw [ih]
    rw [this, LibJac.len_allZN m]
    exact eq_zero_of_val (k m) ((LibFermat.castN_val (k m) (k m + 1)).trans (md_zero_of_dvd (pos (k m)) (LibGcd.dvd_refl' _)))
  rw [hp0]; lib_ring

end LibCubeMod

#print axioms LibCubeMod.castN_sum
#print axioms LibCubeMod.one_chi_chi2
#print axioms LibCubeMod.count_mod
#print axioms LibCubeMod.point_count_mod
