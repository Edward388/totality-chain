/-
  lang/CubicThreefold — T43, cycles 251–252: the diagonal cubic surfaces x³ + y³ + z³ = c and the cubic threefold
  x³ + y³ + z³ + u³ = 1 over 𝔽_p, p ≡ 1 (mod 3).

      surface_c      #{x³ + y³ + z³ = c} = p² − Tr J + 3p(χ(c) + χ̄(c))     (c ≠ 0)
      surface_0      #{x³ + y³ + z³ = 0} = p² + (p − 1) Tr J
      threefold      #{x³ + y³ + z³ + u³ = 1} = p³ + 5p Tr J − 6p
  (fibres over the last coordinate, CubicSurface.T for the twists y³ + z³ = c).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.CubicSurface

namespace CubicThreefold

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm FermatCubic CubicSextic CubicDup CubicCyclo CubicSix CubicTwistCount CubicSurface
open LibRing (castZ castN)

variable (n : Nat)

/-- U(c) = Σ_a N(a) T(c − a) = #{x³ + y³ + z³ = c}. -/
def U (w c : Zp (6 * n + 5 + 1)) : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (T n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n)

theorem hp (k : Int × Int) (f : Zp (6 * n + 5 + 1) → Int × Int) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul k (f a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul k (sumK (Cyclo3.cyc3 LibInt.intR) f (LL n)) := (mul_sumK (Cyclo3.cyc3 LibInt.intR) k f (LL n)).symm
theorem hq (k : Int × Int) (f : Zp (6 * n + 5 + 1) → Int × Int) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (f a) k) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (sumK (Cyclo3.cyc3 LibInt.intR) f (LL n)) k := (sumK_mul (Cyclo3.cyc3 LibInt.intR) k f (LL n)).symm

theorem T_split_c (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c a : Zp (6 * n + 5 + 1)) :
    T n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))) (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))) (cconj (J n w))))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one)))
      ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a c) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))) := by
  by_cases ha : a = c
  · rw [ha, show (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg c) = (ring (6 * n + 5 + 1)).zero by lib_ring, T_zero n hpr w hw1 hw3]
    unfold cb delta; rw [ite_pos' _ _ rfl, chi3_zero]
    apply Prod.ext
    · show 3 * Int.ofNat (6 * n + 5 + 1 + 1) + -2 = Int.ofNat (6 * n + 5 + 1 + 1) + ((0 * 0 + -(0 * 0)) * (J n w).1 + -((0 * 0 + 0 * 0 + -(0 * 0)) * (J n w).2) + (0 * (cconj (J n w)).1 + -(0 * (cconj (J n w)).2))) + -(1 + 1) + (1 * (Int.ofNat (6 * n + 5 + 1 + 1) + Int.ofNat (6 * n + 5 + 1 + 1)) + -(0 * (0 + 0)))
      lib_int
    · show (0 : Int) = 0 + ((0 * 0 + -(0 * 0)) * (J n w).2 + (0 * 0 + 0 * 0 + -(0 * 0)) * (J n w).1 + -((0 * 0 + 0 * 0 + -(0 * 0)) * (J n w).2) + (0 * (cconj (J n w)).2 + 0 * (cconj (J n w)).1 + -(0 * (cconj (J n w)).2))) + -(0 + 0) + (1 * (0 + 0) + 0 * (Int.ofNat (6 * n + 5 + 1 + 1) + Int.ofNat (6 * n + 5 + 1 + 1)) + -(0 * (0 + 0)))
      lib_int
  · have h1 : (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a) ≠ (ring (6 * n + 5 + 1)).zero := fun e => ha (by calc a = (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))) := by lib_ring
                                                                  _ = c := by rw [e]; lib_ring)
    rw [T_ne n hpr w hw1 hw3 _ h1]
    unfold delta; rw [ite_neg' _ _ ha]; lib_ring

/-- **x³ + y³ + z³ = c**, c ≠ 0. -/
theorem surface_c (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) :
    U n w c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))))
      ((Cyclo3.cyc3 LibInt.intR).mul (3 * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w c) (cb n w c))) := by
  unfold U
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [T_split_c n hpr w hw1 hw3 c a])]
  have hexp : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))) (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))) (cconj (J n w))))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one)))
      ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a c) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))))
      = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one))))
        ((Cyclo3.cyc3 LibInt.intR).mul (J n w) ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))))))
        ((Cyclo3.cyc3 LibInt.intR).mul (cconj (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a))))))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a c) (g3 n w a)) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))) := fun a => by lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hexp, sumK_add, sumK_add, sumK_add]
  have scale : ∀ F : Zp (6 * n + 5 + 1) → Int × Int, sumK (Cyclo3.cyc3 LibInt.intR) F (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun t => F ((ring (6 * n + 5 + 1)).mul c t)) (LL n) := fun F =>
    (CharSumGen.sum_scale (Cyclo3.cyc3 LibInt.intR) (6 * n + 4) hpr F c hc).symm
  have hct : ∀ t, (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul c t)) = (ring (6 * n + 5 + 1)).mul c (om1 n t) := fun t => by unfold om1; lib_ring
  have hcc := chi_cb n hpr w hw1 hw3 c hc
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  have R1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cconj (J n w))) := by
    rw [scale]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w (om1 n t))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cb n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (cb n w (om1 n t)))))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w t) (cb n w (om1 n t))))) (fun t => by
      rw [hct]; unfold g3; rw [chi3_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]; lib_ring)]
    rw [sumK_add, sumK_add, hp, hp, hp, refl1 n (cb n w), SB, hcc, SAB n hpr w hw1 hw3, SBB n hpr w hw1 hw3,
      show (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c) = chi3 n w c by
        calc (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (cb n w c) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cb n w c)) (chi3 n w c) := by unfold cb; lib_ring
          _ = chi3 n w c := by rw [hcc]; lib_ring]
    lib_ring
  have R2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (J n w)) := by
    rw [scale]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun t => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (chi3 n w (om1 n t))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (chi3 n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (chi3 n w (om1 n t)))))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (chi3 n w c)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w t) (chi3 n w (om1 n t))))) (fun t => by
      rw [hct]; unfold g3; rw [chi3_mul n hpr w hw1 hw3, chi3_mul n hpr w hw1 hw3, cb_mul n hpr w hw1 hw3]; lib_ring)]
    rw [sumK_add, sumK_add, hp, hp, hp, refl1 n (chi3 n w), SA, show sumK (Cyclo3.cyc3 LibInt.intR) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (chi3 n w (om1 n t))) (LL n) = J n w from rfl,
      SBA n hpr w hw1 hw3, show (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (chi3 n w c) = cb n w c from rfl, show (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (chi3 n w c) = (Cyclo3.cyc3 LibInt.intR).one by rw [(Cyclo3.cyc3 LibInt.intR).mul_comm]; exact hcc]
    lib_ring
  rw [hq, g3_sum n hpr w hw1 hw3, hp, R1, hp, R2, hq, FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (g3 n w) c]
  have hJ := JJ n hpr w hw1 hw3
  have hJ' : (Cyclo3.cyc3 LibInt.intR).mul (cconj (J n w)) (J n w) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := by rw [(Cyclo3.cyc3 LibInt.intR).mul_comm]; exact hJ
  unfold g3
  generalize J n w = Jv at hJ hJ' ⊢
  generalize cconj Jv = Kv at hJ hJ' ⊢
  generalize Int.ofNat (6 * n + 5 + 1 + 1) = P at hJ hJ' ⊢
  have mu : (Cyclo3.cyc3 LibInt.intR).mul (P, 0) (P, 0) = (P * P, 0) := Prod.ext (show P * P + -(0 * 0) = P * P by lib_int) (show P * 0 + 0 * P + -(0 * 0) = 0 by lib_int)
  have ad3 : (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (P, 0) (P, 0)) (P, 0) = (3 * P, 0) := Prod.ext (show P + P + P = 3 * P by lib_int) (show (0 : Int) + 0 + 0 = 0 from rfl)
  rw [← mu, ← ad3]
  have e1 : ∀ Y0 : Int × Int, Y0 = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (P, 0) (P, 0)) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add Jv Kv)))
      ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) ((Cyclo3.cyc3 LibInt.intR).mul Jv Kv)) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) ((Cyclo3.cyc3 LibInt.intR).mul Kv Jv))) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (P, 0) (P, 0)) (chi3 n w c)) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (P, 0) (P, 0)) (cb n w c)))) →
      Y0 = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (P, 0) (P, 0)) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add Jv Kv))) ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (P, 0) (P, 0)) (P, 0)) ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w c) (cb n w c))) := fun Y0 h => by
    rw [h, hJ, hJ']; lib_ring
  apply e1
  lib_ring

theorem chi_neg (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) : chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg a)) = chi3 n w a ∧ cb n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg a)) = cb n w a := by
  rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg a) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) a by lib_ring]
  constructor
  · rw [chi3_mul n hpr w hw1 hw3, chi3_neg1 n hpr w hw1 hw3]; lib_ring
  · unfold cb; rw [chi3_mul n hpr w hw1 hw3, chi3_neg1 n hpr w hw1 hw3]; lib_ring

theorem chicb_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun a => (Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero))) (fun a => by
    by_cases ha : a = (ring (6 * n + 5 + 1)).zero
    · rw [ha]; unfold cb delta; rw [chi3_zero, ite_pos' _ _ rfl]; show (Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero) = _; lib_ring
    · rw [chi_cb n hpr w hw1 hw3 a ha]; unfold delta; rw [ite_neg' _ _ ha]; lib_ring)]
  have T1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun _ : Zp (6 * n + 5 + 1) => (Cyclo3.cyc3 LibInt.intR).one) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := JacobiSum.sum_one n _
  rw [sumK_add, CubicCyclo.sC_neg n, T1, show sumK (Cyclo3.cyc3 LibInt.intR) (fun a => delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero) (LL n) = (Cyclo3.cyc3 LibInt.intR).one from CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR) (ring (6 * n + 5 + 1)).zero]

/-- **x³ + y³ + z³ = 0**: p² + (p − 1) Tr J. -/
theorem surface_0 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    U n w (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))
      ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one)) ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))) := by
  unfold U
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [T_split_c n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).zero a, (chi_neg n hpr w hw1 hw3 a).1, (chi_neg n hpr w hw1 hw3 a).2])]
  have hexp : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cconj (J n w))))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one)))
      ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))))
      = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one))))
        ((Cyclo3.cyc3 LibInt.intR).mul (J n w) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w a)))))
        ((Cyclo3.cyc3 LibInt.intR).mul (cconj (J n w)) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w a))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w a)))))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).zero) (g3 n w a)) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))) := fun a => by unfold g3; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hexp, sumK_add, sumK_add, sumK_add]
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  have cbcb : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w a) = chi3 n w a := fun a => by
    by_cases ha : a = (ring (6 * n + 5 + 1)).zero
    · rw [ha]; unfold cb; rw [chi3_zero]; rfl
    · calc (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w a) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a)) (chi3 n w a) := by unfold cb; lib_ring
        _ = chi3 n w a := by rw [chi_cb n hpr w hw1 hw3 a ha]; lib_ring
  have R1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [cbcb]), sumK_add, sumK_add, SB, SA, chicb_sum n hpr w hw1 hw3]; lib_ring
  have R2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w a) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w a))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w a) (cb n w a)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w a))) (fun a => by unfold cb; lib_ring),
      sumK_add, sumK_add, SB, SA, chicb_sum n hpr w hw1 hw3]; lib_ring
  have g0 : g3 n w (ring (6 * n + 5 + 1)).zero = (Cyclo3.cyc3 LibInt.intR).one := by unfold g3 cb; rw [chi3_zero]; show (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).zero) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero) = _; lib_ring
  rw [hq, g3_sum n hpr w hw1 hw3, hp, R1, hp, R2, hq, FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (g3 n w) (ring (6 * n + 5 + 1)).zero, g0]
  lib_ring

def V : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun x => sumK (Cyclo3.cyc3 LibInt.intR) (fun y => sumK (Cyclo3.cyc3 LibInt.intR) (fun z => sumK (Cyclo3.cyc3 LibInt.intR) (fun u =>
  delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y)) (cube n z)) (cube n u)) (ring (6 * n + 5 + 1)).one) (LL n)) (LL n)) (LL n)) (LL n)

theorem V_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : V n = sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (U n w (om1 n a))) (LL n) := by
  unfold V
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun x => sumK (Cyclo3.cyc3 LibInt.intR) (fun y => sumK (Cyclo3.cyc3 LibInt.intR) (fun z => g3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y)) (cube n z))))) (LL n)) (LL n))
    (fun x => sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun y => sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun z => stepz n hpr w hw1 hw3 _) _) _)]
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun x => sumK (Cyclo3.cyc3 LibInt.intR) (fun y => T n w ((ring (6 * n + 5 + 1)).add (om1 n (cube n x)) ((ring (6 * n + 5 + 1)).neg (cube n y)))) (LL n)) (fun x => sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun y => by
    rw [FermatCubic.step2 n hpr w hw1 hw3 (fun b => g3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y)) b))))]
    unfold T
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun b => by rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y)) b)) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (om1 n (cube n x)) ((ring (6 * n + 5 + 1)).neg (cube n y))) ((ring (6 * n + 5 + 1)).neg b) by unfold om1; lib_ring]) _) _)]
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun x => U n w (om1 n (cube n x))) (fun x => by
    rw [FermatCubic.step2 n hpr w hw1 hw3 (fun b => T n w ((ring (6 * n + 5 + 1)).add (om1 n (cube n x)) ((ring (6 * n + 5 + 1)).neg b)))]; rfl)]
  exact FermatCubic.step2 n hpr w hw1 hw3 (fun a => U n w (om1 n a))

/-- **The cubic threefold**: #{x³ + y³ + z³ + u³ = 1} = p³ + 5p Tr J − 6p. -/
theorem threefold (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    V n = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0)) (Int.ofNat (6 * n + 5 + 1 + 1), 0))
      ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (5, 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0)) ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w))))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (6, 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))) := by
  rw [V_sum n hpr w hw1 hw3]
  have split : ∀ a, U n w (om1 n a) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))))
      ((Cyclo3.cyc3 LibInt.intR).mul (3 * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w (om1 n a)) (cb n w (om1 n a)))))
      ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) ((Cyclo3.cyc3 LibInt.intR).add (U n w (ring (6 * n + 5 + 1)).zero) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))))))) := fun a => by
    by_cases ha : a = (ring (6 * n + 5 + 1)).one
    · rw [ha, show om1 n (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).zero by unfold om1; lib_ring]
      unfold delta cb; rw [ite_pos' _ _ rfl, chi3_zero]
      show _ = (Cyclo3.cyc3 LibInt.intR).add _ ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).one _)
      rw [show (Cyclo3.cyc3 LibInt.intR).mul (3 * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add (0, 0) ((Cyclo3.cyc3 LibInt.intR).mul (0, 0) (0, 0))) = (Cyclo3.cyc3 LibInt.intR).zero from
        Prod.ext (show 3 * Int.ofNat (6 * n + 5 + 1 + 1) * (0 + (0 * 0 + -(0 * 0))) + -(0 * (0 + (0 * 0 + 0 * 0 + -(0 * 0)))) = 0 by lib_int)
          (show 3 * Int.ofNat (6 * n + 5 + 1 + 1) * (0 + (0 * 0 + 0 * 0 + -(0 * 0))) + 0 * (0 + (0 * 0 + -(0 * 0))) + -(0 * (0 + (0 * 0 + 0 * 0 + -(0 * 0)))) = 0 by lib_int)]
      lib_ring
    · have h1 : om1 n a ≠ (ring (6 * n + 5 + 1)).zero := fun e => ha (by calc a = (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg (om1 n a)) := by unfold om1; lib_ring
                                                            _ = (ring (6 * n + 5 + 1)).one := by rw [e]; lib_ring)
      rw [surface_c n hpr w hw1 hw3 _ h1]
      unfold delta; rw [ite_neg' _ _ ha]; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [split a])]
  have hexp : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))))
      ((Cyclo3.cyc3 LibInt.intR).mul (3 * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w (om1 n a)) (cb n w (om1 n a)))))
      ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) ((Cyclo3.cyc3 LibInt.intR).add (U n w (ring (6 * n + 5 + 1)).zero) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))))))))
      = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w))))))
        ((Cyclo3.cyc3 LibInt.intR).mul (3 * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w (om1 n a)))))
        ((Cyclo3.cyc3 LibInt.intR).mul (3 * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w (om1 n a)))))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) (g3 n w a)) ((Cyclo3.cyc3 LibInt.intR).add (U n w (ring (6 * n + 5 + 1)).zero) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))))))) := fun a => by lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hexp, sumK_add, sumK_add, sumK_add]
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  have SB : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := cb_sum n hpr w hw1 hw3
  have R2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (chi3 n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (J n w) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by
    unfold g3
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w (om1 n a)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a)))) (fun a => by lib_ring),
      sumK_add, sumK_add, refl1 n (chi3 n w), SA, show sumK (Cyclo3.cyc3 LibInt.intR) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (chi3 n w (om1 n t))) (LL n) = J n w from rfl, SBA n hpr w hw1 hw3]; lib_ring
  have R1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (cb n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).add (cconj (J n w)) ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) := by
    unfold g3
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun a => (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w (om1 n a)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w (om1 n a)))) (fun a => by lib_ring),
      sumK_add, sumK_add, refl1 n (cb n w), SB, SAB n hpr w hw1 hw3, SBB n hpr w hw1 hw3]; lib_ring
  have g1 : g3 n w (ring (6 * n + 5 + 1)).one = (3, 0) := by
    unfold g3 cb; rw [val_of n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).one (PowerSum.one_ne_zero' _) 0 (Nat.zero_lt_succ 2) (CubicChar.pw_one'' (ring (6 * n + 5 + 1)) _)]; rfl
  rw [hq, g3_sum n hpr w hw1 hw3, hp, R2, hp, R1, hq, FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (g3 n w) (ring (6 * n + 5 + 1)).one, g1, surface_0 n hpr w hw1 hw3]
  generalize J n w = Jv
  generalize cconj Jv = Kv
  generalize Int.ofNat (6 * n + 5 + 1 + 1) = P
  have mu : (Cyclo3.cyc3 LibInt.intR).mul (P, 0) (P, 0) = (P * P, 0) := Prod.ext (show P * P + -(0 * 0) = P * P by lib_int) (show P * 0 + 0 * P + -(0 * 0) = 0 by lib_int)
  have ad3 : (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (P, 0) (P, 0)) (P, 0) = (3 * P, 0) := Prod.ext (show P + P + P = 3 * P by lib_int) (show (0 : Int) + 0 + 0 = 0 from rfl)
  have t3 : ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one : Int × Int) = (3, 0) := rfl
  have f5 : ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one : Int × Int) = (5, 0) := rfl
  have f6 : ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one) (Cyclo3.cyc3 LibInt.intR).one : Int × Int) = (6, 0) := rfl
  rw [← mu, ← ad3, ← t3, ← f5, ← f6]
  lib_ring

end CubicThreefold
#print axioms CubicThreefold.hp
#print axioms CubicThreefold.hq
#print axioms CubicThreefold.T_split_c
#print axioms CubicThreefold.surface_c
#print axioms CubicThreefold.chi_neg
#print axioms CubicThreefold.chicb_sum
#print axioms CubicThreefold.surface_0
#print axioms CubicThreefold.V_sum
#print axioms CubicThreefold.threefold
