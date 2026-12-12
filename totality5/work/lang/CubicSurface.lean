/-
  lang/CubicSurface — T43, cycle 248: Weil's diagonal cubic surface x³ + y³ + z³ = 1 over 𝔽_p, p ≡ 1 (mod 3).

  #{x³ + y³ + z³ = 1} = Σ_a N(a) T(1 − a), T(c) = Σ_b N(b)N(c − b) = #{y³ + z³ = c}: T(c) = p − 2 + Tr χ̄(c)J (c ≠ 0,
  CubicTwistCount) and T(0) = 3p − 2 (Σ N² = 3Σ N − 2). Then Σ_a N(a)χ̄(1 − a) = J̄ − 1, Σ_a N(a)χ(1 − a) = J − 1 and J J̄ = p:
      cubic_surface   #{x³ + y³ + z³ = 1} = p² + 6p − (J + J̄)
  (Weil 1949: the eight Jacobi sums J(χ^i, χ^j, χ^k) of the diagonal surface: six equal p, two equal −J and −J̄.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.CubicTwistCount

namespace CubicSurface

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm FermatCubic CubicSextic CubicDup CubicCyclo CubicSix CubicTwistCount
open LibRing (castZ castN)

variable (n : Nat)

def Ns : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun x => sumK (Cyclo3.cyc3 LibInt.intR) (fun y => sumK (Cyclo3.cyc3 LibInt.intR) (fun z => delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y)) (cube n z)) (ring (6 * n + 5 + 1)).one) (LL n)) (LL n)) (LL n)

theorem JJ (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : (Cyclo3.cyc3 LibInt.intR).mul (J n w) (cconj (J n w)) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := by
  have h := jacobi_norm n hpr w hw1 hw3
  generalize J n w = Jv at h ⊢
  match Jv, h with
  | (a, b), h =>
    apply Prod.ext
    · have h' : a * a + -(a * b) + b * b = Int.ofNat (6 * n + 5 + 1 + 1) := h
      show a * (a + -b) + -(b * -b) = Int.ofNat (6 * n + 5 + 1 + 1); rw [← h']; lib_int
    · show a * -b + b * (a + -b) + -(b * -b) = 0; lib_int

/-- T(c) = Σ_b N(b)N(c − b). -/
def T (w c : Zp (6 * n + 5 + 1)) : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w b) (g3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg b)))) (LL n)

theorem T_ne (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) :
    T n w c = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w c) (cconj (J n w))))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one)) := by
  rw [← twist_count n hpr w hw1 hw3 c hc]
  unfold Ft T
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => step1c n hpr w hw1 hw3 c x), FermatCubic.step2 n hpr w hw1 hw3 (fun a => g3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))]

theorem g3_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (g3 n w) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := by
  unfold g3
  have T1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun _ : Zp (6 * n + 5 + 1) => (Cyclo3.cyc3 LibInt.intR).one) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := JacobiSum.sum_one n _
  rw [sumK_add, sumK_add, T1, show sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero from chi3_sum n hpr w hw1 hw3, cb_sum n hpr w hw1 hw3]
  apply Prod.ext
  · show Int.ofNat (6 * n + 5 + 1 + 1) + 0 + 0 = Int.ofNat (6 * n + 5 + 1 + 1); lib_int
  · show (0 : Int) + 0 + 0 = 0; rfl

theorem T_zero (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : T n w (ring (6 * n + 5 + 1)).zero = (3 * Int.ofNat (6 * n + 5 + 1 + 1) + -2, 0) := by
  unfold T
  have pt : ∀ b, (Cyclo3.cyc3 LibInt.intR).mul (g3 n w b) (g3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg b))) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (3, 0) (g3 n w b)) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).mul (2, 0) (delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero))) := fun b => by
    rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg b) = (ring (6 * n + 5 + 1)).neg b by lib_ring, g3_neg n hpr w hw1 hw3, g3_val n hpr w hw1 hw3]
    have dC : delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero = (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero, 0) := by
      unfold delta; by_cases hz : b = (ring (6 * n + 5 + 1)).zero
      · rw [ite_pos' _ _ hz, ite_pos' _ _ hz]; rfl
      · rw [ite_neg' _ _ hz, ite_neg' _ _ hz]; rfl
    rw [dC]
    have hq : ∀ x : Zp (6 * n + 5 + 1), (delta LibInt.intR x (ring (6 * n + 5 + 1)).zero) * (delta LibInt.intR x (ring (6 * n + 5 + 1)).zero) = delta LibInt.intR x (ring (6 * n + 5 + 1)).zero ∧ Q3 n w x * Q3 n w x = Q3 n w x ∧ delta LibInt.intR x (ring (6 * n + 5 + 1)).zero * Q3 n w x = 0 := fun x => by
      unfold delta Q3
      by_cases hx : x = (ring (6 * n + 5 + 1)).zero
      · rw [ite_pos' _ _ hx, hx, chi3_zero, ite_neg' _ _ (fun e => Nat.noConfusion (Int.ofNat.inj (congrArg Prod.fst e)))]; exact ⟨rfl, rfl, rfl⟩
      · rw [ite_neg' _ _ hx]
        by_cases h1 : chi3 n w x = (1, 0)
        · rw [ite_pos' _ _ h1]; exact ⟨rfl, rfl, rfl⟩
        · rw [ite_neg' _ _ h1]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hq b
    apply Prod.ext
    · show (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) * (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) + -(0 * 0) = 3 * (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) + -(0 * 0) + -(2 * delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + -(0 * 0))
      rw [show (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) * (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) = delta LibInt.intR b (ring (6 * n + 5 + 1)).zero * delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 6 * (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero * Q3 n w b) + 9 * (Q3 n w b * Q3 n w b) by lib_int, h1, h2, h3]
      lib_int
    · show (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) * 0 + 0 * (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) + -(0 * 0) = 3 * 0 + 0 * (delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + 3 * Q3 n w b) + -(0 * 0) + -(2 * 0 + 0 * delta LibInt.intR b (ring (6 * n + 5 + 1)).zero + -(0 * 0))
      lib_int
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ pt, sumK_add, ← mul_sumK, sC_neg, ← mul_sumK, g3_sum n hpr w hw1 hw3,
    show sumK (Cyclo3.cyc3 LibInt.intR) (fun b => delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero) (LL n) = (Cyclo3.cyc3 LibInt.intR).one from CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR) (ring (6 * n + 5 + 1)).zero]
  apply Prod.ext
  · show 3 * Int.ofNat (6 * n + 5 + 1 + 1) + -(0 * 0) + -(2 * 1 + -(0 * 0)) = 3 * Int.ofNat (6 * n + 5 + 1 + 1) + -2; lib_int
  · show 3 * 0 + 0 * Int.ofNat (6 * n + 5 + 1 + 1) + -(0 * 0) + -(2 * 0 + 0 * 1 + -(0 * 0)) = 0; lib_int

theorem stepz (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (X : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun z => delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).add X (cube n z)) (ring (6 * n + 5 + 1)).one) (LL n) = g3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg X)) := by
  unfold g3; rw [← cube_count n hpr w hw1 hw3]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun z => by
    unfold delta
    by_cases h : (ring (6 * n + 5 + 1)).add X (cube n z) = (ring (6 * n + 5 + 1)).one
    · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [← h]; lib_ring)]
    · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by rw [e]; lib_ring))]) _

def F (w a : Zp (6 * n + 5 + 1)) : Int × Int :=
  (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (cb n w (om1 n a)) (J n w)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w (om1 n a)) (cconj (J n w))))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one))

theorem T_split (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) :
    T n w (om1 n a) = (Cyclo3.cyc3 LibInt.intR).add (F n w a) ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))) := by
  by_cases ha : a = (ring (6 * n + 5 + 1)).one
  · rw [ha, show om1 n (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).zero by unfold om1; lib_ring, T_zero n hpr w hw1 hw3]
    unfold F delta; rw [ite_pos' _ _ rfl, show om1 n (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).zero by unfold om1; lib_ring]
    unfold cb; rw [chi3_zero]
    apply Prod.ext
    · show 3 * Int.ofNat (6 * n + 5 + 1 + 1) + -2 = Int.ofNat (6 * n + 5 + 1 + 1) + ((0 * 0 + -(0 * 0)) * (J n w).1 + -((0 * 0 + 0 * 0 + -(0 * 0)) * (J n w).2) + (0 * (cconj (J n w)).1 + -(0 * (cconj (J n w)).2))) + -(1 + 1) + (1 * (Int.ofNat (6 * n + 5 + 1 + 1) + Int.ofNat (6 * n + 5 + 1 + 1)) + -(0 * (0 + 0)))
      lib_int
    · show (0 : Int) = 0 + ((0 * 0 + -(0 * 0)) * (J n w).2 + (0 * 0 + 0 * 0 + -(0 * 0)) * (J n w).1 + -((0 * 0 + 0 * 0 + -(0 * 0)) * (J n w).2) + (0 * (cconj (J n w)).2 + 0 * (cconj (J n w)).1 + -(0 * (cconj (J n w)).2))) + -(0 + 0) + (1 * (0 + 0) + 0 * (Int.ofNat (6 * n + 5 + 1 + 1) + Int.ofNat (6 * n + 5 + 1 + 1)) + -(0 * (0 + 0)))
      lib_int
  · have h1 : om1 n a ≠ (ring (6 * n + 5 + 1)).zero := fun e => ha (by calc a = (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg (om1 n a)) := by unfold om1; lib_ring
                                                         _ = (ring (6 * n + 5 + 1)).one := by rw [e]; lib_ring)
    rw [T_ne n hpr w hw1 hw3 _ h1]
    unfold F delta; rw [ite_neg' _ _ ha]; lib_ring

/-- **Weil's cubic surface**: #{x³ + y³ + z³ = 1} = p² + 6p − (J + J̄). -/
theorem cubic_surface (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    Ns n = (Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1 + 1) + 6 * Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))) := by
  unfold Ns
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun x => sumK (Cyclo3.cyc3 LibInt.intR) (fun y => g3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y))))) (LL n))
    (fun x => sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun y => stepz n hpr w hw1 hw3 _) _)]
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun x => T n w (om1 n (cube n x))) (fun x => by
    rw [FermatCubic.step2 n hpr w hw1 hw3 (fun b => g3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add (cube n x) b))))]
    unfold T
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun b => by rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add (cube n x) b)) = (ring (6 * n + 5 + 1)).add (om1 n (cube n x)) ((ring (6 * n + 5 + 1)).neg b) by unfold om1; lib_ring]) _)]
  rw [FermatCubic.step2 n hpr w hw1 hw3 (fun a => T n w (om1 n a)), sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [T_split n hpr w hw1 hw3 a])]
  have hexp : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (F n w a) ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))))
      = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one))))
        ((Cyclo3.cyc3 LibInt.intR).mul (J n w) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (cb n w (om1 n a)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w (om1 n a))))))
        ((Cyclo3.cyc3 LibInt.intR).mul (cconj (J n w)) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w (om1 n a)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a))))))
        ((Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (ring (6 * n + 5 + 1)).one) (g3 n w a)) ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) (Int.ofNat (6 * n + 5 + 1 + 1), 0))) := fun a => by unfold F g3; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hexp, sumK_add, sumK_add, sumK_add]
  have hp : ∀ (k : Int × Int) (f : Zp (6 * n + 5 + 1) → Int × Int), sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul k (f a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul k (sumK (Cyclo3.cyc3 LibInt.intR) f (LL n)) := fun k f => (mul_sumK (Cyclo3.cyc3 LibInt.intR) k f (LL n)).symm
  have hq : ∀ (k : Int × Int) (f : Zp (6 * n + 5 + 1) → Int × Int), sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (f a) k) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (sumK (Cyclo3.cyc3 LibInt.intR) f (LL n)) k := fun k f => (sumK_mul (Cyclo3.cyc3 LibInt.intR) k f (LL n)).symm
  rw [hq, g3_sum n hpr w hw1 hw3, hp, hp, sumK_add, sumK_add, sumK_add, sumK_add, hq,
    FiniteRecChain.pick (Cyclo3.cyc3 LibInt.intR) (LL n) (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (g3 n w) (ring (6 * n + 5 + 1)).one,
    refl1 n (cb n w), refl1 n (chi3 n w), cb_sum n hpr w hw1 hw3, show sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero from chi3_sum n hpr w hw1 hw3,
    SAB n hpr w hw1 hw3, SBB n hpr w hw1 hw3, SBA n hpr w hw1 hw3, show sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w (om1 n a))) (LL n) = J n w from rfl]
  have g1 : g3 n w (ring (6 * n + 5 + 1)).one = (3, 0) := by
    unfold g3 cb; rw [val_of n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).one (PowerSum.one_ne_zero' _) 0 (Nat.zero_lt_succ 2) (CubicChar.pw_one'' (ring (6 * n + 5 + 1)) _)]; rfl
  rw [g1]
  have hJ := JJ n hpr w hw1 hw3
  have hJ' : (Cyclo3.cyc3 LibInt.intR).mul (cconj (J n w)) (J n w) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := by rw [(Cyclo3.cyc3 LibInt.intR).mul_comm]; exact hJ
  generalize J n w = Jv at hJ hJ' ⊢
  generalize cconj Jv = Kv at hJ hJ' ⊢
  generalize Int.ofNat (6 * n + 5 + 1 + 1) = P at hJ hJ' ⊢
  have e1 : ∀ Y : Int × Int, Y = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (P, 0) (P, 0)) ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (3, 0) ((Cyclo3.cyc3 LibInt.intR).add (P, 0) (P, 0))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (P, 0) (P, 0)))))
      ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul Jv Kv) ((Cyclo3.cyc3 LibInt.intR).mul Kv Jv))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add Jv Kv)) → Y = (Cyclo3.cyc3 LibInt.intR).add (P * P + 6 * P, 0) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add Jv Kv)) := fun Y hY => by
    rw [hY, hJ, hJ']
    have ad : ∀ x y : Int, (Cyclo3.cyc3 LibInt.intR).add (x, 0) (y, 0) = (x + y, 0) := fun x y => Prod.ext rfl (show (0 : Int) + 0 = 0 from rfl)
    have mu : ∀ x y : Int, (Cyclo3.cyc3 LibInt.intR).mul (x, 0) (y, 0) = (x * y, 0) := fun x y => Prod.ext (show x * y + -(0 * 0) = x * y by lib_int) (show x * 0 + 0 * y + -(0 * 0) = 0 by lib_int)
    have ng : ∀ x : Int, (Cyclo3.cyc3 LibInt.intR).neg (x, 0) = (-x, 0) := fun x => Prod.ext rfl (show -(0 : Int) = 0 from rfl)
    repeat (first | rw [mu] | rw [ad] | rw [ng])
    exact congrArg (fun z => (Cyclo3.cyc3 LibInt.intR).add (z, (0 : Int)) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add Jv Kv))) (show P * P + (3 * (P + P) + -(P + P)) + (P + P) = P * P + 6 * P by lib_int)
  apply e1
  lib_ring

end CubicSurface
#print axioms CubicSurface.JJ
#print axioms CubicSurface.T_ne
#print axioms CubicSurface.g3_sum
#print axioms CubicSurface.T_zero
#print axioms CubicSurface.stepz
#print axioms CubicSurface.T_split
#print axioms CubicSurface.cubic_surface
