/-
  ym/WeightMass — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 40): the mass of the cell weights of ym/CellPick and
  their size away from 1.
  β_M = 56 X_2² (2 + y)^M, y the trace; its integral is the coefficient raw M 2.
    mom      Σ (n + 1) raw M n = 168 · 4^M, the value at 1 of the expansion in characters
    low      **168 · 4^(M+5) ≤ (M + 8)³ raw (M+7) 2**: the mass is at least a power of M times the maximum
    mass     the integral of β_M is raw M 2
    far      **β_(M+j) ≤ q^j β_M where 2 + y ≤ q**; away from 1 one has q < 4, so the weight there is small against the mass
    far_s    where SlicePath.S1 fails, (4 + t²)(2 + y) ≤ 16
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SlicePath

namespace WeightMass

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss GroupMv CubeMono PolyInv SliceGp LinkInv PolyMap ChiExp ChiConv CubChar CellPick
open SU2Char (cN)

/-- Σ_(n < K) (n + 1) raw M n -/
def Sg (M : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => Sg M K + (K + 1) * raw M K

theorem sg_s (M : Nat) : ∀ K, Sg (M + 1) (K + 1) + (K + 2) * raw M K = 4 * Sg M (K + 1) + (K + 1) * raw M (K + 1)
  | 0 => by
    show 0 + (0 + 1) * (2 * raw M 0 + raw M 1) + (0 + 2) * raw M 0 = 4 * (0 + (0 + 1) * raw M 0) + (0 + 1) * raw M (0 + 1)
    rw [show raw M (0 + 1) = raw M 1 from rfl]
    generalize raw M 0 = a
    generalize raw M 1 = b
    lib_nat
  | K + 1 => by
    have i := sg_s M K
    show Sg (M + 1) (K + 1) + (K + 1 + 1) * (2 * raw M (K + 1) + (raw M (K + 2) + raw M K)) + (K + 1 + 2) * raw M (K + 1) =
      4 * (Sg M (K + 1) + (K + 1 + 1) * raw M (K + 1)) + (K + 1 + 1) * raw M (K + 2)
    generalize Sg (M + 1) (K + 1) = x at *
    generalize Sg M (K + 1) = y at *
    generalize raw M (K + 2) = c at *
    generalize raw M (K + 1) = b at *
    generalize raw M K = a at *
    refine Eq.trans (b := (x + (K + 2) * a) + ((K + 2) * (2 * b + c) + (K + 3) * b)) (by lib_nat) ?_
    rw [i]
    lib_nat

theorem mom0 : ∀ j, Sg 0 (0 + 3 + j) = 168
  | 0 => rfl
  | j + 1 => by
    show Sg 0 (0 + 3 + j) + (0 + 3 + j + 1) * raw 0 (0 + 3 + j) = _
    rw [raw0 0 j, mom0 j, Nat.mul_zero, Nat.add_zero]
/-- **the value at 1** -/
theorem mom : ∀ M j, Sg M (M + 3 + j) = 168 * 4 ^ M
  | 0, j => mom0 j
  | M + 1, j => by
    have s := sg_s M (M + 3 + j)
    rw [raw0 M j, show M + 3 + j + 1 = M + 3 + (j + 1) from rfl, raw0 M (j + 1), Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, mom M (j + 1)] at s
    rw [show M + 1 + 3 + j = M + 3 + (j + 1) by lib_nat, s]
    show 4 * (168 * 4 ^ M) = 168 * (4 ^ M * 4)
    generalize 4 ^ M = z
    lib_nat

/-- the coefficients of ym/CellPick without a list of points -/
theorem rk (M n : Nat) : cN ratR (raw (M + 5) n) = ratR.mul (nn n) (ks M n) := by
  obtain ⟨w, l, _, _, _, hx⟩ := oneX (M + n + 7)
  rw [← cf_raw w l (M + n + 7) hx (M + 5) n (Nat.le_of_eq (by lib_nat)), cf_ks w l (M + n + 7) hx M n (Nat.le_refl _)]

theorem ks_0 (M : Nat) : ∀ n, ratO.le (ks M n) (ks M 0)
  | 0 => ratO.le_refl _
  | n + 1 => ratO.le_trans _ _ _ ((ks_ok M).2 n) (ks_0 M n)

theorem r_le (M n : Nat) : ratO.le (cN ratR (raw (M + 5) n)) (ratR.mul (nn n) (cN ratR (raw (M + 5) 0))) := by
  rw [rk, rk M 0]
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn0 n) (to_sub ratR ratO _ _ (ks_0 M n))) ?_
  show ratR.add (ratR.mul (nn n) (ratR.mul (ratR.add ratR.one ratR.zero) (ks M 0))) _ = _
  generalize ks M n = a
  generalize ks M 0 = b
  generalize nn n = c
  lib_ring

/-- the sum against the first coefficient -/
theorem sg_le (M K : Nat) : ∀ J, J ≤ K → ratO.le (cN ratR (Sg (M + 5) J)) (ratR.mul (cN ratR (J * (K * K))) (cN ratR (raw (M + 5) 0)))
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
    rw [Nat.zero_mul]
    show ratR.zero = ratR.mul ratR.zero _
    lib_ring)
  | J + 1, h => by
    have i := sg_le M K J (Nat.le_of_succ_le h)
    have r := ratO.mul_nonneg _ _ (cn_nn (J + 1)) (to_sub ratR ratO _ _ (r_le M J))
    have q : ratO.le (ratR.mul (cN ratR (J + 1)) (cN ratR (J + 1))) (cN ratR (K * K)) := by
      rw [← SU2CharExp.cN_mul ratR]
      exact cn_le _ _ (Nat.mul_le_mul h h)
    have s := ratO.mul_nonneg _ _ (cn_nn (raw (M + 5) 0)) (to_sub ratR ratO _ _ q)
    show ratO.le (cN ratR (Sg (M + 5) J + (J + 1) * raw (M + 5) J)) _
    rw [SU2Char.cN_add, SU2CharExp.cN_mul ratR (J + 1), show (J + 1) * (K * K) = J * (K * K) + K * K by lib_nat, SU2Char.cN_add ratR (J * (K * K)) (K * K)]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ i) (nn_add ratR ratO _ _ r s)) ?_
    show _ = ratR.add _ (ratR.add (ratR.mul (cN ratR (J + 1)) (ratR.add (ratR.mul (cN ratR (J + 1)) (cN ratR (raw (M + 5) 0))) (ratR.neg (cN ratR (raw (M + 5) J))))) _)
    generalize cN ratR (raw (M + 5) 0) = a
    generalize cN ratR (raw (M + 5) J) = b
    generalize cN ratR (J + 1) = c
    generalize cN ratR (K * K) = d
    generalize cN ratR (J * (K * K)) = e
    generalize cN ratR (Sg (M + 5) J) = f
    lib_ring

theorem r_up (M : Nat) : raw M 0 ≤ raw (M + 2) 2 :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) (Nat.le_trans (Nat.le_add_left (raw (M + 1) 1) (raw (M + 1) 3)) (Nat.le_add_left _ (2 * raw (M + 1) 2)))

/-- **the mass from below** -/
theorem low (M : Nat) : ratO.le (cN ratR (168 * 4 ^ (M + 5))) (ratR.mul (cN ratR ((M + 8) * ((M + 8) * (M + 8)))) (cN ratR (raw (M + 7) 2))) := by
  have a := sg_le M (M + 8) (M + 8) (Nat.le_refl _)
  rw [show Sg (M + 5) (M + 8) = 168 * 4 ^ (M + 5) from mom (M + 5) 0] at a
  refine ratO.le_trans _ _ _ a ?_
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (cn_nn ((M + 8) * ((M + 8) * (M + 8)))) (to_sub ratR ratO _ _ (cn_le _ _ (r_up (M + 5))))) ?_
  show _ = ratR.mul _ (ratR.add (cN ratR (raw (M + 7) 2)) _)
  generalize cN ratR (raw (M + 7) 2) = x
  generalize cN ratR (raw (M + 5) 0) = y
  generalize cN ratR ((M + 8) * ((M + 8) * (M + 8))) = z
  lib_ring

/-- **the integral of the weight** -/
theorem mass (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : Exa w l D) (M : Nat) (h : M + 4 ≤ D) : I ratR w l (be M) = cN ratR (raw M 2) := by
  rw [← cf_raw w l D hx M 2 h]
  exact I_cg ratR w l _ _ (fun u => ratR.mul_comm _ _)

theorem p4_e : ∀ M, p4 M = cN ratR (56 * 4 ^ M)
  | 0 => rfl
  | M + 1 => by
    show ratR.mul (ratR.add HaarChi.two HaarChi.two) (p4 M) = cN ratR (56 * (4 ^ M * 4))
    rw [p4_e M, show 56 * (4 ^ M * 4) = 4 * (56 * 4 ^ M) by
      generalize 4 ^ M = z
      lib_nat, SU2CharExp.cN_mul ratR 4]
    refine congrArg (fun z => ratR.mul z (cN ratR (56 * 4 ^ M))) ?_
    show ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))
    lib_ring

/-! ## away from 1 -/

theorem be_s (M : Nat) (g : Un ratR) : be (M + 1) g = ratR.mul (ratR.add HaarChi.two (tr g)) (be M g) := by
  show ratR.mul (X 2 g) (ratR.mul (ratR.add HaarChi.two (tr g)) (Cm M g)) = ratR.mul (ratR.add HaarChi.two (tr g)) (ratR.mul (X 2 g) (Cm M g))
  generalize ratR.add HaarChi.two (tr g) = a
  generalize X 2 g = b
  generalize Cm M g = c
  lib_ring

/-- **the weight where 2 + y ≤ q** -/
theorem far (q : Q) (q0 : ratO.le ratR.zero q) (g : Un ratR) (h : ratO.le (ratR.add HaarChi.two (tr g)) q) (M : Nat) : ∀ j, ratO.le (be (M + j) g) (ratR.mul (HaarChi.pw q j) (be M g))
  | 0 => R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm
  | j + 1 => by
    have i := far q q0 g h M j
    have b := be_nn (M + j) g
    show ratO.le (be (M + j + 1) g) _
    rw [be_s, show HaarChi.pw q (j + 1) = ratR.mul q (HaarChi.pw q j) from pw_s q j]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ q0 (to_sub ratR ratO _ _ i)) (ratO.mul_nonneg _ _ b (to_sub ratR ratO _ _ h))) ?_
    generalize ratR.add HaarChi.two (tr g) = a
    generalize be (M + j) g = c
    generalize be M g = d
    generalize HaarChi.pw q j = e
    lib_ring
where
  pw_s (q : Q) (j : Nat) : HaarChi.pw q (j + 1) = ratR.mul q (HaarChi.pw q j) := by
    first
      | rfl
      | exact ratR.mul_comm _ _

/-- **the points which are not small** -/
theorem far_s (t : Q) (g : Un ratR) (h : SlicePath.s1b t g.1 = false) : ratO.le (ratR.mul (ratR.add (cN ratR 4) (ratR.mul t t)) (ratR.add HaarChi.two (tr g))) (cN ratR 16) := by
  have a := SlicePath.s1b_f t g.1 h
  have a2 := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ a)
  refine of_cert ratR ratO _ _ _ a2 ?_
  show ratR.add (cN ratR (4 * 4)) (ratR.neg (ratR.mul _ (ratR.add HaarChi.two (ratR.mul HaarChi.two g.1.w)))) = _
  rw [SU2CharExp.cN_mul ratR 4 4]
  unfold HaarChi.two
  rw [show cN ratR 4 = ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) from (ratR.one_mul _).symm.trans ((ratR.mul_comm _ _).trans ((SlicePath.c4 ratR.one).trans rfl))]
  generalize g.1.w = x
  lib_ring

end WeightMass

#print axioms WeightMass.sg_s
#print axioms WeightMass.mom
#print axioms WeightMass.rk
#print axioms WeightMass.low
#print axioms WeightMass.mass
#print axioms WeightMass.p4_e
#print axioms WeightMass.far
#print axioms WeightMass.far_s
