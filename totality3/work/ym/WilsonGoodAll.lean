/-
  ym/WilsonGoodAll — T45, W-pos and MK-start: the truncated SU(2) Wilson weight is v-good at **every** β, not only for β ≤ 64.
  ym/WilsonGoodT.wl_good_big needs a tail condition, which ym/WilsonGood4 checked by numbers at β = 8, 16, 64.  It holds for every
  t² ≤ Y as soon as the truncation is at least 8Y + 3, by the size of the factorial alone:
    fact_ge         (Z+1)^j ≤ (Z+j)!
    num_all         2·2^{2m}·Y^m ≤ ((m−1)!)² for m = 8Y + 3 + i
    wl_good_all     **for 0 < t, t² ≤ Y: the truncated Wilson weight is v-good for every truncation ≥ 8Y + 3 and every length ≥ 4Y + 1**
    wilson_flow_all **for 0 < t ≤ T (β = 2t): the Migdal–Kadanoff flow from the truncated Wilson weight stays v-good with a_n
                    nonincreasing at every step**, truncation ≥ 8T² + 3, start length ≥ 4T² + 1
  Status: this is the class of the flow, not yet its entry into strong coupling.  Lean 4 core only, no axioms.
-/
import ym.WilsonFlowBig
import ym.ThetaDup2

namespace WilsonGoodAll

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

theorem pw_ex (b : Nat) (hb : 1 ≤ b) (a : Nat) : ∀ d, b ^ a ≤ b ^ (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have h := Nat.mul_le_mul (pw_ex b hb a d) hb
    rw [Nat.mul_one] at h
    exact h

theorem pw_base (a b : Nat) (h : a ≤ b) : ∀ n, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl _
  | n + 1 => Nat.mul_le_mul (pw_base a b h n) h

theorem pw_add (b m : Nat) : ∀ n, b ^ (m + n) = b ^ m * b ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 => by
    show b ^ (m + n) * b = b ^ m * (b ^ n * b)
    rw [pw_add b m n]
    generalize b ^ m = x
    generalize b ^ n = y
    lib_nat

theorem fact_ge (Z : Nat) : ∀ j, (Z + 1) ^ j ≤ fact (Z + j)
  | 0 => fact_pos Z
  | j + 1 => Nat.mul_le_mul (fact_ge Z j) (Nat.succ_le_succ (Nat.le_add_right Z j))

theorem four (Y : Nat) : ∀ m, 2 ^ (m + m) * Y ^ m = (4 * Y) ^ m
  | 0 => rfl
  | m + 1 => by
    rw [show m + 1 + (m + 1) = m + m + 1 + 1 by lib_nat]
    show 2 ^ (m + m) * 2 * 2 * (Y ^ m * Y) = (4 * Y) ^ m * (4 * Y)
    rw [← four Y m]
    generalize 2 ^ (m + m) = x
    generalize Y ^ m = y
    lib_nat

theorem num_z (Z i : Nat) (hZ : 1 ≤ Z) :
    2 * Z ^ (Z + (Z + 2 + i) + 1) ≤ fact (Z + (Z + 2 + i)) * fact (Z + (Z + 2 + i)) := by
  have s2 : Z ^ (Z + (Z + 2 + i) + 1) * 2 ≤ (Z + 1) ^ (Z + (Z + 2 + i) + 1) * (Z + 1) :=
    Nat.mul_le_mul (pw_base Z (Z + 1) (Nat.le_succ Z) _) (Nat.succ_le_succ hZ)
  have s3 := pw_ex (Z + 1) (Nat.succ_le_succ (Nat.zero_le Z)) (Z + (Z + 2 + i) + 1 + 1) i
  have s4 := Nat.mul_le_mul (fact_ge Z (Z + 2 + i)) (fact_ge Z (Z + 2 + i))
  rw [show Z + (Z + 2 + i) + 1 + 1 + i = (Z + 2 + i) + (Z + 2 + i) by lib_nat, pw_add (Z + 1) (Z + 2 + i) (Z + 2 + i)] at s3
  rw [Nat.mul_comm 2]
  exact Nat.le_trans s2 (Nat.le_trans s3 s4)

/-- **the numeric condition of the tail, for every Y ≥ 1** -/
theorem num_all (Y K' : Nat) (hY : 1 ≤ Y) (hK : 8 * Y + 1 ≤ K') :
    8 * Y ≤ (K' + 2) * (K' + 2) ∧ 2 * (2 ^ ((K' + 2) + (K' + 2)) * Y ^ (K' + 2)) ≤ fact (K' + 1) * fact (K' + 1) := by
  obtain ⟨i, e⟩ := ThetaDup2.le_ex _ _ hK
  have e1 : K' + 1 = 4 * Y + (4 * Y + 2 + i) := by rw [e]; lib_nat
  have h4 : 1 ≤ 4 * Y := Nat.mul_le_mul (show 1 ≤ 4 by decide) hY
  constructor
  · have a := Nat.mul_le_mul (Nat.le_trans (Nat.le_trans (Nat.le_succ (8 * Y)) hK) (Nat.le_add_right K' 2))
      (show 1 ≤ K' + 2 from Nat.succ_le_succ (Nat.zero_le _))
    rw [Nat.mul_one] at a
    exact a
  · rw [four Y (K' + 2), show K' + 2 = K' + 1 + 1 from rfl, e1]
    exact num_z (4 * Y) i h4

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the truncated Wilson weight is v-good at every β** -/
theorem wl_good_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (Y : Nat) (hY : 1 ≤ Y) (ht : O.le (K.mul t t) (cN K Y)) (K' L : Nat) (hK : 8 * Y + 1 ≤ K') (hL : 4 * Y + 1 ≤ L) :
    L1Full.Good K O (WilsonCone.wl K O F t (K' + 1) L) := by
  have n := num_all Y K' hY hK
  have tail := WilsonTailN.tail_ok K O F h1 h10 Y K' (K' + 3) (K.mul t t) (O.mul_nonneg _ _ ht0 ht0) ht n.1 n.2
  have l3 : 3 ≤ 4 * Y + 1 := Nat.le_succ_of_le (Nat.le_trans (show 3 ≤ 4 * 1 by decide) (Nat.mul_le_mul_left 4 hY))
  have l2 : 2 * Y ≤ 4 * Y + 1 := Nat.le_succ_of_le (Nat.mul_le_mul (show 2 ≤ 4 by decide) (Nat.le_refl Y))
  exact WilsonGoodT.wl_good_big K O F h1 h10 t ht0 htne Y K' L ht tail (Nat.le_trans l3 hL)
    (Nat.le_succ_of_le (Nat.le_trans l2 hL)) hL

/-- **the flow from the Wilson weight stays in the class at every β** -/
theorem wilson_flow_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (T : Nat) (hT : 1 ≤ T) (ht : O.le t (cN K T)) (K' M : Nat) (hK : 8 * (T * T) + 1 ≤ K') (hM : 4 * (T * T) + 1 ≤ M + 2) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t (K' + 1) (M + 2)) M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F (WilsonCone.wl K O F t (K' + 1) (M + 2)) M k) ∧
      (FlowIter.itX K O F (WilsonCone.wl K O F t (K' + 1) (M + 2)) M k).length = FlowIter.itM M k + 2
  | 0 => by
    have b := WilsonFlowBig.tN_bounds K O h1 T t ht0 ht
    have TT : 1 ≤ T * T := Nat.mul_le_mul hT hT
    have a1 : T ≤ T * T := by
      have a := Nat.mul_le_mul (Nat.le_refl T) hT
      rw [Nat.mul_one] at a
      exact a
    have a2 : T + T ≤ K' + 1 + 2 := by
      refine Nat.le_trans (Nat.add_le_add a1 a1) (Nat.le_trans ?_ (Nat.le_trans hK (Nat.le_add_right K' 3)))
      rw [show 8 * (T * T) + 1 = T * T + T * T + (6 * (T * T) + 1) by lib_nat]
      exact Nat.le_add_right _ _
    exact ⟨wl_good_all K O F h1 h10 t ht0 htne (T * T) TT b.1 K' (M + 2) hK hM,
      WilsonFlowBig.wl_anoninc_big K O F h1 h10 t ht0 htne (K' + 1) (M + 2)
        (O.le_trans _ _ _ b.2 (SU2CharExp.cN_mono K O h1 _ _ a2)), by
        show (WilsonCone.wl K O F t (K' + 1) (M + 2)).length = M + 2
        unfold WilsonCone.wl
        exact WilsonGood.len_lmap _ 0 (M + 2)⟩
  | k + 1 => by
    have ⟨hg, ha, hl⟩ := wilson_flow_all h1 h10 t ht0 htne T hT ht K' M hK hM k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    refine ⟨fs.1, fs.2, ?_⟩
    show (FlowStep.mk K O F _ (FlowIter.itM M k)).length = 4 * FlowIter.itM M k + 3 + 2
    exact FlowStep.len_mk K O F _ _

end WilsonGoodAll

#print axioms WilsonGoodAll.fact_ge
#print axioms WilsonGoodAll.num_all
#print axioms WilsonGoodAll.wl_good_all
#print axioms WilsonGoodAll.wilson_flow_all
