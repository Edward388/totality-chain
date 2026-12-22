/-
  lib/acc/AccFieldCost13.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F13: all seed lists of a
  gate list at once. vecsC e B t Gl computes vecsOf (seedD e B t) Gl (vecsC_val) and, when every prime index of Gl is
  at most Q, costs at most |Gl|·SD e B t Q K with SD the one-prime bound of seedDC_le, which is monotone in the prime
  (SD_mono).
    ffB_mono, tupB_mono, SD, SD_mono, AllK, vecsC, vecsC_val, vecsC_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost12

namespace LibAccFieldCost13
open LibAccFieldCost2 LibAccFieldCost8 LibAccFieldCost12 LibAccSatCostB4 LibAccSeedD LibAccMixedField LibAccTopMajC

theorem Cc_mono {k k' : Nat} (E N : Nat) (h : k ≤ k') : Cc k E N ≤ Cc k' E N := by
  unfold Cc
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left E (Nat.add_le_add_right h 2)) _)
    (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))) (Nat.succ_le_succ h)

theorem ffB_mono {q q' : Nat} (f K : Nat) (h : q ≤ q') : ffB q f K ≤ ffB q' f K := by
  have h1 : q + 1 ≤ q' + 1 := Nat.succ_le_succ h
  have hS := pow_base' h1 ((2 * f) ^ K)
  unfold ffB
  exact Nat.add_le_add (Nat.mul_le_mul_left f (Nat.add_le_add_right (Xb_mono hS (Nat.le_refl _)) 1))
    (Nat.mul_le_mul hS (Nat.add_le_add_right (pow_base' h1 f) 1))

theorem tupB_mono {q q' : Nat} (e B t : Nat) (h : q ≤ q') : tupB e B t q ≤ tupB e B t q' := by
  have hQ := pow_base' (Nat.succ_le_succ h) (e + 1)
  have hQ2 := Nat.mul_le_mul hQ hQ
  have hT := pow_base' hQ2 t
  unfold tupB
  exact Nat.add_le_add hQ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hQ2) (Nat.mul_le_mul_left _ hT))
    (Nat.mul_le_mul hT (Nat.add_le_add_right (Nat.mul_le_mul_left t (Nat.mul_le_mul_left B (Cc_mono _ _ h))) 1)))

/-- the one-prime seed bound. -/
def SD (e B t q K : Nat) : Nat := 1 + (q + 2) + (ffB q (e + 1) K + tupB e B t q)

theorem SD_mono {q q' : Nat} (e B t K : Nat) (h : q ≤ q') : SD e B t q K ≤ SD e B t q' K := by
  unfold SD
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right h 2) 1)
    (Nat.add_le_add (ffB_mono _ _ h) (tupB_mono _ _ _ h))

/-- every prime index of the gate list is at most Q. -/
def AllK (Q : Nat) : GL → Prop
  | [] => True
  | (_, k, _, _) :: Gl => k ≤ Q ∧ AllK Q Gl

/-- the counted seed lists of a gate list. -/
def vecsC (e B t : Nat) : GL → List (List (List (List Nat))) × Nat
  | [] => ([], 0)
  | (_, k, _, _) :: Gl => ((seedDC e B t k).1 :: (vecsC e B t Gl).1, (seedDC e B t k).2 + (vecsC e B t Gl).2)

theorem vecsC_val (e B t : Nat) : ∀ Gl : GL, (vecsC e B t Gl).1 = vecsOf (seedD e B t) Gl
  | [] => rfl
  | (_, k, _, _) :: Gl => by
    show (seedDC e B t k).1 :: (vecsC e B t Gl).1 = seedD e B t k :: vecsOf (seedD e B t) Gl
    rw [seedDC_val, vecsC_val e B t Gl]

/-- **All seed lists.** -/
theorem vecsC_le (e B t Q K : Nat) (hK : e + 1 ≤ 2 ^ K) : ∀ Gl : GL, AllK Q Gl →
    (vecsC e B t Gl).2 ≤ Gl.length * SD e B t Q K
  | [], _ => Nat.zero_le _
  | (_, k, _, _) :: Gl, h => by
    show (seedDC e B t k).2 + (vecsC e B t Gl).2 ≤ (Gl.length + 1) * SD e B t Q K
    rw [Nat.succ_mul]
    have h1 : (seedDC e B t k).2 ≤ SD e B t Q K := Nat.le_trans (seedDC_le e B t k K hK) (SD_mono e B t K h.1)
    exact Nat.le_trans (Nat.add_le_add h1 (vecsC_le e B t Q K hK Gl h.2)) (Nat.le_of_eq (Nat.add_comm _ _))

end LibAccFieldCost13

#print axioms LibAccFieldCost13.Cc_mono
#print axioms LibAccFieldCost13.ffB_mono
#print axioms LibAccFieldCost13.tupB_mono
#print axioms LibAccFieldCost13.SD_mono
#print axioms LibAccFieldCost13.vecsC_val
#print axioms LibAccFieldCost13.vecsC_le
