/-
  lib/acc/AccFieldCost7.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F7: one
  counted step in terms of field sizes. With sz F = |F| (= usz F + 1), the step stepD F r1 costs at most
      2 + r1·|stepD F r1| + |F|·(e·(r1 + 2) + 2) + |F|·(|F| + 3)                        (stepCost_sz)
  — the enumeration term L^(r1+1) of stepCost_le is exactly the size of the next field when the step extends, and
  the step costs 2 when it does not. The step never shrinks the field (step_sz_ge) and keeps p1 and does not lower
  e (step_e_ge).
    sz, len_sz, dv_le, le_pow_succ, step_sz_ge, step_e_ge, stepCost_sz
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost6

namespace LibAccFieldCost7
open LibKumTower LibKumTowerList LibAccFieldStepD LibAccFieldTowerD LibMod LibAccFieldCost3 LibAccFieldCost4 LibAccSatCostB22

section Step
variable {R : Type}

/-- the field size. -/
def sz (F : FFData R) : Nat := usz F + 1

theorem len_sz (F : FFData R) : LibKumUnits.len F.els = sz F := by
  rw [len_eq]; exact (len_units F).symm

theorem dv_le (r a : Nat) : dv (r + 1) a ≤ a := by
  have s := spec (r + 1) a
  have h1 : dv (r + 1) a ≤ (r + 1) * dv (r + 1) a := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ (md (r + 1) a)) (Nat.le_of_eq s.symm))

theorem le_pow_succ (a : Nat) (ha : 1 ≤ a) : ∀ k, a ≤ a ^ (k + 1)
  | 0 => by show a ≤ 1 * a; exact Nat.le_of_eq (Nat.one_mul a).symm
  | k + 1 => by
    show a ≤ a ^ (k + 1) * a
    have h1 : a ^ (k + 1) ≤ a ^ (k + 1) * a := by
      have := Nat.mul_le_mul_left (a ^ (k + 1)) ha
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) this
    exact Nat.le_trans (le_pow_succ a ha k) h1

theorem sz_pos (F : FFData R) : 1 ≤ sz F := Nat.succ_le_succ (Nat.zero_le _)

/-- **The step does not shrink the field.** -/
theorem step_sz_ge (F : FFData R) (r1 : Nat) (hN : 1 ≤ r1) (hr : LibZp.Prime1 r1) :
    sz F ≤ sz (stepD F r1 hN hr).2 := by
  unfold stepD
  cases Nat.decEq r1 F.p1 with
  | isTrue _ =>
    show sz F ≤ usz (asD F) + 1
    rw [as_size]
    exact le_pow_succ _ (sz_pos F) _
  | isFalse _ =>
    cases hz : Nat.decEq (md (r1 + 1) (usz F)) 0 with
    | isTrue h =>
      show sz F ≤ usz (kumD F r1 hN hr (dv (r1 + 1) (usz F)) (um_of F r1 h)) + 1
      rw [kum_size]
      exact le_pow_succ _ (sz_pos F) _
    | isFalse _ => exact Nat.le_refl _

/-- **The step does not lower the exponent.** -/
theorem step_e_ge (F : FFData R) (r1 : Nat) (hN : 1 ≤ r1) (hr : LibZp.Prime1 r1) :
    F.e ≤ (stepD F r1 hN hr).2.e := by
  unfold stepD
  cases Nat.decEq r1 F.p1 with
  | isTrue _ =>
    show F.e ≤ F.e * (F.p1 + 1)
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_pos _))
  | isFalse _ =>
    cases hz : Nat.decEq (md (r1 + 1) (usz F)) 0 with
    | isTrue _ =>
      show F.e ≤ F.e * (r1 + 1)
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_pos _))
    | isFalse _ => exact Nat.le_refl _

/-- **One counted step in field sizes.** -/
theorem stepCost_sz (F : FFData R) (r1 : Nat) (hN : 1 ≤ r1) (hr : LibZp.Prime1 r1) :
    stepCost F r1 ≤ 2 + r1 * sz (stepD F r1 hN hr).2 + sz F * (F.e * (r1 + 2) + 2) + sz F * (sz F + 3) := by
  have hL : 1 ≤ LibKumUnits.len F.els := by rw [len_sz]; exact sz_pos F
  have hl : F.els.length = sz F := (len_units F).symm
  unfold stepCost stepD
  cases Nat.decEq r1 F.p1 with
  | isTrue h =>
    have hb := stepAsC_le F hL
    rw [len_sz, hl] at hb
    have hs : sz F ^ (F.p1 + 1) = sz (asD F) := (as_size F).symm
    rw [hs] at hb
    show 2 + ((allTPC F.els F.p1).2 + (asCC F).2) ≤
      2 + r1 * sz (asD F) + sz F * (F.e * (r1 + 2) + 2) + sz F * (sz F + 3)
    rw [h]
    have e2 : F.e * (1 + (F.p1 + 1)) + 1 + 1 = F.e * (F.p1 + 2) + 2 := by
      generalize F.e = a; generalize F.p1 = p; lib_nat
    rw [e2] at hb
    generalize (allTPC F.els F.p1).2 + (asCC F).2 = c at hb
    generalize F.p1 * sz (asD F) = u at hb
    generalize sz F * (F.e * (F.p1 + 2) + 2) = v at hb
    generalize sz F * (sz F + 3) = w
    have e3 : 2 + u + v + w = (2 + (u + v)) + w := by lib_nat
    rw [e3]
    exact Nat.le_trans (Nat.add_le_add_left hb 2) (Nat.le_add_right _ _)
  | isFalse _ =>
    cases hz : Nat.decEq (md (r1 + 1) (usz F)) 0 with
    | isTrue hm =>
      have hb := stepKumC_le F r1 (dv (r1 + 1) (usz F)) hL
      rw [len_sz, hl] at hb
      have hs : sz F ^ (r1 + 1) = sz (kumD F r1 hN hr (dv (r1 + 1) (usz F)) (um_of F r1 hm)) :=
        (kum_size F r1 hN hr _ _).symm
      rw [hs] at hb
      show 2 + ((allTPC F.els r1).2 + (kumCC F (dv (r1 + 1) (usz F))).2) ≤
        2 + r1 * sz (kumD F r1 hN hr (dv (r1 + 1) (usz F)) (um_of F r1 hm)) + sz F * (F.e * (r1 + 2) + 2) +
          sz F * (sz F + 3)
      have hd : dv (r1 + 1) (usz F) + 2 + 1 ≤ sz F + 3 := by
        have := dv_le r1 (usz F)
        show dv (r1 + 1) (usz F) + 2 + 1 ≤ usz F + 1 + 3
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right this 2) 1)
          (Nat.le_succ (usz F + 2 + 1))
      have hb2 := Nat.le_trans hb (Nat.add_le_add_left (Nat.mul_le_mul_left (sz F) hd) _)
      generalize (allTPC F.els r1).2 + (kumCC F (dv (r1 + 1) (usz F))).2 = c at hb2
      generalize r1 * sz (kumD F r1 hN hr (dv (r1 + 1) (usz F)) (um_of F r1 hm)) = u at hb2
      generalize sz F * (sz F + 3) = w at hb2
      generalize sz F * (F.e * (r1 + 2) + 2) = v
      have e3 : 2 + u + v + w = (2 + (u + w)) + v := by lib_nat
      rw [e3]
      exact Nat.le_trans (Nat.add_le_add_left hb2 2) (Nat.le_add_right _ _)
    | isFalse _ =>
      show 2 ≤ 2 + r1 * sz F + sz F * (F.e * (r1 + 2) + 2) + sz F * (sz F + 3)
      have e3 : 2 + r1 * sz F + sz F * (F.e * (r1 + 2) + 2) + sz F * (sz F + 3) =
        2 + (r1 * sz F + sz F * (F.e * (r1 + 2) + 2) + sz F * (sz F + 3)) := by
        generalize r1 * sz F = a; generalize sz F * (F.e * (r1 + 2) + 2) = b; generalize sz F * (sz F + 3) = c; lib_nat
      rw [e3]; exact Nat.le_add_right 2 _

end Step

end LibAccFieldCost7

#print axioms LibAccFieldCost7.len_sz
#print axioms LibAccFieldCost7.dv_le
#print axioms LibAccFieldCost7.le_pow_succ
#print axioms LibAccFieldCost7.sz_pos
#print axioms LibAccFieldCost7.step_sz_ge
#print axioms LibAccFieldCost7.step_e_ge
#print axioms LibAccFieldCost7.stepCost_sz
