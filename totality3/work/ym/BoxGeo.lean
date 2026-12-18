/-
  ym/BoxGeo — T45C-g5 step g5-9b, first half: the position hypotheses of ym/FamLim.fam_lim can be met with any number
  of doublings.  Fix a time a ≥ 2, a step st and a time width m.  For k doublings put s_j = st 2ʲ, W = s_{k+1}; then
  every half size K = a + W + m + 2 + q is large enough: with
      b = K + (W + m + 2 + q) + 1 (the mirror of a),  tm j = b − s_j,  a′ = a + W,  Dd = W + m + 5 + 2q
  all equalities and inequalities of fam_lim on a, b, tm, a′, Dd hold.  So k may go to infinity with the box, and with
  it the slack e (ym/BoxLim.choose_k).
    sj, sj_succ, sj_mono   the doubled steps
    geo                    **all position hypotheses at once**
  Lean 4 core only, no axioms.
-/
import ym.CSGap
import lib.NatSub

namespace BoxGeo

open CSGap

/-- st 2ʲ -/
def sj (st j : Nat) : Nat := st * (ee j + 1)

theorem sj_succ (st j : Nat) : sj st (j + 1) = sj st j + sj st j := by
  unfold sj
  rw [ee_succ j]
  generalize ee j + 1 = x
  lib_nat

theorem sj_mono (st j : Nat) : ∀ d, sj st j ≤ sj st (j + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show sj st j ≤ sj st (j + d + 1)
    rw [sj_succ st (j + d)]
    exact Nat.le_trans (sj_mono st j d) (Nat.le_add_right _ _)

theorem sj_le (st j k : Nat) (h : j ≤ k) : sj st j ≤ sj st k := by
  obtain ⟨d, e⟩ := LibNatSub.le_ex h
  rw [e]
  exact sj_mono st j d

/-- the mirror of a, the half size, the sampling times -/
def bK (W m q K : Nat) : Nat := K + (W + m + 2 + q) + 1

def tmK (st b j : Nat) : Nat := b - sj st j

theorem tm_spec (st b j : Nat) (h : sj st j ≤ b) : tmK st b j + sj st j = b := LibNatSub.sub_add h

theorem tm_step (st b j : Nat) (h : sj st (j + 1) ≤ b) : tmK st b (j + 1) + sj st j = tmK st b j := by
  obtain ⟨r, e⟩ := LibNatSub.le_ex h
  have e1 : b - sj st (j + 1) = r := by rw [e]; exact LibNatSub.add_sub_l _ _
  have e2 : b = sj st j + (r + sj st j) := by
    rw [e, sj_succ st j]
    generalize sj st j = x
    lib_nat
  have e3 : b - sj st j = r + sj st j := by
    refine Eq.trans (congrArg (fun t => t - sj st j) e2) ?_
    exact LibNatSub.add_sub_l _ _
  show b - sj st (j + 1) + sj st j = b - sj st j
  rw [e1, e3]

/-- **every position hypothesis of FamLim.fam_lim**, for k doublings and the half size K = a + W + m + 2 + q,
    W = st 2^{k+1}, a = a₀ + 2 -/
theorem geo (a0 st m k q : Nat) :
    ∃ (K b a' Dd : Nat) (tm : Nat → Nat),
      K = (a0 + 2) + sj st (k + 1) + m + 2 + q ∧
      (a0 + 2) + b + 1 = 2 * K + 2 ∧
      tm 0 + st = b ∧
      (∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j) ∧
      (a0 + 2) + m < K + 1 ∧ 0 < a' ∧ a' + m < K + 1 ∧
      a' + tm (k + 1) + 1 = 2 * K + 2 ∧
      (a0 + 2) + Dd + m + a' + 1 = 2 * (K + 1) ∧
      2 * (st * (ee k + 1)) + 2 + (m + 1) < Dd ∧
      Dd + (m + 1) + (2 * (st * (ee k + 1)) + 2) < 2 * (K + 1) ∧
      (∀ j, j < k + 1 → (a0 + 2) + st * (ee j + 1) + st * (ee j + 1) + (m + 1) < K + 1) := by
  have hW : sj st (k + 1) = st * (ee k + 1) + st * (ee k + 1) := sj_succ st k
  have hs0 : sj st 0 = st := Nat.mul_one st
  -- the steps stay below the mirror point
  have hle : ∀ j, j ≤ k + 1 → sj st j ≤ bK (sj st (k + 1)) m q ((a0 + 2) + sj st (k + 1) + m + 2 + q) := fun j hj => by
    refine Nat.le_trans (sj_le st j (k + 1) hj) (Nat.le.intro (k := a0 + sj st (k + 1) + m + m + q + q + 7) ?_)
    unfold bK
    generalize sj st (k + 1) = W
    lib_nat
  refine ⟨(a0 + 2) + sj st (k + 1) + m + 2 + q, bK (sj st (k + 1)) m q ((a0 + 2) + sj st (k + 1) + m + 2 + q),
    (a0 + 2) + sj st (k + 1), sj st (k + 1) + m + 5 + q + q,
    tmK st (bK (sj st (k + 1)) m q ((a0 + 2) + sj st (k + 1) + m + 2 + q)),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bK
    generalize sj st (k + 1) = W
    lib_nat
  · have t := tm_spec st _ 0 (hle 0 (Nat.zero_le _))
    rw [hs0] at t
    exact t
  · intro j hj
    exact tm_step st _ j (hle (j + 1) hj)
  · refine Nat.le.intro (k := sj st (k + 1) + 2 + q) ?_
    generalize sj st (k + 1) = W
    lib_nat
  · exact Nat.lt_of_lt_of_le (Nat.succ_pos (a0 + 1)) (Nat.le_add_right _ _)
  · refine Nat.le.intro (k := 2 + q) ?_
    generalize sj st (k + 1) = W
    lib_nat
  · have t := tm_spec st _ (k + 1) (hle (k + 1) (Nat.le_refl _))
    generalize tmK st (bK (sj st (k + 1)) m q ((a0 + 2) + sj st (k + 1) + m + 2 + q)) (k + 1) = x at t ⊢
    have u : (a0 + 2) + sj st (k + 1) + x + 1 = (a0 + 2) + (x + sj st (k + 1)) + 1 := by
      generalize sj st (k + 1) = W
      lib_nat
    rw [u, t]
    unfold bK
    generalize sj st (k + 1) = W
    lib_nat
  · generalize sj st (k + 1) = W
    lib_nat
  · rw [hW]
    generalize st * (ee k + 1) = s
    exact Nat.le.intro (k := 1 + q + q) (by lib_nat)
  · rw [hW]
    generalize st * (ee k + 1) = s
    exact Nat.le.intro (k := a0 + a0 + 1) (by lib_nat)
  · intro j hj
    have h1 := sj_le st (j + 1) (k + 1) hj
    rw [sj_succ st j] at h1
    have h2 : sj st j = st * (ee j + 1) := rfl
    rw [h2] at h1
    obtain ⟨d, e⟩ := LibNatSub.le_ex h1
    rw [e]
    generalize st * (ee j + 1) = s
    exact Nat.le.intro (k := d + 1 + q) (by lib_nat)

end BoxGeo

#print axioms BoxGeo.sj_succ
#print axioms BoxGeo.sj_le
#print axioms BoxGeo.tm_step
#print axioms BoxGeo.geo
