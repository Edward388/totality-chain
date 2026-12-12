/-
  lang/Sw4Bound — T51 / G4 (b1) at all n, (sw4 s1) the boxes: **for a tuple satisfying Sw4Defs.Cond with n = N + 1 and
  k ∈ {1, 2}: g lies in box11 n, x in dp n, and v in box4 (Bv N) with Bv N = 12 (5 n² + 1 + n) · 2**
  (lang/VBound with t ≤ N c + 1, N c < 5 m², m ≤ n; HeckeMult11.abs_le11 for g).
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Sw4Defs
import lang.VBound
import lang.PointExist
import lib.Semi
import lib.IntRing

namespace Sw4Bound

open BijCount
open Euc11 (en nrm)

def Bv (N : Nat) : Nat := 12 * ((5 * ((N + 1) * (N + 1)) + 1 + (N + 1)) * 2)

theorem inB_mono (r r' : Nat) (v : P4) (h : r ≤ r') (hv : inB r v) : inB r' v :=
  ⟨Nat.le_trans hv.1 h, Nat.le_trans hv.2.1 h, Nat.le_trans hv.2.2.1 h, Nat.le_trans hv.2.2.2 h⟩

theorem le_right (d M n : Nat) (h : (d + 1) * M = n) : M ≤ n :=
  Nat.le_trans (Nat.le_add_left M (d * M)) (Nat.le_of_eq ((Nat.succ_mul d M).symm.trans h))

theorem le_left (d M n : Nat) (h : d * (M + 1) = n) : d ≤ n :=
  VBound.le_mul_succ d M n h

theorem nz_left (d M N : Nat) (h : d * (M + 1) = N + 1) : ∃ D, d = D + 1 := by
  cases d with
  | zero => rw [Nat.zero_mul] at h; exact Nat.noConfusion h
  | succ D => exact ⟨D, rfl⟩

theorem nrm_c (a b M n : Nat) (ha : a < M + 1) (hb : b < M + 1) (hM : M + 1 ≤ n) :
    nrm (PointUniq.cOf a b) ≤ 5 * (n * n) := by
  have ha' : a ≤ n := Nat.le_trans (Nat.le_of_lt_succ ha) (Nat.le_trans (Nat.le_succ M) hM)
  have hb' : b ≤ n := Nat.le_trans (Nat.le_of_lt_succ hb) (Nat.le_trans (Nat.le_succ M) hM)
  show a * a + a * b + 3 * (b * b) ≤ 5 * (n * n)
  have e : 5 * (n * n) = n * n + n * n + 3 * (n * n) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha' ha') (Nat.mul_le_mul ha' hb'))
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hb' hb'))

/-- **v ∈ box4 (Bv N).** -/
theorem v_box (N kk : Nat) (hk : kk = 1 ∨ kk = 2) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4)
    (h : Sw4Defs.Cond (N + 1) (Int.ofNat kk) w g x a b v) : inB (Bv N) v := by
  obtain ⟨c1, _, ⟨M, hM, ha, hb, t, ht⟩, c4, _⟩ := h
  rw [hM] at c1 c4
  obtain ⟨D, hD⟩ := nz_left x.1 M N c1
  rw [hD] at c1
  have hMn : M + 1 ≤ N + 1 := le_right D (M + 1) (N + 1) c1
  have hpos : Int.ofNat (M + 1) * t = Int.ofNat ((a * a + a * b + 3 * (b * b)) + 1) := ht.symm
  obtain ⟨T, hT⟩ := PointExist.pos_factor (M + 1) t _ hpos
  rw [hT] at ht
  have hq := PointUniq.hi_val (PointUniq.cOf a b) v.1 v.2 M _ _ ht c4
  have hu : Int.ofNat (T + 1) * Int.ofNat (M + 1) - en (PointUniq.cOf a b) = 1 := by
    rw [show Int.ofNat (T + 1) * Int.ofNat (M + 1) = Int.ofNat (M + 1) * Int.ofNat (T + 1) by lib_int, ← ht]
    generalize en (PointUniq.cOf a b) = E
    lib_int
  have ib := VBound.in_box (T + 1) M kk (PointUniq.cOf a b) v.1 v.2 hu hq
  apply inB_mono _ _ v _ ib
  apply Nat.mul_le_mul_left 12
  apply Nat.mul_le_mul _ (show kk ≤ 2 from by cases hk with | inl e => rw [e]; exact Nat.le_succ 1 | inr e => rw [e]; exact Nat.le_refl 2)
  exact Nat.add_le_add (Nat.add_le_add_right (nrm_c a b M (N + 1) ha hb hMn) 1) hMn

/-- **g ∈ box11 n, x ∈ dp n.** -/
theorem gx_box (N : Nat) (k : Int) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4)
    (h : Sw4Defs.Cond (N + 1) k w g x a b v) :
    (Int.natAbs g.1 ≤ 12 * (N + 1) ∧ Int.natAbs g.2 ≤ 12 * (N + 1)) ∧ x.1 ≤ N + 1 ∧ x.2 ≤ N + 1 := by
  obtain ⟨c1, c2, ⟨M, hM, _, _, _⟩, _, _⟩ := h
  have c1' := c1
  rw [hM] at c1'
  have h1 : x.1 ≤ N + 1 := le_left x.1 M (N + 1) c1'
  obtain ⟨D, hD⟩ := nz_left x.1 M N c1'
  rw [hD] at c1'
  have h2 : x.2 ≤ N + 1 := by rw [hM]; exact le_right D (M + 1) (N + 1) c1'
  have ab := HeckeMult11.abs_le11 g x.1 c2.1
  exact ⟨⟨Nat.le_trans ab.1 (Nat.mul_le_mul_left 12 h1), Nat.le_trans ab.2 (Nat.mul_le_mul_left 12 h1)⟩, h1, h2⟩

end Sw4Bound

#print axioms Sw4Bound.Bv
#print axioms Sw4Bound.inB_mono
#print axioms Sw4Bound.le_right
#print axioms Sw4Bound.le_left
#print axioms Sw4Bound.nz_left
#print axioms Sw4Bound.nrm_c
#print axioms Sw4Bound.v_box
#print axioms Sw4Bound.gx_box
