/-
  lib/acc/AccMixWindow.lean — T46 shared library, P vs NP cell 5' (round 781). **The window property of mixed-weight
  MOD_6 gates (weights 1, 2, 4, 5).** kap g t is the F_2 coefficient of a type-count vector t = (#1, #2, #4, #5)
  (AccMixCoef, AccMixDiff, AccMixPow): D1^(t1 + t5 + 2 (t2 + t4)) g read at 4 t4 + 5 t5. mix_window: if g has period 6,
  the remaining counts r have sum >= 6, every type present in t is present in r, and some t with |t| >= 2 has
  kap g t = 1, then removing d <= r with |d| <= 3 leaves e (d + e = r) with kap g e = 1. Proved from the finite table
  AccMixWin through AccMixBridge, AccMixWinP and AccMixRes. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixRes
namespace LibAccMixWindow
set_option autoImplicit false
open LibMod (md dv spec md_lt md_add_l md_add_r md_md md_add_mul)
open LibAccMixDiff (Dw Dpow Dw_congr Dpow_congr Per6 Dpow_per)
open LibAccMixPow (Dpow_add)
open LibAccMixW (Wp Wp_pow)
open LibAccMixWin (anyB bit Dk Nof Oof supp)
open LibAccMixBridge (msk bit_msk Dk_msk msk_W)
open LibAccMixWinP (win_prop anyB_get)
open LibAccMixRes (Gm_mem per_md pow_res cap3 cap3_le cap3_lt cap3_zero big_cap)

def Off (x2 x3 : Nat) : Nat := 4 * x2 + 5 * x3

def kap (g : Nat → Bool) (t0 t1 t2 t3 : Nat) : Bool := Dpow 1 (Nof t0 t1 t2 t3) g (Off t2 t3)

theorem h6 : 0 < 6 := Nat.succ_pos 5

theorem mod6 (x : Nat) : x % 6 = md 6 x := LibNatMod.mod_eq_md h6 x

theorem nof_split (x0 x1 x2 x3 : Nat) : Nof x0 x1 x2 x3 =
    Nof (md 6 x0) (md 6 x1) (md 6 x2) (md 6 x3) + 6 * (dv 6 x0 + dv 6 x3 + 2 * (dv 6 x1 + dv 6 x2)) := by
  have s0 := spec 6 x0
  have s1 := spec 6 x1
  have s2 := spec 6 x2
  have s3 := spec 6 x3
  show x0 + x3 + 2 * (x1 + x2) = md 6 x0 + md 6 x3 + 2 * (md 6 x1 + md 6 x2) + 6 * (dv 6 x0 + dv 6 x3 + 2 * (dv 6 x1 + dv 6 x2))
  generalize md 6 x0 = m0 at s0 ⊢
  generalize md 6 x1 = m1 at s1 ⊢
  generalize md 6 x2 = m2 at s2 ⊢
  generalize md 6 x3 = m3 at s3 ⊢
  generalize dv 6 x0 = q0 at s0 ⊢
  generalize dv 6 x1 = q1 at s1 ⊢
  generalize dv 6 x2 = q2 at s2 ⊢
  generalize dv 6 x3 = q3 at s3 ⊢
  rw [s0, s1, s2, s3]; lib_nat

theorem off_split (x2 x3 : Nat) : Off x2 x3 = Off (md 6 x2) (md 6 x3) + 6 * (4 * dv 6 x2 + 5 * dv 6 x3) := by
  have s2 := spec 6 x2
  have s3 := spec 6 x3
  show 4 * x2 + 5 * x3 = 4 * md 6 x2 + 5 * md 6 x3 + 6 * (4 * dv 6 x2 + 5 * dv 6 x3)
  generalize md 6 x2 = m2 at s2 ⊢
  generalize md 6 x3 = m3 at s3 ⊢
  generalize dv 6 x2 = q2 at s2 ⊢
  generalize dv 6 x3 = q3 at s3 ⊢
  rw [s2, s3]; lib_nat

theorem nof_cong (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) (e0 : md 6 x0 = md 6 y0) (e1 : md 6 x1 = md 6 y1)
    (e2 : md 6 x2 = md 6 y2) (e3 : md 6 x3 = md 6 y3) : md 6 (Nof x0 x1 x2 x3) = md 6 (Nof y0 y1 y2 y3) := by
  rw [nof_split x0, nof_split y0, md_add_mul h6, md_add_mul h6, e0, e1, e2, e3]

theorem off_cong (x2 x3 y2 y3 : Nat) (e2 : md 6 x2 = md 6 y2) (e3 : md 6 x3 = md 6 y3) :
    md 6 (Off x2 x3) = md 6 (Off y2 y3) := by
  rw [off_split x2, off_split y2, md_add_mul h6, md_add_mul h6, e2, e3]

theorem ru (r t : Nat) : md 6 (r + md 6 (t + 5 * r)) = md 6 t := by
  rw [md_add_r h6]
  have e : r + (t + 5 * r) = t + 6 * r := by lib_nat
  rw [e, md_add_mul h6]

theorem sum_le_nof (x0 x1 x2 x3 : Nat) : x0 + x1 + x2 + x3 ≤ Nof x0 x1 x2 x3 := by
  show x0 + x1 + x2 + x3 ≤ x0 + x3 + 2 * (x1 + x2)
  have e1 : x0 + x1 + x2 + x3 = (x0 + x3) + (x1 + x2) := by lib_nat
  have e2 : 2 * (x1 + x2) = (x1 + x2) + (x1 + x2) := by generalize x1 + x2 = y; lib_nat
  rw [e1, e2]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem nof_le (x0 x1 x2 x3 : Nat) : Nof x0 x1 x2 x3 ≤ 2 * (x0 + x1 + x2 + x3) := by
  show x0 + x3 + 2 * (x1 + x2) ≤ 2 * (x0 + x1 + x2 + x3)
  have e : 2 * (x0 + x1 + x2 + x3) = (x0 + x3 + 2 * (x1 + x2)) + (x0 + x3) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem pow_res2 (g : Nat → Bool) (hg : Per6 g) (j k : Nat) (hj : 2 ≤ j) (hk : 2 ≤ k) (h : md 6 j = md 6 k) (v : Nat) :
    Dpow 1 j g v = Dpow 1 k g v := by
  obtain ⟨j', ej⟩ := Nat.le.dest hj
  obtain ⟨k', ek⟩ := Nat.le.dest hk
  have a : ∀ x, md 6 x = md 6 (md 6 (2 + x) + 4) := by
    intro x
    rw [md_add_l h6]
    have e : 2 + x + 4 = x + 6 * 1 := by lib_nat
    rw [e, md_add_mul h6]
  have hm : md 6 j' = md 6 k' := by rw [a j', a k', ej, ek, h]
  rw [← ej, ← ek, Nat.add_comm 2 j', Nat.add_comm 2 k']
  exact pow_res g hg j' k' hm v

theorem pow_false (f : Nat → Bool) (hf : ∀ v, f v = false) : ∀ k v, Dpow 1 k f v = false
  | 0, v => hf v
  | k + 1, v => by
    show xor (Dpow 1 k f v) (Dpow 1 k f (v + 1)) = false
    rw [pow_false f hf k v, pow_false f hf k (v + 1)]; rfl

theorem anyB_false (p : Nat → Bool) : ∀ n, anyB n p = false → ∀ i, i < n → p i = false
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (anyB n p || p n) = false := h
    cases a : anyB n p
    · rw [a] at h'
      cases Nat.lt_or_ge i n with
      | inl l => exact anyB_false p n a i l
      | inr g =>
        have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
        rw [e]; exact h'
    · rw [a] at h'; exact Bool.noConfusion h'


theorem add_sub_l : ∀ a b : Nat, a + b - a = b
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by
    rw [Nat.add_right_comm, Nat.succ_sub_succ]
    exact add_sub_l a b

theorem add_sub_r (a b : Nat) : a + b - b = a := by rw [Nat.add_comm]; exact add_sub_l b a

theorem three_le (a b : Nat) (ha : a ≤ 3) (h : 6 ≤ a + b) : 3 ≤ b := by
  apply LibAccPeel.add_le_cancel 3 b a
  have x : 3 + a ≤ 6 := Nat.add_le_add_left ha 3
  rw [Nat.add_comm b a]
  exact Nat.le_trans x h

/-- **The window property of mixed-weight gates.** -/
theorem mix_window (g : Nat → Bool) (hg : Per6 g) (r0 r1 r2 r3 t0 t1 t2 t3 : Nat)
    (hr : 6 ≤ r0 + r1 + r2 + r3) (z0 : r0 = 0 → t0 = 0) (z1 : r1 = 0 → t1 = 0) (z2 : r2 = 0 → t2 = 0)
    (z3 : r3 = 0 → t3 = 0) (ht : 2 ≤ t0 + t1 + t2 + t3) (hk : kap g t0 t1 t2 t3 = true) :
    ∃ d0 d1 d2 d3 e0 e1 e2 e3, d0 + e0 = r0 ∧ d1 + e1 = r1 ∧ d2 + e2 = r2 ∧ d3 + e3 = r3 ∧
      d0 + d1 + d2 + d3 ≤ 3 ∧ kap g e0 e1 e2 e3 = true := by
  have hN2 : 2 ≤ Nof r0 r1 r2 r3 := Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 6) hr) (sum_le_nof r0 r1 r2 r3)
  have hF : Per6 (Dpow 1 (Nof r0 r1 r2 r3) g) := Dpow_per 1 _ g hg
  have hW : Wp (Dpow 1 (Nof r0 r1 r2 r3) g) := by
    obtain ⟨M, hM⟩ := Nat.le.dest hN2
    rw [← hM, Nat.add_comm 2 M]; exact Wp_pow g hg M
  have hT2 : 2 ≤ Nof t0 t1 t2 t3 := Nat.le_trans ht (sum_le_nof t0 t1 t2 t3)
  -- residues of t - r
  have cr0 := ru r0 t0
  have cr1 := ru r1 t1
  have cr2 := ru r2 t2
  have cr3 := ru r3 t3
  generalize hu0 : md 6 (t0 + 5 * r0) = u0 at cr0
  generalize hu1 : md 6 (t1 + 5 * r1) = u1 at cr1
  generalize hu2 : md 6 (t2 + 5 * r2) = u2 at cr2
  generalize hu3 : md 6 (t3 + 5 * r3) = u3 at cr3
  have lu : ∀ x y, md 6 (x + 5 * y) < 6 := fun x y => md_lt h6 _
  have zu : ∀ (r t : Nat), (r = 0 → t = 0) → cap3 r = 0 → md 6 (t + 5 * r) = 0 := by
    intro r t z hc
    rw [z (cap3_zero r hc), cap3_zero r hc]; rfl
  have hgm := Gm_mem (cap3 r0) (cap3 r1) (cap3 r2) (cap3 r3) u0 u1 u2 u3 (cap3_lt r0) (cap3_lt r1) (cap3_lt r2) (cap3_lt r3)
    (by rw [← hu0]; exact lu _ _) (by rw [← hu1]; exact lu _ _) (by rw [← hu2]; exact lu _ _) (by rw [← hu3]; exact lu _ _)
    (fun h => by rw [← hu0]; exact zu r0 t0 z0 h) (fun h => by rw [← hu1]; exact zu r1 t1 z1 h)
    (fun h => by rw [← hu2]; exact zu r2 t2 z2 h) (fun h => by rw [← hu3]; exact zu r3 t3 z3 h)
  have nsum : md 6 (Nof u0 u1 u2 u3 + Nof r0 r1 r2 r3) = md 6 (Nof t0 t1 t2 t3) := by
    have e : Nof u0 u1 u2 u3 + Nof r0 r1 r2 r3 = Nof (r0 + u0) (r1 + u1) (r2 + u2) (r3 + u3) := by
      show u0 + u3 + 2 * (u1 + u2) + (r0 + r3 + 2 * (r1 + r2)) = r0 + u0 + (r3 + u3) + 2 * (r1 + u1 + (r2 + u2)); lib_nat
    rw [e]
    exact nof_cong _ _ _ _ _ _ _ _ cr0 cr1 cr2 cr3
  have osum : md 6 (Off r2 r3 + Off u2 u3) = md 6 (Off t2 t3) := by
    have e : Off r2 r3 + Off u2 u3 = Off (r2 + u2) (r3 + u3) := by
      show 4 * r2 + 5 * r3 + (4 * u2 + 5 * u3) = 4 * (r2 + u2) + 5 * (r3 + u3); lib_nat
    rw [e]; exact off_cong _ _ _ _ cr2 cr3
  -- the value of the hypothesis seen from the current state
  have hval : Dpow 1 (Nof u0 u1 u2 u3 % 6) (Dpow 1 (Nof r0 r1 r2 r3) g)
      ((Off r2 r3 % 6 + Oof u2 u3) % 6) = true := by
    rw [← Dpow_add 1 g]
    have pe : Dpow 1 (Nof u0 u1 u2 u3 % 6 + Nof r0 r1 r2 r3) g ((Off r2 r3 % 6 + Oof u2 u3) % 6)
        = Dpow 1 (Nof t0 t1 t2 t3) g ((Off r2 r3 % 6 + Oof u2 u3) % 6) :=
      pow_res2 g hg _ _ (Nat.le_trans hN2 (Nat.le_add_left _ _)) hT2 (by rw [mod6, md_add_l h6]; exact nsum) _
    rw [pe, per_md _ (Dpow_per 1 _ g hg)]
    have po : md 6 ((Off r2 r3 % 6 + Oof u2 u3) % 6) = md 6 (Off t2 t3) := by
      show md 6 ((Off r2 r3 % 6 + (4 * u2 + 5 * u3) % 6) % 6) = _
      rw [mod6, mod6, mod6, md_md h6, md_add_l h6, md_add_r h6]
      exact osum
    rw [po, ← per_md _ (Dpow_per 1 _ g hg)]
    exact hk
  -- the current function is not zero
  have hne : ∃ i, i < 6 ∧ Dpow 1 (Nof r0 r1 r2 r3) g i = true := by
    cases a : anyB 6 (Dpow 1 (Nof r0 r1 r2 r3) g)
    · have z := anyB_false _ 6 a
      have zall : ∀ v, Dpow 1 (Nof r0 r1 r2 r3) g v = false := fun v => by
        rw [per_md _ hF v]; exact z _ (md_lt h6 v)
      rw [pow_false _ zall] at hval
      exact Bool.noConfusion hval
    · exact anyB_get _ 6 a
  have hlt : ∀ x, x % 6 < 6 := fun x => by rw [mod6]; exact md_lt h6 x
  have hv : bit (Dk (msk (Dpow 1 (Nof r0 r1 r2 r3) g)) (Nof u0 u1 u2 u3 % 6)) ((Off r2 r3 % 6 + Oof u2 u3) % 6) = true := by
    rw [Dk_msk _ hF, bit_msk _ _ (hlt _)]; exact hval
  obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, hds, hv'⟩ :=
    win_prop (msk (Dpow 1 (Nof r0 r1 r2 r3) g)) (msk_W _ hW hF hne) (Off r2 r3 % 6) (cap3 r0) (cap3 r1) (cap3 r2) (cap3 r3)
      (hlt _) (cap3_lt r0) (cap3_lt r1) (cap3_lt r2) (cap3_lt r3) (big_cap r0 r1 r2 r3 hr)
      (Nof u0 u1 u2 u3 % 6) (Oof u2 u3) (hlt _) (hlt _) hgm hv
  obtain ⟨e0, he0⟩ := Nat.le.dest (Nat.le_trans hd0 (cap3_le r0))
  obtain ⟨e1, he1⟩ := Nat.le.dest (Nat.le_trans hd1 (cap3_le r1))
  obtain ⟨e2, he2⟩ := Nat.le.dest (Nat.le_trans hd2 (cap3_le r2))
  obtain ⟨e3, he3⟩ := Nat.le.dest (Nat.le_trans hd3 (cap3_le r3))
  refine ⟨d0, d1, d2, d3, e0, e1, e2, e3, he0, he1, he2, he3, hds, ?_⟩
  -- sizes
  have hsplit : d0 + d1 + d2 + d3 + (e0 + e1 + e2 + e3) = r0 + r1 + r2 + r3 := by
    rw [← he0, ← he1, ← he2, ← he3]; lib_nat
  have he3' : 3 ≤ e0 + e1 + e2 + e3 := three_le _ _ hds (by rw [hsplit]; exact hr)
  have hE2 : 2 ≤ Nof e0 e1 e2 e3 := Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3) he3') (sum_le_nof e0 e1 e2 e3)
  have hNd : Nof d0 d1 d2 d3 ≤ 12 := Nat.le_trans (nof_le d0 d1 d2 d3)
    (Nat.le_trans (Nat.mul_le_mul_left 2 hds) (by decide : 2 * 3 ≤ 12))
  obtain ⟨w, hw⟩ := Nat.le.dest hNd
  have hsub : 12 - Nof d0 d1 d2 d3 = w := by rw [← hw, add_sub_l]
  have hOd : Oof d2 d3 ≤ 6 := Nat.le_of_lt (hlt _)
  obtain ⟨w', hw'⟩ := Nat.le.dest hOd
  have hsub' : Off r2 r3 % 6 + 6 - Oof d2 d3 = Off r2 r3 % 6 + w' := by
    rw [← hw', ← Nat.add_assoc, Nat.add_right_comm, add_sub_r]
  rw [hsub, hsub', Dk_msk _ hF, bit_msk _ _ (hlt _), ← Dpow_add 1 g] at hv'
  have hNr : Nof r0 r1 r2 r3 = Nof d0 d1 d2 d3 + Nof e0 e1 e2 e3 := by
    rw [← he0, ← he1, ← he2, ← he3]
    show d0 + e0 + (d3 + e3) + 2 * (d1 + e1 + (d2 + e2)) = d0 + d3 + 2 * (d1 + d2) + (e0 + e3 + 2 * (e1 + e2)); lib_nat
  have hOr : Off r2 r3 = Off d2 d3 + Off e2 e3 := by
    rw [← he2, ← he3]
    show 4 * (d2 + e2) + 5 * (d3 + e3) = 4 * d2 + 5 * d3 + (4 * e2 + 5 * e3); lib_nat
  have pe : Dpow 1 (w % 6 + Nof r0 r1 r2 r3) g ((Off r2 r3 % 6 + w') % 6) = Dpow 1 (Nof e0 e1 e2 e3) g ((Off r2 r3 % 6 + w') % 6) := by
    apply pow_res2 g hg _ _ (Nat.le_trans hN2 (Nat.le_add_left _ _)) hE2
    rw [mod6, md_add_l h6, hNr]
    have e : w + (Nof d0 d1 d2 d3 + Nof e0 e1 e2 e3) = Nof e0 e1 e2 e3 + 6 * 2 := by
      rw [← Nat.add_assoc, Nat.add_comm w, hw]; lib_nat
    rw [e, md_add_mul h6]
  rw [pe, per_md _ (Dpow_per 1 _ g hg)] at hv'
  have po : md 6 ((Off r2 r3 % 6 + w') % 6) = md 6 (Off e2 e3) := by
    rw [mod6, mod6, md_md h6, md_add_l h6, hOr]
    have e : Off d2 d3 + Off e2 e3 + w' = Off d2 d3 + w' + Off e2 e3 := by lib_nat
    rw [e]
    have hw2 : md 6 (Off d2 d3) + w' = 6 := by
      have q : Oof d2 d3 = md 6 (Off d2 d3) := mod6 _
      rw [← q]; exact hw'
    have a1 : md 6 (Off d2 d3 + w') = 0 := by rw [← md_add_l h6, hw2]; rfl
    rw [← md_add_l h6 (Off d2 d3 + w'), a1, Nat.zero_add]
  show Dpow 1 (Nof e0 e1 e2 e3) g (Off e2 e3) = true
  rw [per_md _ (Dpow_per 1 _ g hg), ← po]; exact hv'

end LibAccMixWindow

#print axioms LibAccMixWindow.Off
#print axioms LibAccMixWindow.kap
#print axioms LibAccMixWindow.h6
#print axioms LibAccMixWindow.mod6
#print axioms LibAccMixWindow.nof_split
#print axioms LibAccMixWindow.off_split
#print axioms LibAccMixWindow.nof_cong
#print axioms LibAccMixWindow.off_cong
#print axioms LibAccMixWindow.ru
#print axioms LibAccMixWindow.sum_le_nof
#print axioms LibAccMixWindow.nof_le
#print axioms LibAccMixWindow.pow_res2
#print axioms LibAccMixWindow.pow_false
#print axioms LibAccMixWindow.anyB_false
#print axioms LibAccMixWindow.add_sub_l
#print axioms LibAccMixWindow.add_sub_r
#print axioms LibAccMixWindow.three_le
#print axioms LibAccMixWindow.mix_window
