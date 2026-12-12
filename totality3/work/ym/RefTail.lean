/-
  ym/RefTail — T45, G78g route (B): the tail data of a route (B) reference M′ = refL h N0 r E for RungB.rung_B /
  RungFull.rung_of_cert: with z = zB r E and T = E − N0, the ratio relation M′_{n+1} = z_n·M′_n for n ≥ N0,
  z ≥ 0, z ≠ 0 before the end, z nonincreasing, the VV equality, and z_E = 0. Lean 4 core only, no axioms.
-/
import ym.RefB

namespace RefTail

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the ratio relation of the reference beyond the junction (also past the end, where both sides vanish) -/
theorem ref_ratio (h : Nat → R) (N0 : Nat) (r : R) (E n : Nat) (hn : N0 ≤ n) :
    co K (RefB.refL K O F h N0 r E) (n + 1) = K.mul (RefB.zB K O F r E n) (co K (RefB.refL K O F h N0 r E) n) := by
  cases Nat.lt_or_ge n E with
  | inl hl =>
    rw [RefB.co_refL K O F h N0 r E (n + 1) hl, RefB.co_refL K O F h N0 r E n (Nat.le_of_lt hl),
      RefB.valB_tail K O F h N0 r E n hn]
  | inr hg =>
    rw [RefB.co_refL_out K O F h N0 r E (n + 1) (Nat.lt_succ_of_le hg), RefB.zB_ge K O F r E n hg]
    exact (by lib_ring : K.zero = K.mul K.zero (co K (RefB.refL K O F h N0 r E) n))

/-- z is nonnegative everywhere and nonzero before the end (positive denominators, r > 0) -/
theorem z_pos (h10 : K.one ≠ K.zero) (r : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero) (E m : Nat) :
    O.le K.zero (RefB.zB K O F r E m) ∧ (m < E → RefB.zB K O F r E m ≠ K.zero) := by
  cases Nat.lt_or_ge m E with
  | inl hl =>
    have p := RefB.pairB_pos K O F h10 r hr hrn hd hdn (E - 1 - m)
    unfold RefB.zB
    rw [if_pos hl]
    exact ⟨p.1, fun _ => p.2⟩
  | inr hg =>
    rw [RefB.zB_ge K O F r E m hg]
    exact ⟨O.le_refl _, fun h' => absurd (Nat.lt_of_lt_of_le h' hg) (Nat.lt_irrefl _)⟩

/-- z decreases on [·, E]: by backward induction from the end (TailShoot.ref_dec) -/
theorem z_dec (h10 : K.one ≠ K.zero) (r : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero) (E : Nat) :
    ∀ d m, m + d + 2 = E → O.le (RefB.zB K O F r E (m + 1)) (RefB.zB K O F r E m)
  | 0, m, hm => by
    have hZ := RefB.zB_vv K O F r E m (Nat.le_of_eq hm) hdn
    have c0 : RefB.zB K O F r E (m + 2) = K.zero := RefB.zB_ge K O F r E (m + 2) (Nat.le_of_eq hm.symm)
    exact TailShoot.ref_dec K O _ _ _ (z_pos K O F h10 r hr hrn hd hdn E m).1 (z_pos K O F h10 r hr hrn hd hdn E (m + 1)).1
      (by rw [c0]; exact (z_pos K O F h10 r hr hrn hd hdn E (m + 1)).1) hZ
  | d + 1, m, hm => by
    have hm' : m + 1 + d + 2 = E := by rw [← hm]; lib_nat
    have ih := z_dec h10 r hr hrn hd hdn E d (m + 1) hm'
    have hZ := RefB.zB_vv K O F r E m (by rw [← hm]; lib_nat_le) hdn
    exact TailShoot.ref_dec K O _ _ _ (z_pos K O F h10 r hr hrn hd hdn E m).1 (z_pos K O F h10 r hr hrn hd hdn E (m + 1)).1
      (by rw [show m + 2 = m + 1 + 1 from rfl]; exact ih) hZ

/-- z nonincreasing up to the end: z_{m+1} ≤ z_m for m + 1 ≤ E -/
theorem z_dec_le (h10 : K.one ≠ K.zero) (r : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hd : ∀ k, O.le K.zero (RefB.den K O F r k)) (hdn : ∀ k, RefB.den K O F r k ≠ K.zero) (E m : Nat)
    (hm : m + 1 ≤ E) : O.le (RefB.zB K O F r E (m + 1)) (RefB.zB K O F r E m) := by
  cases Nat.lt_or_ge (m + 1) E with
  | inl hl =>
    obtain ⟨d, hd'⟩ := LibNatSub.le_ex (Nat.succ_le_of_lt hl)
    exact z_dec K O F h10 r hr hrn hd hdn E d m (by rw [hd']; lib_nat)
  | inr hg =>
    rw [RefB.zB_ge K O F r E (m + 1) hg]
    exact (z_pos K O F h10 r hr hrn hd hdn E m).1

end RefTail

#print axioms RefTail.ref_ratio
#print axioms RefTail.z_pos
#print axioms RefTail.z_dec
#print axioms RefTail.z_dec_le
