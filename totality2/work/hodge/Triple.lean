/-
  hodge/Triple.lean — T41 cycle 729 (goal G442): the three-term family [a, h + a, 2h − 2a] is balanced for every
  even m = 2h and every 0 < a < h (numerically: all length-3 balanced lists without m/2 for m ≤ 60 include it).

  Lean 4 core plus hodge/PairBal (not_dv), hodge/InductiveStep (pair_m), hodge/GcdHand (unit_isOdd, parity, div_mod,
  sub_add'), hodge/ModHand (mod_lt', add_mod', add_mul_mod'), hodge/TwistBal (all_fr_intro), lib/Semi (lib_nat).
    odd_form    isOdd t ⇒ t = 2s + 1
    le_dest     m ≤ p ⇒ m + d = p
    triple_bal  0 < a < h  ⇒  [a, h + a, 2h − 2a] balanced for m = 2h
  Proof per unit t (odd): with r = ⟨ta⟩ ≠ h, ⟨t(h+a)⟩ = ⟨r + h⟩, ⟨t(2h−2a)⟩ = m − ⟨2r⟩, and the sum is 3h in both
  cases r < h, r > h.
-/
import hodge.PairBal

namespace Triple
open FTAChain Indecomp HalfGeneral GcdHand ModHand TwistBal PairBal TorsionImage

theorem isOdd_even : ∀ c, isOdd (2 * c) = false
  | 0 => rfl
  | c + 1 => by rw [show 2 * (c + 1) = 2 * c + 2 by lib_nat]; exact isOdd_even c

theorem odd_form (t : Nat) (h : isOdd t = true) : ∃ s, t = 2 * s + 1 := by
  have ⟨c, hc⟩ := parity t
  cases hc with
  | inl e => rw [e, isOdd_even] at h; exact Bool.noConfusion h
  | inr e => exact ⟨c, e⟩

theorem le_dest {m p : Nat} (h : m ≤ p) : ∃ d, m + d = p := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro d hd => exact ⟨d + 1, by rw [← hd]; rfl⟩

theorem triple_bal (h0 a : Nat) (ha0 : 0 < a) (hah : a < h0 + 1) :
    bal ((h0 + 1) + (h0 + 1)) [a, (h0 + 1) + a, ((h0 + 1) + (h0 + 1)) - (a + a)] = true := by
  generalize hH : h0 + 1 = h at hah
  have hpos : 0 < h := by rw [← hH]; exact Nat.succ_pos h0
  have hM : 0 < h + h := Nat.lt_of_lt_of_le hpos (Nat.le_add_right h h)
  have haa : a + a ≤ h + h := Nat.add_le_add (Nat.le_of_lt hah) (Nat.le_of_lt hah)
  generalize hz : (h + h) - (a + a) = z
  have hza : z + (a + a) = h + h := by rw [← hz]; exact sub_add' _ _ haa
  have hz0 : 0 < z := by
    cases z with
    | zero =>
      rw [Nat.zero_add] at hza
      exact absurd hza (Nat.ne_of_lt (Nat.add_lt_add hah hah))
    | succ z => exact Nat.succ_pos z
  have hzm : z < h + h := by
    rw [← hza]; exact Nat.lt_add_of_pos_right (Nat.add_pos_left ha0 a)
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t _ hp
  have hg : Nat.gcd t (h + h) = 1 := Nat.eq_of_beq_eq_true hp
  have ⟨s, hs⟩ := odd_form t (unit_isOdd h t hg)
  have ⟨q, hq⟩ := div_mod (h + h) hM (t * a + 1) (t * a) (Nat.lt_succ_self _)
  generalize hr : (t * a) % (h + h) = r at hq
  have hrm : r < h + h := by rw [← hr]; exact Nat.mod_lt _ hM
  -- ⟨t(h+a)⟩ = ⟨r + h⟩ and ⟨t(a+a)⟩ = ⟨r + r⟩
  have e1 : (t * (h + a)) % (h + h) = (r + h) % (h + h) := by
    have : t * (h + a) = (r + h) + (s + q) * (h + h) := by
      have x1 : t * (h + a) = t * a + t * h := by lib_nat
      rw [x1, hq, hs]; lib_nat
    rw [this]; exact add_mul_mod' _ _ hM _
  have e2 : (t * (a + a)) % (h + h) = (r + r) % (h + h) := by
    have : t * (a + a) = (r + r) + (q + q) * (h + h) := by
      have x1 : t * (a + a) = t * a + t * a := by lib_nat
      rw [x1, hq]; lib_nat
    rw [this]; exact add_mul_mod' _ _ hM _
  -- ⟨tz⟩ + ⟨t(a+a)⟩ = m
  have hm' : ∃ m', h + h = m' + 1 := by
    cases hH; exact ⟨h0 + 1 + h0, rfl⟩
  have ⟨m', hm'e⟩ := hm'
  have pm : (t * z) % (h + h) + (t * (a + a)) % (h + h) = h + h := by
    rw [hm'e] at hza hzm hg ⊢
    exact InductiveStep.pair_m m' t z (a + a) hza (not_dv m' t z hg hz0 hzm)
  rw [e2] at pm
  have hu : (t * z) % (h + h) < h + h := Nat.mod_lt _ hM
  show Nat.beq ((t * a) % (h + h) + ((t * (h + a)) % (h + h) + ((t * z) % (h + h) + 0))
      + ((t * a) % (h + h) + ((t * (h + a)) % (h + h) + ((t * z) % (h + h) + 0)))) (3 * (h + h)) = true
  rw [e1, hr]
  generalize (t * z) % (h + h) = u at pm hu ⊢
  cases Nat.lt_or_ge r h with
  | inl lt =>
    have a1 : (r + h) % (h + h) = r + h := mod_lt' _ _ (Nat.add_lt_add_right lt h)
    have a2 : (r + r) % (h + h) = r + r := mod_lt' _ _ (Nat.add_lt_add lt lt)
    rw [a1]; rw [a2] at pm
    have x : r + (r + h + (u + 0)) + (r + (r + h + (u + 0))) = (u + (r + r)) + (u + (r + r)) + (h + h) := by lib_nat
    rw [x, pm]
    have y : h + h + (h + h) + (h + h) = 3 * (h + h) := by lib_nat
    rw [y]; exact beq_self _
  | inr ge =>
    have ⟨e, he⟩ := le_dest ge
    rw [← he] at hrm ⊢; rw [← he] at pm
    cases e with
    | zero =>
      have a2 : (h + 0 + (h + 0)) % (h + h) = 0 := by
        rw [show h + 0 + (h + 0) = 0 + (h + h) by lib_nat, add_mod' _ _ hM]; rfl
      rw [a2, Nat.add_zero] at pm
      rw [pm] at hu; exact absurd hu (Nat.lt_irrefl _)
    | succ e =>
      have elt : e + 1 < h := by
        have : h + (e + 1) < h + h := hrm
        exact Nat.lt_of_add_lt_add_left this
      have a1 : (h + (e + 1) + h) % (h + h) = e + 1 := by
        rw [show h + (e + 1) + h = (e + 1) + (h + h) by lib_nat, add_mod' _ _ hM]
        exact mod_lt' _ _ (Nat.lt_of_lt_of_le elt (Nat.le_add_right h h))
      have a2 : (h + (e + 1) + (h + (e + 1))) % (h + h) = (e + 1) + (e + 1) := by
        rw [show h + (e + 1) + (h + (e + 1)) = ((e + 1) + (e + 1)) + (h + h) by lib_nat, add_mod' _ _ hM]
        exact mod_lt' _ _ (Nat.add_lt_add elt elt)
      rw [a1]; rw [a2] at pm
      have x : h + (e + 1) + (e + 1 + (u + 0)) + (h + (e + 1) + (e + 1 + (u + 0)))
          = (u + ((e + 1) + (e + 1))) + (u + ((e + 1) + (e + 1))) + (h + h) := by lib_nat
      rw [x, pm]
      have y : h + h + (h + h) + (h + h) = 3 * (h + h) := by lib_nat
      rw [y]; exact beq_self _

end Triple

#print axioms Triple.isOdd_even
#print axioms Triple.odd_form
#print axioms Triple.le_dest
#print axioms Triple.triple_bal
