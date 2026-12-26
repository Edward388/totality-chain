/-
  lib/acc/AccTop6.lean — T46 shared library, P vs NP cell 5' (round 654). **A MOD_6 top gate over an additive sum
  cannot follow the second count bit on ten free inputs.** Group the free inputs by their weight residue mod 6
  (c_i inputs of weight i). If a table h satisfies h((base + sum_i i k_i) mod 6) = bit1 (cnt0 + sum_i k_i) for every
  choice of k_i <= c_i inputs switched on, then c_0 + ... + c_5 < 10 (top6_ten). Proof: a zero-sum choice of size
  not 0 mod 4 among seven of the inputs (AccZ6Zs7.zs7) shifts the count by K, K not 0 mod 4, without moving the
  top sum, and among 0..3 further inputs some shift changes bit 1 (shift4).
  Lean 4 core only, proofs by hand and by decide, no axioms.
-/
import lib.acc.AccZ6Zs7
import lib.acc.AccB2Mod4
import lib.NatModBridge
namespace LibAccTop6
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccZ6Zs7 (anyR allR anyR_spec allR_spec and_l and_r)
open LibMod (md)

theorem le_cancel : ∀ (a d b : Nat), a + d ≤ a + b → d ≤ b
  | 0, d, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, d, b, h => by
    rw [show a + 1 + d = (a + d) + 1 by lib_nat, show a + 1 + b = (a + b) + 1 by lib_nat] at h
    exact le_cancel a d b (Nat.le_of_succ_le_succ h)

/-- Splitting a target below a sum of two. -/
theorem split2 (a b m : Nat) (h : m ≤ a + b) : ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ a' + b' = m := by
  cases Nat.lt_or_ge m a with
  | inl hl => exact ⟨m, 0, Nat.le_of_lt hl, Nat.zero_le b, rfl⟩
  | inr hge =>
    obtain ⟨d, hd⟩ := Nat.le.dest hge
    refine ⟨a, d, Nat.le_refl a, ?_, hd⟩
    rw [← hd] at h
    exact le_cancel a d b h

def tot (k0 k1 k2 k3 k4 k5 : Nat) : Nat := k0 + k1 + k2 + k3 + k4 + k5
def ws (_k0 k1 k2 k3 k4 k5 : Nat) : Nat := k1 + 2*k2 + 3*k3 + 4*k4 + 5*k5

/-- Choosing m of the grouped inputs, m at most the total. -/
theorem sel6 (c0 c1 c2 c3 c4 c5 m : Nat) (h : m ≤ tot c0 c1 c2 c3 c4 c5) :
    ∃ a0 a1 a2 a3 a4 a5, a0 ≤ c0 ∧ a1 ≤ c1 ∧ a2 ≤ c2 ∧ a3 ≤ c3 ∧ a4 ≤ c4 ∧ a5 ≤ c5 ∧
      tot a0 a1 a2 a3 a4 a5 = m := by
  obtain ⟨r4, a5, h4, h5, e5⟩ := split2 _ _ m h
  obtain ⟨r3, a4, h3, h4', e4⟩ := split2 _ _ r4 h4
  obtain ⟨r2, a3, h2, h3', e3⟩ := split2 _ _ r3 h3
  obtain ⟨r1, a2, h1, h2', e2⟩ := split2 _ _ r2 h2
  obtain ⟨a0, a1, h0, h1', e1⟩ := split2 _ _ r1 h1
  refine ⟨a0, a1, a2, a3, a4, a5, h0, h1', h2', h3', h4', h5, ?_⟩
  show a0 + a1 + a2 + a3 + a4 + a5 = m
  rw [e1, e2, e3, e4, e5]

def chk4 : Bool := allR 4 fun a => allR 3 fun K => anyR 4 fun m => bit1 (a + m) != bit1 (a + m + (K + 1))

theorem chk4_true : chk4 = true := by decide

theorem bit1_red (a m K : Nat) : bit1 (a + m + K) = bit1 (md 4 a + m + md 4 K) := by
  have ha := LibMod.spec 4 a
  have hk := LibMod.spec 4 K
  have e : a + m + K = 4 * (LibMod.dv 4 a + LibMod.dv 4 K) + (md 4 a + m + md 4 K) := by
    have e2 : a + m + K = (4 * LibMod.dv 4 a + md 4 a) + m + (4 * LibMod.dv 4 K + md 4 K) := by
      rw [← ha, ← hk]
    rw [e2]; lib_nat
  rw [e, LibAccB2Mod4.bit1_add4]

theorem bit1_red0 (a m : Nat) : bit1 (a + m) = bit1 (md 4 a + m) := by
  have h := bit1_red a m 0
  rw [Nat.add_zero, show md 4 0 = 0 from rfl, Nat.add_zero] at h
  exact h

theorem ne_of_bne (x y : Bool) (h : (x != y) = true) : x ≠ y := by
  intro e; rw [e] at h; cases y <;> exact Bool.noConfusion h

/-- **A shift by K, K not 0 mod 4, changes bit 1 somewhere among four consecutive counts.** -/
theorem shift4 (a K : Nat) (hK : md 4 K ≠ 0) : ∃ m, m < 4 ∧ bit1 (a + m) ≠ bit1 (a + m + K) := by
  have ha : md 4 a < 4 := LibMod.md_lt (Nat.succ_pos 3) a
  have hk : md 4 K < 4 := LibMod.md_lt (Nat.succ_pos 3) K
  obtain ⟨K', hK'⟩ : ∃ K', md 4 K = K' + 1 := by
    cases hm : md 4 K with
    | zero => exact absurd hm hK
    | succ j => exact ⟨j, rfl⟩
  have hK'3 : K' < 3 := by rw [hK'] at hk; exact Nat.lt_of_succ_lt_succ hk
  obtain ⟨m, hm, hb⟩ := anyR_spec _ _ (allR_spec _ _ (allR_spec _ _ chk4_true (md 4 a) ha) K' hK'3)
  refine ⟨m, hm, ?_⟩
  rw [bit1_red a m K, bit1_red0 a m, hK']
  exact ne_of_bne _ _ hb

theorem md6_shift (X Y : Nat) (h : md 6 Y = 0) : md 6 (X + Y) = md 6 X := by
  rw [← LibMod.md_add_r (Nat.succ_pos 5) X Y, h, Nat.add_zero]

/-- **Ten free inputs (grouped by weight residue) defeat any MOD_6 top table for the second count bit.** -/
theorem top6_ten (c0 c1 c2 c3 c4 c5 base cnt0 : Nat) (h : Nat → Bool)
    (H : ∀ k0 k1 k2 k3 k4 k5, k0 ≤ c0 → k1 ≤ c1 → k2 ≤ c2 → k3 ≤ c3 → k4 ≤ c4 → k5 ≤ c5 →
      h (md 6 (base + ws k0 k1 k2 k3 k4 k5)) = bit1 (cnt0 + tot k0 k1 k2 k3 k4 k5)) :
    tot c0 c1 c2 c3 c4 c5 < 10 := by
  cases Nat.lt_or_ge (tot c0 c1 c2 c3 c4 c5) 10 with
  | inl hl => exact hl
  | inr hge =>
    exfalso
    have h7 : 7 ≤ tot c0 c1 c2 c3 c4 c5 := Nat.le_trans (by decide) hge
    obtain ⟨a0, a1, a2, a3, a4, a5, ha0, ha1, ha2, ha3, ha4, ha5, hat⟩ := sel6 _ _ _ _ _ _ 7 h7
    obtain ⟨e0, he0⟩ := Nat.le.dest ha0
    obtain ⟨e1, he1⟩ := Nat.le.dest ha1
    obtain ⟨e2, he2⟩ := Nat.le.dest ha2
    obtain ⟨e3, he3⟩ := Nat.le.dest ha3
    obtain ⟨e4, he4⟩ := Nat.le.dest ha4
    obtain ⟨e5, he5⟩ := Nat.le.dest ha5
    have htot : tot c0 c1 c2 c3 c4 c5 = 7 + tot e0 e1 e2 e3 e4 e5 := by
      rw [← he0, ← he1, ← he2, ← he3, ← he4, ← he5, ← hat]; unfold tot; lib_nat
    have he3' : 3 ≤ tot e0 e1 e2 e3 e4 e5 := by
      rw [htot] at hge
      exact le_cancel 7 3 _ hge
    obtain ⟨k0, k1, k2, k3, k4, k5, hk0, hk1, hk2, hk3, hk4, hk5, hz, hs⟩ := LibAccZ6Zs7.zs7 a0 a1 a2 a3 a4 a5 hat
    have hz' : md 6 (ws k0 k1 k2 k3 k4 k5) = 0 := by
      rw [← LibNatMod.mod_eq_md (Nat.succ_pos 5)]; exact hz
    have hs' : md 4 (tot k0 k1 k2 k3 k4 k5) ≠ 0 := by
      rw [← LibNatMod.mod_eq_md (Nat.succ_pos 3)]; exact hs
    obtain ⟨m, hm, hb⟩ := shift4 cnt0 (tot k0 k1 k2 k3 k4 k5) hs'
    have hm3 : m ≤ tot e0 e1 e2 e3 e4 e5 := Nat.le_trans (Nat.le_of_lt_succ hm) he3'
    obtain ⟨u0, u1, u2, u3, u4, u5, hu0, hu1, hu2, hu3, hu4, hu5, hut⟩ := sel6 _ _ _ _ _ _ m hm3
    have b1 := H u0 u1 u2 u3 u4 u5
      (Nat.le_trans hu0 (by rw [← he0]; exact LibMod.le_add_l e0 a0))
      (Nat.le_trans hu1 (by rw [← he1]; exact LibMod.le_add_l e1 a1))
      (Nat.le_trans hu2 (by rw [← he2]; exact LibMod.le_add_l e2 a2))
      (Nat.le_trans hu3 (by rw [← he3]; exact LibMod.le_add_l e3 a3))
      (Nat.le_trans hu4 (by rw [← he4]; exact LibMod.le_add_l e4 a4))
      (Nat.le_trans hu5 (by rw [← he5]; exact LibMod.le_add_l e5 a5))
    have b2 := H (u0 + k0) (u1 + k1) (u2 + k2) (u3 + k3) (u4 + k4) (u5 + k5)
      (by rw [← he0, Nat.add_comm a0]; exact Nat.add_le_add hu0 hk0)
      (by rw [← he1, Nat.add_comm a1]; exact Nat.add_le_add hu1 hk1)
      (by rw [← he2, Nat.add_comm a2]; exact Nat.add_le_add hu2 hk2)
      (by rw [← he3, Nat.add_comm a3]; exact Nat.add_le_add hu3 hk3)
      (by rw [← he4, Nat.add_comm a4]; exact Nat.add_le_add hu4 hk4)
      (by rw [← he5, Nat.add_comm a5]; exact Nat.add_le_add hu5 hk5)
    have ew : base + ws (u0 + k0) (u1 + k1) (u2 + k2) (u3 + k3) (u4 + k4) (u5 + k5)
        = (base + ws u0 u1 u2 u3 u4 u5) + ws k0 k1 k2 k3 k4 k5 := by unfold ws; lib_nat
    have et : cnt0 + tot (u0 + k0) (u1 + k1) (u2 + k2) (u3 + k3) (u4 + k4) (u5 + k5)
        = cnt0 + tot u0 u1 u2 u3 u4 u5 + tot k0 k1 k2 k3 k4 k5 := by unfold tot; lib_nat
    rw [ew, md6_shift _ _ hz', b1, et, hut] at b2
    exact hb b2

end LibAccTop6

#print axioms LibAccTop6.le_cancel
#print axioms LibAccTop6.split2
#print axioms LibAccTop6.tot
#print axioms LibAccTop6.ws
#print axioms LibAccTop6.sel6
#print axioms LibAccTop6.chk4
#print axioms LibAccTop6.chk4_true
#print axioms LibAccTop6.bit1_red
#print axioms LibAccTop6.bit1_red0
#print axioms LibAccTop6.ne_of_bne
#print axioms LibAccTop6.shift4
#print axioms LibAccTop6.md6_shift
#print axioms LibAccTop6.top6_ten
