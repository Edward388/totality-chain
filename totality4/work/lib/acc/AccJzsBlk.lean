/-
  lib/acc/AccJzsBlk.lean — T46 shared library, P vs NP cell 5' (round 1267, ladder J4/J5: signed blocks).
  Among m2 + 2 consecutive 0/1 vectors of F_2^m2 (plus a constant coordinate) there is a nonempty 0/1 block
  whose sum is 0 mod 2 on every coordinate (ok_blk, bc_sum, bc_nz; via dep_modp), so its size is even (sz_even).
  Flipping one member when the size is 0 mod 4 gives signs with (plus count) = (minus count) + 2 mod 4 (blk_sign).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOddDep
namespace LibAccJzsBlk
open LibMod (md md_add md_mul_l md_mul_r md_lt md_md)
open LibAccCoverB (sumN)
open LibAccOddCore (anyN anyN_true anyN_false)
open LibAccF3Span (allN allN_true allN_of three_pos)
open LibAccCode3 (dec enc dec_enc dec_lt enc_lt)
open LibAccGramF2 (two_pos natS_rng)
open LibAccTernPar (sum_congr)

/-- Data of chunk o: the F_2 vectors r2 (o + p) with an extra constant coordinate m2 equal to 1. -/
def r2c (r2 : Nat → Nat → Nat) (m2 : Nat) (i t : Nat) : Nat := cond (Nat.beq t m2) 1 (r2 i t)

/-- Code e gives a nonzero 0/1 vector c on m2 + 2 positions with sum c p * r2c (o + p) = 0 mod 2 on m2 + 1 coordinates. -/
def okB (r2 : Nat → Nat → Nat) (m2 o e : Nat) : Bool :=
  allN (fun p => Nat.blt (dec e p) 2) (m2 + 2) && anyN (fun p => !Nat.beq (dec e p) 0) (m2 + 2) &&
    allN (fun t => Nat.beq (md 2 (sumN (fun p => dec e p * r2c r2 m2 (o + p) t) (m2 + 2))) 0) (m2 + 1)

def blkE (r2 : Nat → Nat → Nat) (m2 o : Nat) : Nat :=
  LibAccSpanLe.fnd (fun e => cond (okB r2 m2 o e) 1 0) 1 (3 ^ (m2 + 2))

def bc (r2 : Nat → Nat → Nat) (m2 o p : Nat) : Nat := dec (blkE r2 m2 o) p

theorem and3 {a b c : Bool} (h : (a && b && c) = true) : a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> first | exact ⟨rfl, rfl, rfl⟩ | exact Bool.noConfusion h

theorem lt2_of (x : Nat) (h : x < 2) : md 3 x = x := LibMod.md_of_lt three_pos (Nat.lt_succ_of_lt h)

theorem ok_blk (r2 : Nat → Nat → Nat) (m2 o : Nat) : okB r2 m2 o (blkE r2 m2 o) = true := by
  obtain ⟨c, hc2, ⟨i0, hi0, hc0⟩, hdep⟩ := LibAccDepModP.dep_modp 1 (Nat.le_refl 1) LibAccBBR.prime1_one (m2 + 1)
    (fun p t => r2c r2 m2 (o + p) t)
  have hdc : ∀ p, p < m2 + 2 → dec (enc c (m2 + 2)) p = c p := fun p hp => by
    rw [dec_enc (m2 + 2) c p hp]; exact lt2_of (c p) (hc2 p)
  have hok : okB r2 m2 o (enc c (m2 + 2)) = true := by
    unfold okB
    rw [allN_of _ (m2 + 2) (fun p hp => by
      show Nat.blt (dec (enc c (m2 + 2)) p) 2 = true
      rw [hdc p hp]; exact Nat.ble_eq_true_of_le (hc2 p))]
    have h2 : anyN (fun p => !Nat.beq (dec (enc c (m2 + 2)) p) 0) (m2 + 2) = true := by
      cases ha : anyN (fun p => !Nat.beq (dec (enc c (m2 + 2)) p) 0) (m2 + 2)
      · have := anyN_false _ _ ha i0 hi0
        rw [hdc i0 hi0, LibAccTypeWiresN.beq_ne hc0] at this
        exact Bool.noConfusion this
      · rfl
    rw [h2, allN_of _ (m2 + 1) (fun t ht => by
      show Nat.beq (md 2 (sumN (fun p => dec (enc c (m2 + 2)) p * r2c r2 m2 (o + p) t) (m2 + 2))) 0 = true
      rw [sum_congr _ (fun p => c p * r2c r2 m2 (o + p) t) (m2 + 2) (fun p hp => by rw [hdc p hp]), ← natS_rng]
      rw [hdep t ht]; rfl)]
    rfl
  have hs := (LibAccSpanLe.fnd_spec (fun e => cond (okB r2 m2 o e) 1 0) 1 (3 ^ (m2 + 2))
    ⟨enc c (m2 + 2), enc_lt _ c, by show cond (okB r2 m2 o (enc c (m2 + 2))) 1 0 = 1; rw [hok]; rfl⟩).2
  cases hb : okB r2 m2 o (blkE r2 m2 o)
  · unfold blkE at hb; rw [hb] at hs; exact Nat.noConfusion hs
  · rfl

theorem bc_lt (r2 : Nat → Nat → Nat) (m2 o p : Nat) (hp : p < m2 + 2) : bc r2 m2 o p < 2 :=
  Nat.le_of_ble_eq_true (allN_true _ _ (and3 (ok_blk r2 m2 o)).1 p hp)

theorem bc_nz (r2 : Nat → Nat → Nat) (m2 o : Nat) : ∃ p, p < m2 + 2 ∧ bc r2 m2 o p ≠ 0 := by
  obtain ⟨p, hp, e⟩ := anyN_true _ _ (and3 (ok_blk r2 m2 o)).2.1
  refine ⟨p, hp, fun h => ?_⟩
  have e' : (!Nat.beq (bc r2 m2 o p) 0) = true := e
  rw [h] at e'
  exact Bool.noConfusion e'

theorem bc_sum (r2 : Nat → Nat → Nat) (m2 o t : Nat) (ht : t < m2 + 1) :
    md 2 (sumN (fun p => bc r2 m2 o p * r2c r2 m2 (o + p) t) (m2 + 2)) = 0 :=
  LibMod.beq_true (allN_true _ _ (and3 (ok_blk r2 m2 o)).2.2 t ht)

/-- Size of block o. -/
def sz (r2 : Nat → Nat → Nat) (m2 o : Nat) : Nat := sumN (fun p => bc r2 m2 o p) (m2 + 2)

/-- A member of block o. -/
def p0 (r2 : Nat → Nat → Nat) (m2 o : Nat) : Nat := LibAccSpanLe.fnd (fun p => bc r2 m2 o p) 1 (m2 + 2)

def fl (r2 : Nat → Nat → Nat) (m2 o : Nat) : Bool := Nat.beq (md 4 (sz r2 m2 o)) 0

/-- 1 at the flipped member (only when the block size is 0 mod 4). -/
def flI (r2 : Nat → Nat → Nat) (m2 o p : Nat) : Nat := cond (fl r2 m2 o && Nat.beq p (p0 r2 m2 o)) 1 0

/-- Members with sign +1 and with sign -1. -/
def pI (r2 : Nat → Nat → Nat) (m2 o p : Nat) : Nat := bc r2 m2 o p * (1 - flI r2 m2 o p)
def mI (r2 : Nat → Nat → Nat) (m2 o p : Nat) : Nat := bc r2 m2 o p * flI r2 m2 o p

theorem four_pos : 0 < 4 := Nat.zero_lt_succ 3

theorem sz_even (r2 : Nat → Nat → Nat) (m2 o : Nat) : md 2 (sz r2 m2 o) = 0 := by
  have h := bc_sum r2 m2 o m2 (Nat.lt_succ_self m2)
  rw [sum_congr _ (fun p => bc r2 m2 o p) (m2 + 2) (fun p _ => by
    show bc r2 m2 o p * cond (Nat.beq m2 m2) 1 (r2 (o + p) m2) = bc r2 m2 o p
    rw [LibMod.beq_self]; exact Nat.mul_one _)] at h
  exact h

theorem bc_p0 (r2 : Nat → Nat → Nat) (m2 o : Nat) : p0 r2 m2 o < m2 + 2 ∧ bc r2 m2 o (p0 r2 m2 o) = 1 := by
  obtain ⟨p, hp, hne⟩ := bc_nz r2 m2 o
  have h1 : bc r2 m2 o p = 1 := LibAccGramF2.one_of _ (bc_lt r2 m2 o p hp) hne
  exact LibAccSpanLe.fnd_spec (fun p => bc r2 m2 o p) 1 (m2 + 2) ⟨p, hp, h1⟩

theorem zero_part (f : Nat → Nat) (q : Nat) (b : Bool) : ∀ n : Nat, n ≤ q → sumN (fun p => f p * cond (b && Nat.beq p q) 1 0) n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sumN (fun p => f p * cond (b && Nat.beq p q) 1 0) n + f n * cond (b && Nat.beq n q) 1 0 = 0
    rw [zero_part f q b n (Nat.le_trans (Nat.le_succ n) h), LibAccTypeWiresN.beq_ne (Nat.ne_of_lt (show n < q from h))]
    cases b <;> rfl

theorem sum_cond1 (f : Nat → Nat) (q : Nat) (b : Bool) : ∀ n : Nat, q < n →
    sumN (fun p => f p * cond (b && Nat.beq p q) 1 0) n = cond b (f q) 0
  | 0, h => absurd h (Nat.not_lt_zero q)
  | n + 1, h => by
    show sumN (fun p => f p * cond (b && Nat.beq p q) 1 0) n + f n * cond (b && Nat.beq n q) 1 0 = cond b (f q) 0
    cases Nat.lt_or_ge q n with
    | inl l =>
      rw [sum_cond1 f q b n l, LibAccTypeWiresN.beq_ne (Nat.ne_of_gt l)]
      cases b <;> rfl
    | inr g =>
      have e : q = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [← e, LibMod.beq_self, zero_part f q b q (Nat.le_refl q)]
      cases b
      · show 0 + f q * 0 = 0; rw [Nat.mul_zero]
      · show 0 + f q * 1 = f q; rw [Nat.mul_one, Nat.zero_add]

theorem flI_le (r2 : Nat → Nat → Nat) (m2 o p : Nat) : flI r2 m2 o p ≤ 1 := by
  unfold flI; cases (fl r2 m2 o && Nat.beq p (p0 r2 m2 o)) <;> decide

theorem pm_sum (r2 : Nat → Nat → Nat) (m2 o : Nat) :
    sumN (pI r2 m2 o) (m2 + 2) + sumN (mI r2 m2 o) (m2 + 2) = sz r2 m2 o := by
  unfold sz
  rw [← LibAccCoverB.sum_add]
  exact sum_congr _ _ (m2 + 2) (fun p _ => by
    show bc r2 m2 o p * (1 - flI r2 m2 o p) + bc r2 m2 o p * flI r2 m2 o p = bc r2 m2 o p
    have hf := flI_le r2 m2 o p
    generalize flI r2 m2 o p = f at hf
    match f, hf with
    | 0, _ => show bc r2 m2 o p * 1 + bc r2 m2 o p * 0 = bc r2 m2 o p; rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    | 1, _ => show bc r2 m2 o p * 0 + bc r2 m2 o p * 1 = bc r2 m2 o p; rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]
    | k + 2, hf => exact absurd (Nat.le_of_succ_le_succ hf) (Nat.not_succ_le_zero k))

theorem m_sum (r2 : Nat → Nat → Nat) (m2 o : Nat) : sumN (mI r2 m2 o) (m2 + 2) = cond (fl r2 m2 o) 1 0 := by
  have h := sum_cond1 (bc r2 m2 o) (p0 r2 m2 o) (fl r2 m2 o) (m2 + 2) (bc_p0 r2 m2 o).1
  rw [(bc_p0 r2 m2 o).2] at h
  exact h

theorem even4 (x : Nat) (h : md 2 x = 0) : md 4 x = 0 ∨ md 4 x = 2 := by
  have e := LibMod.spec 4 x
  have hr := md_lt four_pos x
  generalize md 4 x = r at *
  generalize LibMod.dv 4 x = q at *
  rw [e, show 4 * q + r = r + 2 * (2 * q) by lib_nat, LibMod.md_add_mul two_pos] at h
  match r, hr, h with
  | 0, _, _ => exact Or.inl rfl
  | 1, _, h => exact absurd h (by decide)
  | 2, _, _ => exact Or.inr rfl
  | 3, _, h => exact absurd h (by decide)
  | k + 4, hr, _ => exact absurd (Nat.lt_of_add_lt_add_right (show k + 4 < 0 + 4 from hr)) (Nat.not_lt_zero k)

/-- **blk_sign.** In every block, (number of +1 members) = (number of -1 members) + 2 mod 4. -/
theorem blk_sign (r2 : Nat → Nat → Nat) (m2 o : Nat) :
    md 4 (sumN (pI r2 m2 o) (m2 + 2)) = md 4 (sumN (mI r2 m2 o) (m2 + 2) + 2) := by
  have hs := pm_sum r2 m2 o
  rw [m_sum] at hs ⊢
  have hev := even4 _ (sz_even r2 m2 o)
  unfold fl at hs ⊢
  generalize sumN (pI r2 m2 o) (m2 + 2) = P at hs
  generalize sz r2 m2 o = S at hs hev
  cases hev with
  | inl h0 =>
    rw [h0, LibMod.beq_self] at hs ⊢
    show md 4 P = md 4 3
    have : md 4 (P + 1) = 0 := hs ▸ h0
    rw [show (3 : Nat) = 3 from rfl]
    have hp := md_lt four_pos P
    rw [← LibMod.md_add_l four_pos] at this
    generalize md 4 P = y at *
    match y, hp, this with
    | 0, _, h => exact absurd h (by decide)
    | 1, _, h => exact absurd h (by decide)
    | 2, _, h => exact absurd h (by decide)
    | 3, _, _ => rfl
    | k + 4, hp, _ => exact absurd (Nat.lt_of_add_lt_add_right (show k + 4 < 0 + 4 from hp)) (Nat.not_lt_zero k)
  | inr h2 =>
    rw [h2] at hs ⊢
    show md 4 P = md 4 (0 + 2)
    rw [show Nat.beq 2 0 = false from rfl] at hs
    have e : P = S := (Nat.add_zero P).symm.trans hs
    rw [e, h2]; rfl

end LibAccJzsBlk

#print axioms LibAccJzsBlk.and3
#print axioms LibAccJzsBlk.lt2_of
#print axioms LibAccJzsBlk.ok_blk
#print axioms LibAccJzsBlk.bc_lt
#print axioms LibAccJzsBlk.bc_nz
#print axioms LibAccJzsBlk.bc_sum
#print axioms LibAccJzsBlk.four_pos
#print axioms LibAccJzsBlk.sz_even
#print axioms LibAccJzsBlk.bc_p0
#print axioms LibAccJzsBlk.zero_part
#print axioms LibAccJzsBlk.sum_cond1
#print axioms LibAccJzsBlk.flI_le
#print axioms LibAccJzsBlk.pm_sum
#print axioms LibAccJzsBlk.m_sum
#print axioms LibAccJzsBlk.even4
#print axioms LibAccJzsBlk.blk_sign
