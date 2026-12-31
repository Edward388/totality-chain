/-
  lib/acc/AccBlkFun.lean — T46 shared library (P vs NP cell 5' round 1711, wires-to-gates reduction: block functions).
  Any Boolean function of R input bits is computed by two layers of ACC gates of modulus M once (R+1)^2 <= M: the first
  layer has one gate per pattern p < 2^R with weight 1 on the ones of p and weight R+1 on its zeros, and tests whether
  the sum mod M equals the number of ones of p (pat_iff: this happens exactly when the input is p); the second layer
  adds the pattern gates with f p = true and tests for nonzero (blk_fun). All gates are AccG M (blk_acc). This is the
  step of LibAccW60Pow.wires_to_gates that replaces a small gate seeing one free W5 block (R = 25) by 2^25 + 1 AccG
  gates in depth 2.
    gs_add, gs_mul, gs_le, add0, gs_zero, gs_zero_of, gs_bI_le, add_lc, term_split, bit_split, cnt, pat_iff, md_small,
    enc_congr, enc_dec, match_iff, gs_one, blk_fun, blk_acc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAkOracle

namespace LibAccBlkFun
set_option autoImplicit false
open LibMod (md md_unique)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Split (bI)
open LibAccW5SplitG (layG upG AccG)
open LibAccAkOracle (enc dec dec_enc pow2_pos)

theorem gs_add (f g : Nat → Nat) : ∀ N, gsum (fun t => f t + g t) N = gsum f N + gsum g N
  | 0 => rfl
  | N + 1 => by
    show gsum (fun t => f t + g t) N + (f N + g N) = (gsum f N + f N) + (gsum g N + g N)
    rw [gs_add f g N]
    generalize gsum f N = a
    generalize gsum g N = c
    generalize f N = u
    generalize g N = v
    lib_nat

theorem gs_mul (c : Nat) (f : Nat → Nat) : ∀ N, gsum (fun t => c * f t) N = c * gsum f N
  | 0 => (Nat.mul_zero c).symm
  | N + 1 => by
    show gsum (fun t => c * f t) N + c * f N = c * (gsum f N + f N)
    rw [gs_mul c f N, Nat.left_distrib]

theorem gs_le (f g : Nat → Nat) : ∀ N, (∀ t, t < N → f t ≤ g t) → gsum f N ≤ gsum g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => Nat.add_le_add (gs_le f g N (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h N (Nat.lt_succ_self N))

theorem add0 : ∀ (a b : Nat), a + b = 0 → a = 0 ∧ b = 0
  | 0, 0, _ => ⟨rfl, rfl⟩
  | _ + 1, 0, h => Nat.noConfusion h
  | _, _ + 1, h => Nat.noConfusion h

theorem gs_zero (f : Nat → Nat) : ∀ N, gsum f N = 0 → ∀ t, t < N → f t = 0
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | N + 1, h, t, ht => by
    have h2 := add0 (gsum f N) (f N) h
    cases Nat.lt_or_ge t N with
    | inl hl => exact gs_zero f N h2.1 t hl
    | inr hg =>
      have : t = N := Nat.le_antisymm (Nat.le_of_lt_succ ht) hg
      rw [this]; exact h2.2

theorem gs_zero_of (f : Nat → Nat) : ∀ N, (∀ t, t < N → f t = 0) → gsum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show gsum f N + f N = 0
    rw [gs_zero_of f N (fun t ht => h t (Nat.lt_succ_of_lt ht)), h N (Nat.lt_succ_self N)]

theorem bI_le (b : Bool) : bI b ≤ 1 := by cases b <;> exact Nat.le_of_ble_eq_true rfl

theorem gs_bI_le (b : Nat → Bool) : ∀ N, gsum (fun t => bI (b t)) N ≤ N
  | 0 => Nat.le_refl 0
  | N + 1 => Nat.add_le_add (gs_bI_le b N) (bI_le (b N))

theorem add_lc : ∀ (a b c : Nat), a + b = a + c → b = c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_lc a b c (Nat.succ.inj h)

/-- weight of position t for pattern d. -/
def cw (R : Nat) (d : Nat → Bool) (t : Nat) : Nat := cond (d t) 1 (R + 1)

theorem term_split (R : Nat) (d x : Bool) :
    cond d 1 (R + 1) * bI x = bI (d && x) + (R + 1) * bI (!d && x) := by
  cases d <;> cases x
  · rfl
  · show (R + 1) * 1 = 0 + (R + 1) * 1
    rw [Nat.zero_add]
  · rfl
  · rfl

theorem bit_split (d x : Bool) : bI d = bI (d && x) + bI (d && !x) := by
  cases d <;> cases x <;> rfl

/-- number of ones of the pattern p. -/
def cnt (R p : Nat) : Nat := gsum (fun t => bI (dec R p t)) R

theorem mul_ge (R B : Nat) (hB : B ≠ 0) : R + 1 ≤ (R + 1) * B := by
  cases B with
  | zero => exact absurd rfl hB
  | succ B => rw [Nat.mul_succ]; exact Nat.le_add_left _ _

/-- **pattern test**: the weighted sum equals the number of ones of d exactly when x agrees with d below R. -/
theorem pat_iff (R : Nat) (d x : Nat → Bool) :
    (gsum (fun t => cw R d t * bI (x t)) R = gsum (fun t => bI (d t)) R) ↔ (∀ t, t < R → x t = d t) := by
  have eS : gsum (fun t => cw R d t * bI (x t)) R =
      gsum (fun t => bI (d t && x t)) R + (R + 1) * gsum (fun t => bI (!d t && x t)) R := by
    rw [gsum_congr (fun t => cw R d t * bI (x t)) (fun t => bI (d t && x t) + (R + 1) * bI (!d t && x t)) R
      (fun t _ => term_split R (d t) (x t)), gs_add, gs_mul]
  have eC : gsum (fun t => bI (d t)) R = gsum (fun t => bI (d t && x t)) R + gsum (fun t => bI (d t && !x t)) R := by
    rw [gsum_congr _ (fun t => bI (d t && x t) + bI (d t && !x t)) R (fun t _ => bit_split (d t) (x t)), gs_add]
  rw [eS, eC]
  constructor
  · intro h
    have h1 := add_lc _ _ _ h
    have hC : gsum (fun t => bI (d t && !x t)) R ≤ R := gs_bI_le _ R
    have hB : gsum (fun t => bI (!d t && x t)) R = 0 := by
      cases e : gsum (fun t => bI (!d t && x t)) R with
      | zero => rfl
      | succ B =>
        rw [e] at h1
        exact absurd (Nat.le_trans (mul_ge R (B + 1) (fun h => Nat.noConfusion h)) (Nat.le_trans (Nat.le_of_eq h1) hC))
          (Nat.not_succ_le_self R)
    rw [hB, Nat.mul_zero] at h1
    have zB := gs_zero _ R hB
    have zC := gs_zero _ R h1.symm
    intro t ht
    have a := zB t ht
    have b := zC t ht
    revert a b
    cases d t <;> cases x t <;> intro a b <;> first | rfl | exact Nat.noConfusion a | exact Nat.noConfusion b
  · intro h
    rw [gs_zero_of (fun t => bI (!d t && x t)) R (fun t ht => by rw [h t ht]; cases d t <;> rfl),
      gs_zero_of (fun t => bI (d t && !x t)) R (fun t ht => by rw [h t ht]; cases d t <;> rfl), Nat.mul_zero]

theorem md_small (M S : Nat) (h : S < M) : md M S = S :=
  (md_unique h (show S = M * 0 + S by rw [Nat.mul_zero, Nat.zero_add])).1

theorem enc_congr (x y : Nat → Bool) (R : Nat) (h : ∀ t, t < R → x t = y t) : enc x R = enc y R :=
  gsum_congr _ _ R (fun t ht => by show 2 ^ t * bI (x t) = 2 ^ t * bI (y t); rw [h t ht])

theorem beq_lt (t R : Nat) (h : t < R) : Nat.beq t R = false := by
  cases e : Nat.beq t R with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e] at h; exact absurd h (Nat.lt_irrefl R)

theorem enc_dec : ∀ R p, p < 2 ^ R → enc (fun t => dec R p t) R = p
  | 0, 0, _ => rfl
  | 0, p + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero p)
  | R + 1, p, h => by
    show enc (fun t => dec (R + 1) p t) R + 2 ^ R * bI (dec (R + 1) p R) = p
    have eR : dec (R + 1) p R = Nat.ble (2 ^ R) p := by
      show cond (Nat.beq R R) (Nat.ble (2 ^ R) p) _ = _
      rw [LibAccW5Mask.beq_self]; rfl
    have eL : enc (fun t => dec (R + 1) p t) R = enc (fun t => dec R (cond (Nat.ble (2 ^ R) p) (p - 2 ^ R) p) t) R :=
      enc_congr _ _ R (fun t ht => by
        show cond (Nat.beq t R) (Nat.ble (2 ^ R) p) (dec R (cond (Nat.ble (2 ^ R) p) (p - 2 ^ R) p) t) = _
        rw [beq_lt t R ht]; rfl)
    rw [eL, eR]
    have h2 : p < 2 ^ R + 2 ^ R := by rw [← Nat.mul_two, ← Nat.pow_succ]; exact h
    cases e : Nat.ble (2 ^ R) p with
    | true =>
      match Nat.le.dest (Nat.le_of_ble_eq_true e) with
      | ⟨q, hq⟩ =>
        rw [← hq] at h2 ⊢
        show enc (fun t => dec R (2 ^ R + q - 2 ^ R) t) R + 2 ^ R * 1 = 2 ^ R + q
        rw [LibAccW5Mask.sub_left', enc_dec R q (Nat.lt_of_add_lt_add_left h2), Nat.mul_one, Nat.add_comm]
    | false =>
      have hp : p < 2 ^ R := by
        cases Nat.lt_or_ge p (2 ^ R) with
        | inl hl => exact hl
        | inr hg => rw [Nat.ble_eq_true_of_le hg] at e; exact Bool.noConfusion e
      show enc (fun t => dec R p t) R + 2 ^ R * 0 = p
      rw [enc_dec R p hp, Nat.mul_zero, Nat.add_zero]

/-- a pattern p below 2^R matches x exactly when p is the code of x. -/
theorem match_iff (R p : Nat) (x : Nat → Bool) (hp : p < 2 ^ R) :
    (∀ t, t < R → x t = dec R p t) ↔ p = enc x R := by
  constructor
  · intro h
    rw [enc_congr x (fun t => dec R p t) R h, enc_dec R p hp]
  · intro h t ht
    rw [h, dec_enc x R t ht]

theorem gs_one (f : Nat → Nat) (s0 : Nat) : ∀ N, (∀ s, s < N → s ≠ s0 → f s = 0) → s0 < N → gsum f N = f s0
  | 0, _, h0 => absurd h0 (Nat.not_lt_zero s0)
  | N + 1, h, h0 => by
    show gsum f N + f N = f s0
    cases Nat.lt_or_ge s0 N with
    | inl hl =>
      rw [gs_one f s0 N (fun s hs => h s (Nat.lt_succ_of_lt hs)) hl,
        h N (Nat.lt_succ_self N) (fun e => Nat.lt_irrefl N (by rw [← e] at hl; exact hl)), Nat.add_zero]
    | inr hg =>
      have e : s0 = N := Nat.le_antisymm (Nat.le_of_lt_succ h0) hg
      rw [gs_zero_of f N (fun s hs => h s (Nat.lt_succ_of_lt hs) (fun e2 => Nat.lt_irrefl N
        (by rw [e2, e] at hs; exact hs))), Nat.zero_add, e]

/-- first layer: one pattern gate per p < 2^R. -/
def L1 (R M : Nat) : Lay :=
  (R, fun p t => cw R (fun t => dec R p t) t, fun p s => bI (Nat.beq (md M s) (cnt R p)))

/-- second layer: OR of the pattern gates with f p = true. -/
def L2 (R : Nat) (f : Nat → Bool) : Lay :=
  (2 ^ R, fun _ p => bI (f p), fun _ s => cond (Nat.beq s 0) 0 1)

theorem cw_le (R : Nat) (d : Nat → Bool) (x : Bool) (t : Nat) : cw R d t * bI x ≤ R + 1 := by
  show cond (d t) 1 (R + 1) * bI x ≤ R + 1
  cases d t <;> cases x
  · show (R + 1) * 0 ≤ R + 1; rw [Nat.mul_zero]; exact Nat.zero_le _
  · show (R + 1) * 1 ≤ R + 1; rw [Nat.mul_one]; exact Nat.le_refl _
  · exact Nat.zero_le _
  · exact Nat.le_add_left 1 R

theorem beq_eq_true' {a b : Nat} (h : a = b) : Nat.beq a b = true := by rw [h]; exact LibAccW5Mask.beq_self b

theorem pat_gate (R M p : Nat) (hM : (R + 1) * (R + 1) ≤ M) (x : Nat → Bool) (hp : p < 2 ^ R) :
    layG R (fun p t => cw R (fun t => dec R p t) t) (fun p s => bI (Nat.beq (md M s) (cnt R p)))
      (fun t => bI (x t)) p = bI (Nat.beq p (enc x R)) := by
  show bI (Nat.beq (md M (gsum (fun t => cw R (fun t => dec R p t) t * bI (x t)) R)) (cnt R p)) = _
  have hS : gsum (fun t => cw R (fun t => dec R p t) t * bI (x t)) R < M := by
    have a := gs_le (fun t => cw R (fun t => dec R p t) t * bI (x t)) (fun _ => R + 1) R
      (fun t _ => cw_le R (fun t => dec R p t) (x t) t)
    rw [LibAccAkOracle.gsum_one] at a
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a (Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl _)
      (Nat.lt_succ_self R) (Nat.succ_pos R))) hM
  rw [md_small M _ hS]
  have key := (pat_iff R (fun t => dec R p t) x).trans (match_iff R p x hp)
  cases e : Nat.beq p (enc x R) with
  | true =>
    have : gsum (fun t => cw R (fun t => dec R p t) t * bI (x t)) R = cnt R p := key.2 (Nat.eq_of_beq_eq_true e)
    rw [this, LibAccW5Mask.beq_self]
  | false =>
    cases e2 : Nat.beq (gsum (fun t => cw R (fun t => dec R p t) t * bI (x t)) R) (cnt R p) with
    | false => rfl
    | true =>
      rw [beq_eq_true' (key.1 (Nat.eq_of_beq_eq_true e2))] at e
      exact Bool.noConfusion e

/-- **block functions**: two layers of ACC gates compute any function of R input bits. -/
theorem blk_fun (R M : Nat) (hM : (R + 1) * (R + 1) ≤ M) (f : Nat → Bool) (x : Nat → Bool) (i : Nat) :
    upG [L1 R M, L2 R f] (fun t => bI (x t)) i = bI (f (enc x R)) := by
  show cond (Nat.beq (gsum (fun p => bI (f p) * layG R (fun p t => cw R (fun t => dec R p t) t)
      (fun p s => bI (Nat.beq (md M s) (cnt R p))) (fun t => bI (x t)) p) (2 ^ R)) 0) 0 1 = _
  rw [gsum_congr _ (fun p => bI (f p) * bI (Nat.beq p (enc x R))) (2 ^ R)
    (fun p hp => by rw [pat_gate R M p hM x hp])]
  rw [gs_one _ (enc x R) (2 ^ R) (fun s _ hs => by
      show bI (f s) * bI (Nat.beq s (enc x R)) = 0
      rw [LibAccW5Mask.beq_ne hs, show bI false = 0 from rfl, Nat.mul_zero])
    (LibAccAkOracle.enc_lt x R)]
  rw [LibAccW5Mask.beq_self, show bI true = 1 from rfl, Nat.mul_one]
  cases f (enc x R) <;> rfl

/-- all gates of both layers are ACC gates of modulus M. -/
theorem blk_acc (R M : Nat) :
    (∀ p, AccG M (fun s => bI (Nat.beq (md M s) (cnt R p)))) ∧ (∀ _ : Nat, AccG M (fun s => cond (Nat.beq s 0) 0 1)) :=
  ⟨fun p => ⟨fun r _ => bI (Nat.beq r (cnt R p)), fun _ => rfl⟩, fun _ => ⟨fun _ z => cond z 0 1, fun _ => rfl⟩⟩

end LibAccBlkFun

#print axioms LibAccBlkFun.gs_add
#print axioms LibAccBlkFun.gs_mul
#print axioms LibAccBlkFun.gs_le
#print axioms LibAccBlkFun.add0
#print axioms LibAccBlkFun.gs_zero
#print axioms LibAccBlkFun.gs_zero_of
#print axioms LibAccBlkFun.bI_le
#print axioms LibAccBlkFun.gs_bI_le
#print axioms LibAccBlkFun.add_lc
#print axioms LibAccBlkFun.term_split
#print axioms LibAccBlkFun.bit_split
#print axioms LibAccBlkFun.mul_ge
#print axioms LibAccBlkFun.pat_iff
#print axioms LibAccBlkFun.md_small
#print axioms LibAccBlkFun.enc_congr
#print axioms LibAccBlkFun.beq_lt
#print axioms LibAccBlkFun.enc_dec
#print axioms LibAccBlkFun.match_iff
#print axioms LibAccBlkFun.gs_one
#print axioms LibAccBlkFun.cw_le
#print axioms LibAccBlkFun.pat_gate
#print axioms LibAccBlkFun.beq_eq_true'
#print axioms LibAccBlkFun.blk_fun
#print axioms LibAccBlkFun.blk_acc
