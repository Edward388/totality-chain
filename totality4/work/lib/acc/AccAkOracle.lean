/-
  lib/acc/AccAkOracle.lean — T46 shared library (P vs NP cell 5' round 1710, locality benchmark for PowLB). If every gate
  function is allowed (the class AllG), one layer of 25 gates reading all 25 m input bits through the weights 2^t
  decodes the input (dec_enc) and outputs the reachability bits, with 625 m wires: Poly1 (CompG AllG) 625 1 1
  (poly_all). By window 4's mag1 the power lower bound then fails for AllG (ak_oracle). So PowLB is false for circuits
  whose gates may be arbitrary functions: any argument for the AccG case must use the gate class, not only the wire
  or fan-in counts (the locality barrier of Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam, arXiv 1911.08297 §1.3).
    AllG, enc, dec, pow2_pos, enc_lt, sub_right', dec_enc, gsum_one, akL, poly_all, ak_oracle
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Poly
import lib.acc.AccW5Mask

namespace LibAccAkOracle
set_option autoImplicit false
open LibMod (md dv md_unique)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDepGen (Lay)
open LibAccW5Reach (rch ed)
open LibAccW5Par (nz wl)
open LibAccW5Split (bI)
open LibAccW5SplitG (CompG layG upG w5_monoG w5_splitG)

/-- every gate function. -/
def AllG (_ : Nat → Nat) : Prop := True

/-- the input bits as a binary number. -/
def enc (x : Nat → Bool) (R : Nat) : Nat := gsum (fun t => 2 ^ t * bI (x t)) R

/-- binary decoding of the first R bits. -/
def dec : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | R + 1, s, t => cond (Nat.beq t R) (Nat.ble (2 ^ R) s) (dec R (cond (Nat.ble (2 ^ R) s) (s - 2 ^ R) s) t)

theorem pow2_pos : ∀ t, 0 < 2 ^ t
  | 0 => Nat.one_pos
  | t + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (pow2_pos t) (Nat.le_succ 1)

theorem enc_lt (x : Nat → Bool) : ∀ R, enc x R < 2 ^ R
  | 0 => Nat.one_pos
  | R + 1 => by
    show enc x R + 2 ^ R * bI (x R) < 2 ^ (R + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    have hb : 2 ^ R * bI (x R) ≤ 2 ^ R := by
      cases x R with
      | true => show 2 ^ R * 1 ≤ 2 ^ R; rw [Nat.mul_one]; exact Nat.le_refl _
      | false => show 2 ^ R * 0 ≤ 2 ^ R; rw [Nat.mul_zero]; exact Nat.zero_le _
    exact Nat.add_lt_add_of_lt_of_le (enc_lt x R) hb

theorem sub_right' (a b : Nat) : a + b - b = a := by
  rw [Nat.add_comm]; exact LibAccW5Mask.sub_left' b a

theorem dec_enc (x : Nat → Bool) : ∀ R t, t < R → dec R (enc x R) t = x t
  | 0, t, h => absurd h (Nat.not_lt_zero t)
  | R + 1, t, h => by
    show cond (Nat.beq t R) (Nat.ble (2 ^ R) (enc x R + 2 ^ R * bI (x R)))
      (dec R (cond (Nat.ble (2 ^ R) (enc x R + 2 ^ R * bI (x R))) (enc x R + 2 ^ R * bI (x R) - 2 ^ R)
        (enc x R + 2 ^ R * bI (x R))) t) = x t
    have hA := enc_lt x R
    cases ex : x R with
    | true =>
      have e1 : enc x R + 2 ^ R * bI true = enc x R + 2 ^ R := by show _ + 2 ^ R * 1 = _; rw [Nat.mul_one]
      rw [e1, Nat.ble_eq_true_of_le (Nat.le_add_left _ _)]
      show cond (Nat.beq t R) true (dec R (enc x R + 2 ^ R - 2 ^ R) t) = x t
      rw [sub_right']
      cases e : Nat.beq t R with
      | true => rw [Nat.eq_of_beq_eq_true e, ex]; rfl
      | false =>
        have ht : t < R := by
          cases Nat.lt_or_ge t R with
          | inl hl => exact hl
          | inr hg =>
            have : t = R := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
            rw [this, LibAccW5Mask.beq_self] at e; exact Bool.noConfusion e
        exact dec_enc x R t ht
    | false =>
      have e1 : enc x R + 2 ^ R * bI false = enc x R := by show _ + 2 ^ R * 0 = _; rw [Nat.mul_zero]; rfl
      have e2 : Nat.ble (2 ^ R) (enc x R) = false := by
        cases e3 : Nat.ble (2 ^ R) (enc x R) with
        | false => rfl
        | true => exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true e3) hA) (Nat.lt_irrefl _)
      rw [e1, e2]
      show cond (Nat.beq t R) false (dec R (enc x R) t) = x t
      cases e : Nat.beq t R with
      | true => rw [Nat.eq_of_beq_eq_true e, ex]; rfl
      | false =>
        have ht : t < R := by
          cases Nat.lt_or_ge t R with
          | inl hl => exact hl
          | inr hg =>
            have : t = R := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
            rw [this, LibAccW5Mask.beq_self] at e; exact Bool.noConfusion e
        exact dec_enc x R t ht

theorem gsum_one (c : Nat) : ∀ R, gsum (fun _ => c) R = c * R
  | 0 => rfl
  | R + 1 => by
    show gsum (fun _ => c) R + c = c * (R + 1)
    rw [gsum_one c R, Nat.mul_succ]

/-- the one-layer circuit for m layers. -/
def akL (m : Nat) : List (Lay × Nat) :=
  [((25 * m, fun _ t => 2 ^ t, fun i s => bI (rch (dec (25 * m) s) m (dv 5 i) (md 5 i))), 25)]

theorem poly_all : LibAccW5Poly.Poly1 (CompG AllG) 625 1 1 := by
  intro m hm
  refine ⟨akL m, ⟨Nat.mul_le_mul (Nat.succ_pos 24) hm, Nat.le_refl _, Nat.succ_pos 24⟩, rfl, Nat.le_refl 1, ?_,
    ⟨fun _ _ => True.intro, True.intro⟩, ?_⟩
  · show gsum (fun i => gsum (fun t => nz (2 ^ t)) (25 * m)) 25 + 0 ≤ 625 * m ^ 1
    have e1 : ∀ i : Nat, gsum (fun t => nz (2 ^ t)) (25 * m) = 25 * m := fun _ => by
      rw [gsum_congr (fun t => nz (2 ^ t)) (fun _ => 1) (25 * m) (fun t _ => by
        show cond (Nat.beq (2 ^ t) 0) 0 1 = 1
        cases e : Nat.beq (2 ^ t) 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) (Nat.ne_of_gt (pow2_pos t)))]
      rw [gsum_one, Nat.one_mul]
    rw [gsum_congr _ (fun _ => 25 * m) 25 (fun i _ => e1 i), gsum_one]
    exact Nat.le_of_eq (by lib_nat)
  · intro x c d hc hd
    show bI (rch (dec (25 * m) (gsum (fun t => 2 ^ t * bI (x t)) (25 * m))) m (dv 5 (5 * c + d)) (md 5 (5 * c + d)))
      = bI (rch x m c d)
    have u := md_unique hd (show 5 * c + d = 5 * c + d from rfl)
    rw [u.1, u.2]
    congr 1
    exact LibAccW5Mask.rch_congr _ x m (fun l c' b' hl hc' hb' => by
      show dec (25 * m) (enc x (25 * m)) (25 * l + 5 * c' + b') = x (25 * l + 5 * c' + b')
      apply dec_enc
      rw [Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (LibAccW5Mask.lt25' c' b' hc' hb') (25 * l))
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 25 hl)) c d hd

/-- **PowLB fails when gates may be arbitrary functions.** -/
theorem ak_oracle : ¬ LibAccAmpW5.PowLB (CompG AllG) 1 0 0 := fun hL =>
  LibAccW5Poly.mag1 (CompG AllG) 1 0 0 (w5_monoG _) (w5_splitG _) hL 625 1 1 (Nat.le_refl 1) poly_all

end LibAccAkOracle

#print axioms LibAccAkOracle.pow2_pos
#print axioms LibAccAkOracle.enc_lt
#print axioms LibAccAkOracle.sub_right'
#print axioms LibAccAkOracle.dec_enc
#print axioms LibAccAkOracle.gsum_one
#print axioms LibAccAkOracle.poly_all
#print axioms LibAccAkOracle.ak_oracle
