/-
  hodge/FamInst.lean — T41 cycle 1163 (goal G749 — instances): a Bool primality certificate and the family F_p as
  balanced indecomposable characters for p = 3, 5, 17, 19, 31, 47, 59, 61, 73, 89, 101, 103, 131, 157, 173, 199:
    prime_of     primeB n = true, 1 < n  ⇒  ∀ d, d ∣ n → d = 1 ∨ d = n
    fp3 … fp31   bal (14p) (fam p i₀) = true ∧ indec (14p) (fam p i₀) = true      (FamBal.fam_bal, FamIndec3.fam_indec)
  F_5 = [57, 43, 29, 45, 1] is the open m = 70 seed of G498c.

  Lean 4 core plus hodge/FamIndec3, hodge/FamBal.
-/
import hodge.FamIndec3

namespace FamInst
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal FamIndec1 FamIndec2 FamIndec3

def primeB (n : Nat) : Bool := (List.range n).all (fun d => Nat.blt d 2 || !Nat.beq (n % d) 0)

theorem le_of_dvd' (d n : Nat) (hn : 0 < n) (h : d ∣ n) : d ≤ n := by
  have ⟨c, hc⟩ := h
  cases c with
  | zero => rw [Nat.mul_zero] at hc; rw [hc] at hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ c => rw [hc, show d * (c + 1) = d + d * c by lib_nat]; exact Nat.le_add_right _ _

theorem prime_of (n : Nat) (hb : primeB n = true) (hn : 1 < n) : ∀ d, d ∣ n → d = 1 ∨ d = n := by
  intro d hd
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_of_lt hn)
  have hle := le_of_dvd' d n hn0 hd
  cases Nat.lt_or_ge d n with
  | inr hge => exact Or.inr (Nat.le_antisymm hle hge)
  | inl hlt =>
    have hc := all_mem _ _ hb d (mem_range' n d hlt)
    cases d with
    | zero =>
      have ⟨c, hc'⟩ := hd
      rw [Nat.zero_mul] at hc'; rw [hc'] at hn0; exact absurd hn0 (Nat.lt_irrefl 0)
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ d =>
        exfalso
        have z := mod_zero (d + 2) n (Nat.succ_pos _) hd
        have hlt2 : Nat.blt (d + 2) 2 = false := rfl
        rw [hlt2, z] at hc
        exact nomatch hc

theorem p3 : ∀ d, d ∣ 3 → d = 1 ∨ d = 3 := prime_of 3 rfl (Nat.succ_lt_succ (Nat.succ_pos 1))
theorem p5 : ∀ d, d ∣ 5 → d = 1 ∨ d = 5 := prime_of 5 rfl (Nat.succ_lt_succ (Nat.succ_pos 3))
theorem p17 : ∀ d, d ∣ 17 → d = 1 ∨ d = 17 := prime_of 17 rfl (Nat.succ_lt_succ (Nat.succ_pos 15))
theorem p19 : ∀ d, d ∣ 19 → d = 1 ∨ d = 19 := prime_of 19 rfl (Nat.succ_lt_succ (Nat.succ_pos 17))
theorem p31 : ∀ d, d ∣ 31 → d = 1 ∨ d = 31 := prime_of 31 rfl (Nat.succ_lt_succ (Nat.succ_pos 29))

theorem ne1 (x : Nat) (h : Nat.beq x 1 = false) : x ≠ 1 := fun e => by rw [e] at h; exact nomatch h

/-- F_3 = fam 3 1 (1 + 14 = 3·5), F_5 = fam 5 1 (15 = 5·3), F_17 = fam 17 6 (85 = 17·5), F_19 = fam 19 4 (57 = 19·3),
  F_31 = fam 31 11 (155 = 31·5) -/
theorem fp3 : bal 42 (fam 3 1) = true ∧ indec 42 (fam 3 1) = true :=
  ⟨fam_bal 3 1 5 (Nat.succ_pos 2) (Nat.succ_lt_succ (Nat.succ_pos 1)) rfl rfl,
   fam_indec 3 1 5 (Nat.succ_pos 2) p3 rfl (Nat.succ_lt_succ (Nat.succ_pos 1)) rfl (ne1 5 rfl)⟩
theorem fp5 : bal 70 (fam 5 1) = true ∧ indec 70 (fam 5 1) = true :=
  ⟨fam_bal 5 1 3 (Nat.succ_pos 4) (Nat.succ_lt_succ (Nat.succ_pos 3)) rfl rfl,
   fam_indec 5 1 3 (Nat.succ_pos 4) p5 rfl (Nat.succ_lt_succ (Nat.succ_pos 3)) rfl (ne1 3 rfl)⟩
theorem fp17 : bal 238 (fam 17 6) = true ∧ indec 238 (fam 17 6) = true :=
  ⟨fam_bal 17 6 5 (Nat.succ_pos 16) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 6) (Nat.le_add_left 7 10)) rfl rfl,
   fam_indec 17 6 5 (Nat.succ_pos 16) p17 rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self 6) (Nat.le_add_left 7 10)) rfl (ne1 5 rfl)⟩
theorem fp19 : bal 266 (fam 19 4) = true ∧ indec 266 (fam 19 4) = true :=
  ⟨fam_bal 19 4 3 (Nat.succ_pos 18) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 14)) rfl rfl,
   fam_indec 19 4 3 (Nat.succ_pos 18) p19 rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 14)) rfl (ne1 3 rfl)⟩
theorem fp31 : bal 434 (fam 31 11) = true ∧ indec 434 (fam 31 11) = true :=
  ⟨fam_bal 31 11 5 (Nat.succ_pos 30) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Nat.le_add_left 12 19)) rfl rfl,
   fam_indec 31 11 5 (Nat.succ_pos 30) p31 rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Nat.le_add_left 12 19)) rfl (ne1 5 rfl)⟩

theorem fam5_seed : fam 5 1 = [57, 43, 29, 45, 1] := rfl

/-- the instance builder: all hypotheses are Bool checks (rfl) -/
theorem fp_inst (p i0 x0 : Nat) (hb : primeB p = true) (h2 : Nat.ble 2 p = true) (hi : Nat.ble (i0 + 1) p = true)
    (hx : 1 + 14 * i0 = p * x0) (h14 : Nat.gcd 14 p = 1) (hs : fcond (x0 % 14) = true) (hx1 : Nat.beq x0 1 = false) :
    bal (14 * p) (fam p i0) = true ∧ indec (14 * p) (fam p i0) = true := by
  have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true h2
  have hp : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hp2
  have hi' : i0 < p := Nat.le_of_ble_eq_true hi
  exact ⟨fam_bal p i0 x0 hp hi' hx hs, fam_indec p i0 x0 hp (prime_of p hb hp2) h14 hi' hx (ne1 x0 hx1)⟩

theorem fp47 : bal 658 (fam 47 10) = true ∧ indec 658 (fam 47 10) = true := fp_inst 47 10 3 rfl rfl rfl rfl rfl rfl rfl
theorem fp59 : bal 826 (fam 59 21) = true ∧ indec 826 (fam 59 21) = true := fp_inst 59 21 5 rfl rfl rfl rfl rfl rfl rfl
theorem fp61 : bal 854 (fam 61 13) = true ∧ indec 854 (fam 61 13) = true := fp_inst 61 13 3 rfl rfl rfl rfl rfl rfl rfl
theorem fp73 : bal 1022 (fam 73 26) = true ∧ indec 1022 (fam 73 26) = true := fp_inst 73 26 5 rfl rfl rfl rfl rfl rfl rfl
theorem fp89 : bal 1246 (fam 89 19) = true ∧ indec 1246 (fam 89 19) = true := fp_inst 89 19 3 rfl rfl rfl rfl rfl rfl rfl
theorem fp101 : bal 1414 (fam 101 36) = true ∧ indec 1414 (fam 101 36) = true := fp_inst 101 36 5 rfl rfl rfl rfl rfl rfl rfl
theorem fp103 : bal 1442 (fam 103 22) = true ∧ indec 1442 (fam 103 22) = true := fp_inst 103 22 3 rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 100000 in
theorem fp131 : bal 1834 (fam 131 28) = true ∧ indec 1834 (fam 131 28) = true := fp_inst 131 28 3 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 100000 in
theorem fp157 : bal 2198 (fam 157 56) = true ∧ indec 2198 (fam 157 56) = true := fp_inst 157 56 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 100000 in
theorem fp173 : bal 2422 (fam 173 37) = true ∧ indec 2422 (fam 173 37) = true := fp_inst 173 37 3 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 100000 in
theorem fp199 : bal 2786 (fam 199 71) = true ∧ indec 2786 (fam 199 71) = true := fp_inst 199 71 5 rfl rfl rfl rfl rfl rfl rfl

set_option maxRecDepth 200000 in
theorem fp227 : bal 3178 (fam 227 81) = true ∧ indec 3178 (fam 227 81) = true := fp_inst 227 81 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp229 : bal 3206 (fam 229 49) = true ∧ indec 3206 (fam 229 49) = true := fp_inst 229 49 3 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp241 : bal 3374 (fam 241 86) = true ∧ indec 3374 (fam 241 86) = true := fp_inst 241 86 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp257 : bal 3598 (fam 257 55) = true ∧ indec 3598 (fam 257 55) = true := fp_inst 257 55 3 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp269 : bal 3766 (fam 269 96) = true ∧ indec 3766 (fam 269 96) = true := fp_inst 269 96 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp271 : bal 3794 (fam 271 58) = true ∧ indec 3794 (fam 271 58) = true := fp_inst 271 58 3 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp283 : bal 3962 (fam 283 101) = true ∧ indec 3962 (fam 283 101) = true := fp_inst 283 101 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp311 : bal 4354 (fam 311 111) = true ∧ indec 4354 (fam 311 111) = true := fp_inst 311 111 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp313 : bal 4382 (fam 313 67) = true ∧ indec 4382 (fam 313 67) = true := fp_inst 313 67 3 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp353 : bal 4942 (fam 353 126) = true ∧ indec 4942 (fam 353 126) = true := fp_inst 353 126 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp367 : bal 5138 (fam 367 131) = true ∧ indec 5138 (fam 367 131) = true := fp_inst 367 131 5 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp383 : bal 5362 (fam 383 82) = true ∧ indec 5362 (fam 383 82) = true := fp_inst 383 82 3 rfl rfl rfl rfl rfl rfl rfl
set_option maxRecDepth 200000 in
theorem fp397 : bal 5558 (fam 397 85) = true ∧ indec 5558 (fam 397 85) = true := fp_inst 397 85 3 rfl rfl rfl rfl rfl rfl rfl

end FamInst
#print axioms FamInst.le_of_dvd'
#print axioms FamInst.prime_of
#print axioms FamInst.p3
#print axioms FamInst.p5
#print axioms FamInst.p17
#print axioms FamInst.p19
#print axioms FamInst.p31
#print axioms FamInst.ne1
#print axioms FamInst.fp3
#print axioms FamInst.fp5
#print axioms FamInst.fp17
#print axioms FamInst.fp19
#print axioms FamInst.fp31
#print axioms FamInst.fam5_seed
#print axioms FamInst.fp_inst
#print axioms FamInst.fp47
#print axioms FamInst.fp59
#print axioms FamInst.fp61
#print axioms FamInst.fp73
#print axioms FamInst.fp89
#print axioms FamInst.fp101
#print axioms FamInst.fp103
#print axioms FamInst.fp131
#print axioms FamInst.fp157
#print axioms FamInst.fp173
#print axioms FamInst.fp199
#print axioms FamInst.fp227
#print axioms FamInst.fp229
#print axioms FamInst.fp241
#print axioms FamInst.fp257
#print axioms FamInst.fp269
#print axioms FamInst.fp271
#print axioms FamInst.fp283
#print axioms FamInst.fp311
#print axioms FamInst.fp313
#print axioms FamInst.fp353
#print axioms FamInst.fp367
#print axioms FamInst.fp383
#print axioms FamInst.fp397
