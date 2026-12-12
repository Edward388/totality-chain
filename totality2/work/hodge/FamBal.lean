/-
  hodge/FamBal.lean — T41 cycle 1153 (goal G749b — the balancedness of the family): for every p > 0 and index i₀ < p
  with 1 + 14·i₀ = p·x₀ and x₀ mod 14 ∈ {1, 3, 5} (i.e. p mod 14 ∈ {1, 5, 3} when gcd(p, 14) = 1), the character
    F_p = {1 + 14k : k < p, k ≠ i₀} ∪ {1 + 14·i₀ + 6p}  ⊂ Z/14p
  is balanced:
    fam_bal   bal (14p) (fam p i₀) = true.
  For every unit t of 14p (r = t mod 14 ∈ {1,3,5,9,11,13}, gcd(t, p) = 1) the unit sum is
  Σ_coset − p·(rs mod 14) + p·((rs + 6r) mod 14) = 7p + 14·Σ_{i<p} i = 7p² by FamMod.coset_sum and the finite
  table FamMod.fcond. With hodge/SeedFam this covers the open m = 70 seed (p = 5) and m = 42, 238, 266, … .

  Lean 4 core plus hodge/FamArith, hodge/FamMod, hodge/FermatPrime (units).
-/
import hodge.FamArith

namespace FamBal
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp

def fam (p i0 : Nat) : List Nat := gl (fun k => if Nat.beq k i0 then 1 + 14 * k + 6 * p else 1 + 14 * k) p

theorem add_right_cancel' (n k : Nat) : ∀ m, n + m = k + m → n = k
  | 0, h => h
  | m + 1, h => add_right_cancel' n k m (Nat.succ.inj h)

theorem beq_refl' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl' n

theorem all_filter (pr P : Nat → Bool) (h : ∀ t, pr t = true → P t = true) : ∀ l : List Nat, (l.filter pr).all P = true
  | [] => rfl
  | x :: l => by
    cases hx : pr x with
    | false =>
      have e : (x :: l).filter pr = l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e]; exact all_filter pr P h l
    | true =>
      have e : (x :: l).filter pr = x :: l.filter pr := by show (match pr x with | true => x :: l.filter pr | false => l.filter pr) = _; rw [hx]
      rw [e]
      show (P x && (l.filter pr).all P) = true
      rw [h x hx, all_filter pr P h l]; rfl

theorem all_mem (P : Nat → Bool) : ∀ (l : List Nat), l.all P = true → ∀ r, r ∈ l → P r = true
  | [], _, _, h => nomatch h
  | x :: l, hl, r, hr => by
    have hx : P x = true ∧ l.all P = true := by
      cases e1 : P x with
      | false => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact nomatch hl
      | true => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact ⟨rfl, hl⟩
    cases hr with
    | head => exact hx.1
    | tail _ h' => exact all_mem P l hx.2 r h'

theorem sum_id : ∀ p, sumF (fun i => i) p + sumF (fun i => i) p + p = p * p
  | 0 => rfl
  | p + 1 => by
    show (sumF (fun i => i) p + p) + (sumF (fun i => i) p + p) + (p + 1) = (p + 1) * (p + 1)
    have ih := sum_id p
    calc (sumF (fun i => i) p + p) + (sumF (fun i => i) p + p) + (p + 1)
        = (sumF (fun i => i) p + sumF (fun i => i) p + p) + (p + p + 1) := by lib_nat
      _ = p * p + (p + p + 1) := by rw [ih]
      _ = _ := by lib_nat

/-- the unit sum of F_p for one unit t -/
theorem fam_tsum (p i0 x0 t : Nat) (hp : 0 < p) (hi : i0 < p) (hx : 1 + 14 * i0 = p * x0)
    (hs : fcond (x0 % 14) = true) (ht : Nat.gcd t (14 * p) = 1) :
    tsum (14 * p) t (fam p i0) + tsum (14 * p) t (fam p i0) = p * (14 * p) := by
  have htp : Nat.gcd t p = 1 := cop_right t 14 p ht
  have ht14 : Nat.gcd t 14 = 1 := cop_left t 14 p ht
  have hr := unit14 t ht14
  have h14 : 0 < 14 := Nat.succ_pos 13
  -- the condition for r = t mod 14
  have cond := Nat.eq_of_beq_eq_true (all_mem _ [1, 3, 5, 9, 11, 13] hs (t % 14) hr)
  -- the sum as sumF, and the replacement
  unfold fam
  rw [gl_tsum]
  have rep := sumF_replace (fun k => (t * (if Nat.beq k i0 then 1 + 14 * k + 6 * p else 1 + 14 * k)) % (14 * p))
    (fun k => (t * (1 + 14 * k)) % (14 * p)) i0 (fun k hk => by
      have : Nat.beq k i0 = false := by
        cases e : Nat.beq k i0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) hk
      show (t * (if Nat.beq k i0 = true then _ else _)) % _ = _
      rw [this]; rfl) p hi
  rw [coset_sum t p hp htp] at rep
  have bi : Nat.beq i0 i0 = true := beq_refl' i0
  have f0 : (t * (if Nat.beq i0 i0 = true then 1 + 14 * i0 + 6 * p else 1 + 14 * i0)) % (14 * p)
      = p * (((t % 14) * (x0 % 14) + 6 * (t % 14)) % 14) := by
    rw [bi]
    show (t * (1 + 14 * i0 + 6 * p)) % (14 * p) = _
    have e : t * (1 + 14 * i0 + 6 * p) = p * (t * x0 + 6 * t) := by
      calc t * (1 + 14 * i0 + 6 * p) = t * (1 + 14 * i0) + 6 * p * t := by lib_nat
        _ = t * (p * x0) + 6 * p * t := by rw [hx]
        _ = _ := by lib_nat
    rw [e, mod_pmul p _ hp, lin_mod' 14 t x0 h14]
  have g0 : (t * (1 + 14 * i0)) % (14 * p) = p * (((t % 14) * (x0 % 14)) % 14) := by
    have e : t * (1 + 14 * i0) = p * (t * x0) := by rw [hx]; lib_nat
    rw [e, mod_pmul p _ hp, mul_mod' 14 t x0 h14]
  have rep' : sumF (fun k => (t * (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k)) % (14 * p)) p
      + (t * (1 + 14 * i0)) % (14 * p)
      = p * (t % 14) + 14 * sumF (fun i => i) p + (t * (if Nat.beq i0 i0 = true then 1 + 14 * i0 + 6 * p else 1 + 14 * i0)) % (14 * p) := rep
  rw [f0, g0] at rep'
  -- rep' : T + p·u = p·r + 14·S + p·u'   with   r + u' = 7 + u
  generalize sumF (fun k => (t * (if Nat.beq k i0 = true then 1 + 14 * k + 6 * p else 1 + 14 * k)) % (14 * p)) p = T at rep' ⊢
  generalize ((t % 14) * (x0 % 14)) % 14 = u at rep' cond
  generalize ((t % 14) * (x0 % 14) + 6 * (t % 14)) % 14 = u' at rep' cond
  generalize t % 14 = r at rep' cond
  have sid := sum_id p
  generalize sumF (fun i => i) p = S at rep' sid
  have hT : T = 7 * p + 14 * S := by
    apply add_right_cancel' T (7 * p + 14 * S) (p * u)
    calc T + p * u = p * r + 14 * S + p * u' := rep'
      _ = p * (r + u') + 14 * S := by lib_nat
      _ = p * (7 + u) + 14 * S := by rw [cond]
      _ = _ := by lib_nat
  rw [hT]
  calc 7 * p + 14 * S + (7 * p + 14 * S) = 14 * (S + S + p) := by lib_nat
    _ = 14 * (p * p) := by rw [sid]
    _ = _ := by lib_nat

/-- **The family F_p is balanced.** -/
theorem fam_bal (p i0 x0 : Nat) (hp : 0 < p) (hi : i0 < p) (hx : 1 + 14 * i0 = p * x0)
    (hs : fcond (x0 % 14) = true) : bal (14 * p) (fam p i0) = true := by
  unfold bal FermatPrime.units
  apply all_filter
  intro t ht
  have hg : Nat.gcd t (14 * p) = 1 := Nat.eq_of_beq_eq_true ht
  have e := fam_tsum p i0 x0 t hp hi hx hs hg
  have hl : (fam p i0).length = p := gl_len _ p
  rw [hl, e]
  exact beq_refl' _

/-- instances: p = 5 (the m = 70 seed), p = 17 (m = 238), p = 29 (m = 406) -/
theorem inst5 : bal 70 (fam 5 1) = true := fam_bal 5 1 3 (Nat.succ_pos 4) (Nat.succ_lt_succ (Nat.succ_pos 3)) rfl rfl
theorem inst17 : bal 238 (fam 17 6) = true := fam_bal 17 6 5 (Nat.succ_pos 16) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 6) (Nat.le_add_left 7 10)) rfl rfl
theorem inst29 : bal 406 (fam 29 2) = true := fam_bal 29 2 1 (Nat.succ_pos 28) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 26)) rfl rfl
theorem fam5_eq : fam 5 1 = [57, 43, 29, 45, 1] := rfl

end FamBal

#print axioms FamBal.add_right_cancel'
#print axioms FamBal.beq_refl'
#print axioms FamBal.all_filter
#print axioms FamBal.all_mem
#print axioms FamBal.sum_id
#print axioms FamBal.fam_tsum
#print axioms FamBal.fam_bal
#print axioms FamBal.inst5
#print axioms FamBal.inst17
#print axioms FamBal.inst29
#print axioms FamBal.fam5_eq
