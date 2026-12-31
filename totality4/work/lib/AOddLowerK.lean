/-
  lib/AOddLowerK.lean — T46 shared library (size lower bounds for odd perfect numbers from any prime table):
    gapR, gapB       Bool check: every Q with b < Q < b' has Q + 1 composite (compF)
    gapB_sound       gapB b b' = true  ⇒  gap b b'  (no prime P + 1 strictly between)
    validBB          Bool check of consecutive gaps of a table;  validBB_sound : validBB B = true ⇒ validB B
    bound_cov        increasing primes starting at ≥ b dominate a gap-valid table (any lengths)
    fsT              fsT [b_1, ..., b_k] = (Π_{i<k} (b_i + 1))² · (b_k + 1)
    fsT_le           entrywise bounds, table not longer than L  ⇒  fsT B ≤ fs L
    euler_ge_tab     increasing odd primes in Euler form, gap-valid table from 2, k ≤ ω  ⇒  fsT B ≤ n
    perfect_ge_tab   odd perfect, gap-valid table from 2, |B| ≤ ω  ⇒  fsT B ≤ n
    odd_perfect_ge6  odd perfect  ⇒  15015² · 17 ≤ n  (instance with ω ≥ 6)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddLower
import lib.AOmega5

namespace LibAOddLowerK
open LibAOddPerfectList LibAOddEuler LibANoSets LibAOddPerfectNo3 LibABoxCheck LibAOddLower LibABoxRange

theorem or_split {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

/-! ### Computable prime gaps -/

/-- `gapR Q b' f`: every `R` with `Q ≤ R < b'` has `R + 1` composite (fuel `f`). -/
def gapR (b' : Nat) : Nat → Nat → Bool
  | Q, 0 => Nat.ble b' Q
  | Q, f + 1 => Nat.ble b' Q || (compF (Q + 1) && gapR b' (Q + 1) f)

theorem gapR_sound (b' : Nat) : ∀ f Q, gapR b' Q f = true →
    ∀ R, LibPrimePow.Prime (R + 1) → Q ≤ R → b' ≤ R
  | 0, Q, h, R, _, hR => Nat.le_trans (Nat.le_of_ble_eq_true h) hR
  | f + 1, Q, h, R, hp, hR => by
    cases or_split h with
    | inl h1 => exact Nat.le_trans (Nat.le_of_ble_eq_true h1) hR
    | inr h2 =>
      obtain ⟨hc, hr⟩ := and_split h2
      cases Nat.eq_or_lt_of_le hR with
      | inl e => rw [← e] at hp; exact (not_prime_compF hc hp).elim
      | inr l => exact gapR_sound b' f (Q + 1) hr R hp l

def gapB (b b' : Nat) : Bool := gapR b' (b + 1) b'

theorem gapB_sound {b b' : Nat} (h : gapB b b' = true) : gap b b' :=
  fun Q hq hl => gapR_sound b' b' (b + 1) h Q hq hl

def validBB : List Nat → Bool
  | [] => true
  | [_] => true
  | b :: b' :: B => gapB b b' && validBB (b' :: B)

theorem validBB_sound : ∀ B : List Nat, validBB B = true → validB B
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b' :: B, h => by
    obtain ⟨h1, h2⟩ := and_split h
    exact ⟨gapB_sound h1, validBB_sound (b' :: B) h2⟩

/-! ### Domination by a table, any lengths -/

theorem bound_cov : ∀ (b : Nat) (B : List Nat) (L : List (Nat × Nat)), validB (b :: B) → primesP L → chainP L →
    headGe b L → allLe (b :: B) L
  | _, _, [], _, _, _, _ => trivial
  | _, [], _ :: _, _, _, _, hh => ⟨hh, trivial⟩
  | _, _ :: _, [_], _, _, _, hh => ⟨hh, trivial⟩
  | _, b' :: B, _ :: y :: L, hv, hp, hc, hh =>
    ⟨hh, bound_cov b' B (y :: L) hv.2 hp.2 hc.2 (hv.1 y.1 hp.2.1 (Nat.lt_of_le_of_lt hh hc.1))⟩

def fsT : List Nat → Nat
  | [] => 1
  | [b] => b + 1
  | b :: c :: B => (b + 1) * (b + 1) * fsT (c :: B)

/-- `covers B L`: `L` is at least as long as `B`. -/
def covers : List Nat → List (Nat × Nat) → Prop
  | [], _ => True
  | _ :: _, [] => False
  | _ :: B, _ :: L => covers B L

theorem covers_of_len : ∀ (B : List Nat) (L : List (Nat × Nat)), B.length ≤ L.length → covers B L
  | [], _, _ => trivial
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ :: B, _ :: L, h => covers_of_len B L (Nat.le_of_succ_le_succ h)

theorem fsT_le : ∀ (b : Nat) (B : List Nat) (x : Nat × Nat) (L : List (Nat × Nat)),
    allLe (b :: B) (x :: L) → covers (b :: B) (x :: L) → fsT (b :: B) ≤ fs (x :: L)
  | _, [], x, L, ha, _ => Nat.le_trans (Nat.succ_le_succ ha.1) (fs_ge_head x L)
  | _, _ :: _, _, [], _, hc => hc.elim
  | b, c :: B, x, y :: L, ha, hc => by
    show (b + 1) * (b + 1) * fsT (c :: B) ≤ (x.1 + 1) * (x.1 + 1) * fs (y :: L)
    have s := Nat.succ_le_succ ha.1
    exact Nat.mul_le_mul (Nat.mul_le_mul s s) (fsT_le c B y L ha.2 hc)

/-! ### Lower bounds -/

/-- **Increasing odd primes in Euler form, at least as many as a gap-valid table starting at 3, give n ≥ fsT.** -/
theorem euler_ge_tab (B : List Nat) (hv : validBB (2 :: B) = true) (x : Nat × Nat) (L : List (Nat × Nat))
    (hp : primesP (x :: L)) (hc : chainP (x :: L)) (ho : oddsP (x :: L)) (hpos : posE (x :: L))
    (he : eulerP (x :: L)) (hk : covers (2 :: B) (x :: L)) : fsT (2 :: B) ≤ nval (x :: L) := by
  have hh : headGe 2 (x :: L) := LibAOmega4Box.two_le_odd hp.1 ho.1
  have ha := bound_cov 2 B (x :: L) (validBB_sound _ hv) hp hc hh
  exact Nat.le_trans (fsT_le 2 B x L ha hk) (euler_lb _ he hpos hc)

/-- **An odd perfect number with at least |B| + 1 distinct prime factors is at least fsT (2 :: B).** -/
theorem perfect_ge_tab (B : List Nat) (hv : validBB (2 :: B) = true) (L : List (Nat × Nat))
    (hp : primesP L) (hc : chainP L) (ho : oddsP L) (hpos : posE L) (h : Perf L)
    (hk : B.length + 1 ≤ L.length) : fsT (2 :: B) ≤ nval L := by
  have he := euler_form L hp (chain_distinct L hc) ho h
  cases L with
  | nil => exact absurd hk (Nat.not_succ_le_zero _)
  | cons x L => exact euler_ge_tab B hv x L hp hc ho hpos he (covers_of_len (2 :: B) (x :: L) hk)

theorem tab6 : validBB [2, 4, 6, 10, 12, 16] = true := by decide

/-- **An odd perfect number is at least 15015² · 17 (table form, via ω ≥ 6).** -/
theorem odd_perfect_ge6 (L : List (Nat × Nat)) (hp : primesP L) (hc : chainP L) (ho : oddsP L) (hpos : posE L)
    (h : Perf L) : 15015 * 15015 * 17 ≤ nval L :=
  perfect_ge_tab [4, 6, 10, 12, 16] tab6 L hp hc ho hpos h (LibAOmega5.omega_ge6 L hp hc ho hpos h)

/-- The first 25 odd primes (as p − 1) form a gap-valid table. -/
theorem tab25 : validBB [2, 4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66, 70, 72, 78, 82, 88, 96, 100] = true := by
  decide

end LibAOddLowerK

#print axioms LibAOddLowerK.gapB_sound
#print axioms LibAOddLowerK.validBB_sound
#print axioms LibAOddLowerK.bound_cov
#print axioms LibAOddLowerK.fsT_le
#print axioms LibAOddLowerK.euler_ge_tab
#print axioms LibAOddLowerK.perfect_ge_tab
#print axioms LibAOddLowerK.odd_perfect_ge6
#print axioms LibAOddLowerK.tab25

#print axioms LibAOddLowerK.or_split
#print axioms LibAOddLowerK.and_split
#print axioms LibAOddLowerK.gapR_sound
#print axioms LibAOddLowerK.covers_of_len
#print axioms LibAOddLowerK.tab6
