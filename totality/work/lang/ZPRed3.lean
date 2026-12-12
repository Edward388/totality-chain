/-
  lang/ZPRed3 — the remainder modulo a monic g has no coefficients from deg g on, and "zero in ℚ[y]/(g)"
  (GalFin.ZeroIn) means "a multiple of g" (tool P1b3).
    len_trim, len_take       |trimZ p| ≤ |p|, |take m p| ≤ m
    not_lt_le                ¬ (n < L) ⇒ L ≤ n
    cf_short                 |t| ≤ n ⇒ cf t (i + n) = 0
    red_small                cf (reduceF fuel g p) (i + deg g) = 0 when |trimZ p| ≤ fuel + deg g
    reduce_small             cf (reduce g p) (i + deg g) = 0
    zero_dvd                 ZeroIn g p ⇒ p = q g coefficientwise
  Lean 4 core plus lang/ZPRed2, lang/GalFin; proofs by hand, no axioms.
-/
import lang.ZPRed2
import lang.GalFin

namespace ZPRed3

open NumField ZPDeg ZPDeg2 ZPRed ZPRed2 GalFin

theorem len_trim : ∀ p : ZP, (trimZ p).length ≤ p.length
  | [] => Nat.le_refl 0
  | a :: p => by
    rw [trim_cons]
    have ih := len_trim p
    cases ht : trimZ p with
    | nil =>
      cases isZ a with
      | false => exact Nat.succ_le_succ (Nat.zero_le _)
      | true => exact Nat.zero_le _
    | cons b q =>
      rw [ht] at ih
      exact Nat.succ_le_succ ih

theorem len_take : ∀ (p : ZP) (m : Nat), (p.take m).length ≤ m
  | [], m => by cases m <;> exact Nat.zero_le _
  | _ :: _, 0 => Nat.le_refl 0
  | _ :: p, m + 1 => Nat.succ_le_succ (len_take p m)

theorem not_lt_le (n L : Nat) (h : ¬ (n < L)) : L ≤ n :=
  match tri L n with
  | Or.inl e => by rw [e]; exact Nat.le_refl n
  | Or.inr (Or.inl ⟨k, e⟩) => by rw [e]; exact Nat.le_trans (Nat.le_succ L) (le_add k (L + 1))
  | Or.inr (Or.inr ⟨k, e⟩) => absurd (by rw [e]; exact le_add k (n + 1)) h

theorem cf_short (t : ZP) (n : Nat) (h : t.length ≤ n) (i : Nat) : cf t (i + n) = 0 :=
  match le_ex h with
  | ⟨e, he⟩ => by
    rw [he, show i + (e + t.length) = (i + e) + t.length by lib_nat]
    exact cf_len t (i + e)

theorem red_small (g : ZP) : ∀ (fuel : Nat) (p : ZP), (trimZ p).length ≤ fuel + degZ g →
    ∀ i, cf (reduceF fuel g p) (i + degZ g) = 0
  | 0, p, h, i => by
    show cf p (i + degZ g) = 0
    rw [← cf_trim p]
    exact cf_short _ _ (by rw [zadd] at h; exact h) i
  | k + 1, p, h, i => by
    have e : reduceF (k + 1) g p =
        (if degZ g < (trimZ p).length then reduceF k g (redStep g (trimZ p)) else trimZ p) := rfl
    rw [e]
    by_cases hlt : degZ g < (trimZ p).length
    · rw [iteT hlt]
      apply red_small g k
      cases ht : trimZ p with
      | nil => rw [ht] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      | cons a t =>
        rw [ht] at h
        have h1 : (trimZ (redStep g (a :: t))).length ≤ t.length :=
          Nat.le_trans (len_trim _) (Nat.le_trans (len_trim _) (len_take _ t.length))
        exact Nat.le_trans h1 (Nat.le_of_succ_le_succ (by rw [show k + 1 + degZ g = (k + degZ g) + 1 by lib_nat] at h; exact h))
    · rw [iteF hlt]
      exact cf_short _ _ (not_lt_le _ _ hlt) i

theorem le_add_r (a b : Nat) : a ≤ a + b := by
  rw [show a + b = b + a by lib_nat]; exact le_add b a

theorem reduce_small (g p : ZP) (i : Nat) : cf (reduce g p) (i + degZ g) = 0 :=
  red_small g p.length p (Nat.le_trans (len_trim p) (le_add_r p.length (degZ g))) i

/-- **zero in ℚ[y]/(g) is a multiple of g**. -/
theorem zero_dvd (g p : ZP) (hg : Monic g) (hz : ZeroIn g p) :
    Exists fun q : ZP => ∀ i, cf p i = cf (mulZ q g) i :=
  match reduce_congr g hg p with
  | ⟨q, hq⟩ => ⟨q, fun i => by rw [hq i, hz i, cf_nil]; lib_int⟩

end ZPRed3

#print axioms ZPRed3.len_trim
#print axioms ZPRed3.len_take
#print axioms ZPRed3.not_lt_le
#print axioms ZPRed3.cf_short
#print axioms ZPRed3.red_small
#print axioms ZPRed3.le_add_r
#print axioms ZPRed3.reduce_small
#print axioms ZPRed3.zero_dvd
