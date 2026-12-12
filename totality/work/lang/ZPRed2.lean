/-
  lang/ZPRed2 — one division step and the remainder (NumField.redStep, reduce) for a monic divisor (tool P1b2):
    red_step      p = a :: t, |t| = d + deg g:  redStep g p = p − c x^d g  coefficientwise, c = top coefficient of p
    red_congr     for every fuel, p = reduceF fuel g p + q g for some q (coefficientwise)
    reduce_congr  p = reduce g p + q g
  Lean 4 core plus lang/ZPRed; proofs by hand, no axioms.
-/
import lang.ZPRed

namespace ZPRed2

open NumField ZPDeg ZPDeg2 ZPRed

theorem zadd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zadd n)

theorem le_add : ∀ j n : Nat, n ≤ j + n
  | 0, n => by rw [zadd]; exact Nat.le_refl n
  | j + 1, n => by
    rw [show j + 1 + n = (j + n) + 1 by lib_nat]
    exact Nat.le.step (le_add j n)

/-- i < k or i = j + k. -/
theorem split (i k : Nat) : i < k ∨ (Exists fun j => i = j + k) :=
  match tri i k with
  | Or.inl h => Or.inr ⟨0, by rw [h, zadd]⟩
  | Or.inr (Or.inl ⟨e, h⟩) => Or.inl (by rw [h]; exact le_add e (i + 1))
  | Or.inr (Or.inr ⟨e, h⟩) => Or.inr ⟨e + 1, by rw [h]; lib_nat⟩

theorem sub_cancel : ∀ n d : Nat, (d + n) - n = d
  | 0, _ => rfl
  | n + 1, d => by
    show Nat.pred ((d + (n + 1)) - n) = d
    rw [show d + (n + 1) = (d + 1) + n by lib_nat, sub_cancel n (d + 1)]
    rfl

theorem le_ex : ∀ {n m : Nat}, n ≤ m → Exists fun d => m = d + n
  | _, _, Nat.le.refl => ⟨0, (zadd _).symm⟩
  | _, _, Nat.le.step h => match le_ex h with
    | ⟨d, e⟩ => ⟨d + 1, by rw [e]; lib_nat⟩

/-- the shifted multiple written by redStep equals the product (0^d ++ [c]) g. -/
theorem shift_eq (c : Int) (g : ZP) (d j : Nat) :
    cf (List.replicate d 0 ++ scZ c (trimZ g)) j = cf (mulZ (List.replicate d 0 ++ [c]) g) j :=
  match split j d with
  | Or.inl h => (cf_rep_low _ d j h).trans (cf_mul_rep_low c g d j h).symm
  | Or.inr ⟨j', e⟩ => by
    rw [e, cf_rep, cf_mul_rep, cf_scZ, cf_trim]

/-- **one division step**. -/
theorem red_step (g : ZP) (hg : Monic g) (a : Int) (t : ZP) (d : Nat) (hd : t.length = d + degZ g) (i : Nat) :
    cf (redStep g (a :: t)) i = cf (a :: t) i - cf (mulZ (List.replicate d 0 ++ [cf (a :: t) t.length]) g) i := by
  have tg := monic_top g hg
  show cf (trimZ ((addZ (a :: t) (negZ (List.replicate (t.length - degZ g) 0
      ++ scZ (cf (a :: t) t.length) (trimZ g)))).take t.length)) i = _
  rw [cf_trim, hd, sub_cancel]
  rw [← hd]
  have hU : ∀ j, cf (addZ (a :: t) (negZ (List.replicate d 0 ++ scZ (cf (a :: t) t.length) (trimZ g)))) j
      = cf (a :: t) j - cf (mulZ (List.replicate d 0 ++ [cf (a :: t) t.length]) g) j := fun j => by
    rw [cf_addZ, cf_negZ, shift_eq]; lib_int
  match split i t.length with
  | Or.inl h => rw [cf_take_low _ _ _ h, hU]
  | Or.inr ⟨i', e⟩ =>
    rw [e, cf_take_high]
    cases i' with
    | zero =>
      rw [zadd]
      have e2 : t.length = degZ g + d := by rw [hd]; lib_nat
      have m := cf_mul_rep (cf (a :: t) t.length) g d (degZ g)
      rw [← e2, tg.2] at m
      rw [m]; lib_int
    | succ j =>
      have z1 : cf (a :: t) (j + 1 + t.length) = 0 := by
        rw [show j + 1 + t.length = (j + t.length) + 1 by lib_nat]
        exact cf_len t j
      have m := cf_mul_rep (cf (a :: t) t.length) g d (j + (degZ g + 1))
      rw [tg.1 j, show j + (degZ g + 1) + d = j + 1 + t.length by rw [hd]; lib_nat] at m
      rw [z1, m]; lib_int

theorem iteT {α : Type} {c : Prop} [d : Decidable c] (h : c) (a b : α) : @ite α c d a b = a :=
  match d with
  | isTrue _ => rfl
  | isFalse hn => absurd h hn

theorem iteF {α : Type} {c : Prop} [d : Decidable c] (h : ¬ c) (a b : α) : @ite α c d a b = b :=
  match d with
  | isTrue hc => absurd hc h
  | isFalse _ => rfl

theorem add_assoc_int (x y z : Int) : x + (y + z) = (x + y) + z := by lib_int

/-- **the remainder is congruent to p**: p = reduceF fuel g p + q g coefficientwise. -/
theorem red_congr (g : ZP) (hg : Monic g) : ∀ (fuel : Nat) (p : ZP),
    Exists fun q : ZP => ∀ i, cf p i = cf (reduceF fuel g p) i + cf (mulZ q g) i
  | 0, p => ⟨[], fun i => by
      show cf p i = cf p i + cf [] i
      rw [cf_nil]; lib_int⟩
  | k + 1, p => by
    have e : reduceF (k + 1) g p =
        (if degZ g < (trimZ p).length then reduceF k g (redStep g (trimZ p)) else trimZ p) := rfl
    rw [e]
    by_cases hlt : degZ g < (trimZ p).length
    · rw [iteT hlt]
      cases ht : trimZ p with
      | nil => rw [ht] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      | cons a t =>
        rw [ht] at hlt
        match le_ex (Nat.le_of_lt_succ hlt) with
        | ⟨d, hd⟩ =>
          match red_congr g hg k (redStep g (a :: t)) with
          | ⟨q', hq'⟩ =>
            refine ⟨addZ q' (List.replicate d 0 ++ [cf (a :: t) t.length]), fun i => ?_⟩
            rw [cf_mul_addZ, add_assoc_int, ← hq' i, red_step g hg a t d hd i, ← ht, cf_trim p i]
            lib_int
    · rw [iteF hlt]
      exact ⟨[], fun i => by rw [cf_trim]; show cf p i = cf p i + cf [] i; rw [cf_nil]; lib_int⟩

/-- **p = reduce g p + q g**. -/
theorem reduce_congr (g : ZP) (hg : Monic g) (p : ZP) :
    Exists fun q : ZP => ∀ i, cf p i = cf (reduce g p) i + cf (mulZ q g) i :=
  red_congr g hg p.length p

end ZPRed2

#print axioms ZPRed2.zadd
#print axioms ZPRed2.le_add
#print axioms ZPRed2.split
#print axioms ZPRed2.sub_cancel
#print axioms ZPRed2.le_ex
#print axioms ZPRed2.shift_eq
#print axioms ZPRed2.red_step
#print axioms ZPRed2.add_assoc_int
#print axioms ZPRed2.iteT
#print axioms ZPRed2.iteF
#print axioms ZPRed2.red_congr
#print axioms ZPRed2.reduce_congr
