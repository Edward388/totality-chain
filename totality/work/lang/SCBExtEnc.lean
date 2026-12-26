/-
  lang/SCBExtEnc — SC_MAP step S4g route G5, weight bookkeeping (1): base-4 coding of digit lists by natural numbers,
  without Nat division. A natural number i is the pair (first g base-4 digits, tail):
      q4 n = (n / 4, n % 4) by recursion (q4_spec: r + 4 q = n, r < 4; q4_add4; q4_enc: q4 (d + 4 m) = (m, d)),
      dec g i = digits, tl g i = tail, enc s t = s_0 + 4 (s_1 + 4 (… + 4 t)),
      enc (dec g i) (tl g i) = i                    (enc_dec, every index is a code: no junk indices)
      Valid g s → dec g (enc s t) = s ∧ tl g (enc s t) = t        (dec_enc)
  so vectors on Nat are vectors on Λ^*(Q^(2g)) ⊗ (spectator tail), and the operators of lang/SCBExtSl2 act on Nat-indexed
  vectors as lang/SCBInjSl2 and lang/SCBSurjSl2 require.
    step, q4, Valid, dec, tl, enc, lt4_absurd, lt_1_4, lt_2_4, lt_3_4, lt_0_4, step_spec, q4_spec, step4, q4_add4, q4_small, q4_enc, enc_dec, dec_enc
  Lean 4 core plus lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lib.Semi

namespace SCBExtEnc

/-- one step of counting with base-4 carry. -/
def step : Nat × Nat → Nat × Nat
  | (q, 0) => (q, 1)
  | (q, 1) => (q, 2)
  | (q, 2) => (q, 3)
  | (q, 3) => (q + 1, 0)
  | (q, r + 4) => (q, r + 5)

/-- (quotient, remainder) of n by 4. -/
def q4 : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => step (q4 n)

/-- s is a list of g base-4 digits. -/
def Valid : Nat → List Nat → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | g + 1, d :: s => d < 4 ∧ Valid g s

/-- the first g base-4 digits. -/
def dec : Nat → Nat → List Nat
  | 0, _ => []
  | g + 1, i => (q4 i).2 :: dec g (q4 i).1

/-- what is left after g digits. -/
def tl : Nat → Nat → Nat
  | 0, i => i
  | g + 1, i => tl g (q4 i).1

/-- the code of digits s followed by tail t. -/
def enc : List Nat → Nat → Nat
  | [], t => t
  | d :: s, t => d + 4 * enc s t

theorem lt4_absurd (r : Nat) (h : r + 4 < 4) : False :=
  Nat.not_succ_le_zero r (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))

theorem lt_1_4 : 1 < 4 := Nat.le.step (Nat.le.step Nat.le.refl)
theorem lt_2_4 : 2 < 4 := Nat.le.step Nat.le.refl
theorem lt_3_4 : 3 < 4 := Nat.le.refl
theorem lt_0_4 : 0 < 4 := Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))

theorem step_spec (q : Nat) : ∀ r, r < 4 → (step (q, r)).2 + 4 * (step (q, r)).1 = r + 4 * q + 1 ∧ (step (q, r)).2 < 4
  | 0, _ => ⟨(by show 1 + 4 * q = 0 + 4 * q + 1; lib_nat), lt_1_4⟩
  | 1, _ => ⟨(by show 2 + 4 * q = 1 + 4 * q + 1; lib_nat), lt_2_4⟩
  | 2, _ => ⟨(by show 3 + 4 * q = 2 + 4 * q + 1; lib_nat), lt_3_4⟩
  | 3, _ => ⟨(by show 0 + 4 * (q + 1) = 3 + 4 * q + 1; lib_nat), lt_0_4⟩
  | r + 4, h => (lt4_absurd r h).elim

/-- **n = r + 4 q with r < 4.** -/
theorem q4_spec : ∀ n, (q4 n).2 + 4 * (q4 n).1 = n ∧ (q4 n).2 < 4
  | 0 => ⟨rfl, lt_0_4⟩
  | n + 1 => by
    have ih := q4_spec n
    show (step (q4 n)).2 + 4 * (step (q4 n)).1 = n + 1 ∧ (step (q4 n)).2 < 4
    revert ih
    generalize q4 n = p
    intro ih
    cases p with
    | mk q r =>
      have hs := step_spec q r ih.2
      have e : r + 4 * q = n := ih.1
      refine ⟨hs.1.trans ?_, hs.2⟩
      rw [e]

theorem step4 (q : Nat) : ∀ r, r < 4 → step (step (step (step (q, r)))) = (q + 1, r)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | r + 4, h => (lt4_absurd r h).elim

theorem q4_add4 (n : Nat) : q4 (n + 4) = ((q4 n).1 + 1, (q4 n).2) := by
  have hs := (q4_spec n).2
  show step (step (step (step (q4 n)))) = ((q4 n).1 + 1, (q4 n).2)
  revert hs
  generalize q4 n = p
  intro hs
  cases p with
  | mk q r => exact step4 q r hs

theorem q4_small : ∀ d, d < 4 → q4 d = (0, d)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | r + 4, h => (lt4_absurd r h).elim

/-- **q4 (d + 4 m) = (m, d) for a digit d.** -/
theorem q4_enc (d : Nat) (hd : d < 4) : ∀ m, q4 (d + 4 * m) = (m, d)
  | 0 => q4_small d hd
  | m + 1 => by
    have e : d + 4 * (m + 1) = d + 4 * m + 4 := by lib_nat
    rw [e, q4_add4 (d + 4 * m), q4_enc d hd m]

/-- **every index is the code of its digits and tail.** -/
theorem enc_dec : ∀ g i, enc (dec g i) (tl g i) = i
  | 0, _ => rfl
  | g + 1, i => by
    show (q4 i).2 + 4 * enc (dec g (q4 i).1) (tl g (q4 i).1) = i
    rw [enc_dec g (q4 i).1]
    exact (q4_spec i).1

/-- **decoding a code gives back the digits and the tail.** -/
theorem dec_enc : ∀ g s t, Valid g s → dec g (enc s t) = s ∧ tl g (enc s t) = t
  | 0, [], _, _ => ⟨rfl, rfl⟩
  | 0, _ :: _, _, h => False.elim h
  | _ + 1, [], _, h => False.elim h
  | g + 1, d :: s, t, h => by
    have h' : d < 4 ∧ Valid g s := h
    have ih := dec_enc g s t h'.2
    have hq : q4 (enc (d :: s) t) = (enc s t, d) := q4_enc d h'.1 (enc s t)
    constructor
    · show (q4 (enc (d :: s) t)).2 :: dec g (q4 (enc (d :: s) t)).1 = d :: s
      rw [hq]
      show d :: dec g (enc s t) = d :: s
      rw [ih.1]
    · show tl g (q4 (enc (d :: s) t)).1 = t
      rw [hq]
      exact ih.2

end SCBExtEnc

#print axioms SCBExtEnc.step
#print axioms SCBExtEnc.q4
#print axioms SCBExtEnc.Valid
#print axioms SCBExtEnc.dec
#print axioms SCBExtEnc.tl
#print axioms SCBExtEnc.enc
#print axioms SCBExtEnc.lt4_absurd
#print axioms SCBExtEnc.lt_1_4
#print axioms SCBExtEnc.lt_2_4
#print axioms SCBExtEnc.lt_3_4
#print axioms SCBExtEnc.lt_0_4
#print axioms SCBExtEnc.step_spec
#print axioms SCBExtEnc.q4_spec
#print axioms SCBExtEnc.step4
#print axioms SCBExtEnc.q4_add4
#print axioms SCBExtEnc.q4_small
#print axioms SCBExtEnc.q4_enc
#print axioms SCBExtEnc.enc_dec
#print axioms SCBExtEnc.dec_enc
