/-
  lib/acc/AccMajSym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, maj_sym of window 5, answer of
  2026-12-19 11:44 PST): many SYM∘AND seeds combined into one SYM∘AND gate. Seed i has an AND list L_i with at most B
  gates and a reading f_i : Nat → Bool. The combined list catS B Sd puts seed i at the (B+1)-ary digit i (Horner form:
  L_0, then B + 1 copies of the rest), so its count of true ANDs is Σ_i (B+1)^i c_i with every c_i ≤ B, and the digit
  reader cntF recovers the number of seeds i with f_i (c_i). Hence any function of that number (e.g. the majority) is
  a symmetric function of one count of true AND gates; the combined list has fewer than (B+1)^S gates.
    cntA_le, catS, cntF, cntT         counts, the combined list, the digit reader, the seed count
    cnt_catS, digit_step              count of the combined list (Horner), one digit
    maj_sym                           cntF B Sd (#true ANDs of catS B Sd at b) = #{i : f_i (#true ANDs of L_i at b)}
    len_catS                          lenL (catS B Sd) + 1 ≤ (B+1)^S
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymSeed

namespace LibAccMajSym
open LibMod LibAccPolAnd LibAccSymSeed LibAccSeedPrefix

theorem cntA_le (b : Nat → Bool) : ∀ l, cntA b l ≤ lenL l
  | [] => Nat.le_refl 0
  | ms :: l => by
    show (match allT b ms with | true => 1 | false => 0) + cntA b l ≤ lenL l + 1
    rw [Nat.add_comm]
    cases allT b ms with
    | true => exact Nat.add_le_add_right (cntA_le b l) 1
    | false => exact Nat.le_trans (cntA_le b l) (Nat.le_succ _)

abbrev Seeds := List (List (List Nat) × (Nat → Bool))

/-- the combined AND list, Horner form in base B + 1. -/
def catS (B : Nat) : Seeds → List (List Nat)
  | [] => []
  | (L, _) :: Sd => appL L (repK (catS B Sd) (B + 1))

def bN : Bool → Nat
  | true => 1
  | false => 0

/-- the digit reader: Σ_i [f_i (digit i of N)]. -/
def cntF (B : Nat) : Seeds → Nat → Nat
  | [], _ => 0
  | (_, f) :: Sd, N => bN (f (md (B + 1) N)) + cntF B Sd (dv (B + 1) N)

/-- the number of seeds whose reading of its own count is true. -/
def cntT (b : Nat → Bool) : Seeds → Nat
  | [] => 0
  | (L, f) :: Sd => bN (f (cntA b L)) + cntT b Sd

def LenLe (B : Nat) : Seeds → Prop
  | [] => True
  | (L, _) :: Sd => lenL L ≤ B ∧ LenLe B Sd

theorem cnt_catS (b : Nat → Bool) (B : Nat) (L : List (List Nat)) (f : Nat → Bool) (Sd : Seeds) :
    cntA b (catS B ((L, f) :: Sd)) = cntA b L + (B + 1) * cntA b (catS B Sd) := by
  show cntA b (appL L (repK (catS B Sd) (B + 1))) = _
  rw [cntA_app, cntA_repK]

theorem digit_step (B c R : Nat) (hc : c < B + 1) : md (B + 1) (c + (B + 1) * R) = c ∧ dv (B + 1) (c + (B + 1) * R) = R :=
  md_unique hc (Nat.add_comm _ _)

/-- **maj_sym: one count of true ANDs carries every seed's count.** -/
theorem maj_sym (b : Nat → Bool) (B : Nat) : ∀ Sd : Seeds, LenLe B Sd →
    cntF B Sd (cntA b (catS B Sd)) = cntT b Sd
  | [], _ => rfl
  | (L, f) :: Sd, ⟨h1, h2⟩ => by
    rw [cnt_catS]
    have hc : cntA b L < B + 1 := Nat.lt_succ_of_le (Nat.le_trans (cntA_le b L) h1)
    have hd := digit_step B (cntA b L) (cntA b (catS B Sd)) hc
    show bN (f (md (B + 1) _)) + cntF B Sd (dv (B + 1) _) = bN (f (cntA b L)) + cntT b Sd
    rw [hd.1, hd.2, maj_sym b B Sd h2]

def lenS : Seeds → Nat
  | [] => 0
  | _ :: Sd => lenS Sd + 1

/-- **Size: fewer than (B+1)^S gates.** -/
theorem len_catS (B : Nat) : ∀ Sd : Seeds, LenLe B Sd → lenL (catS B Sd) + 1 ≤ (B + 1) ^ lenS Sd
  | [], _ => Nat.le_refl 1
  | (L, f) :: Sd, ⟨h1, h2⟩ => by
    show lenL (appL L (repK (catS B Sd) (B + 1))) + 1 ≤ (B + 1) ^ lenS Sd * (B + 1)
    rw [lenL_app, lenL_repK]
    have ih := len_catS B Sd h2
    have h3 : (B + 1) * (lenL (catS B Sd) + 1) ≤ (B + 1) * (B + 1) ^ lenS Sd := Nat.mul_le_mul_left _ ih
    rw [Nat.mul_comm ((B + 1) ^ lenS Sd)]
    generalize (B + 1) ^ lenS Sd = Q at h3 ⊢
    generalize lenL (catS B Sd) = R at h3 ⊢
    have e : (B + 1) * (R + 1) = (B + 1) * R + B + 1 := by lib_nat
    rw [e] at h3
    have h4 : lenL L + (B + 1) * R + 1 ≤ (B + 1) * R + B + 1 := by
      have e2 : (B + 1) * R + B + 1 = B + (B + 1) * R + 1 := by lib_nat
      rw [e2]; exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) 1
    exact Nat.le_trans h4 h3

end LibAccMajSym

#print axioms LibAccMajSym.cntA_le
#print axioms LibAccMajSym.cnt_catS
#print axioms LibAccMajSym.digit_step
#print axioms LibAccMajSym.maj_sym
#print axioms LibAccMajSym.len_catS
