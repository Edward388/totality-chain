/-
  bsd/BoxN.lean — T39 goal G906a4-3d2f-5a: the empty box of NoPoint3.no_point3 by an enumeration rfl.
  For y² = x³ − n²x, a reduced point P = (u/d², v/d³) with v ≠ 0 has v² = u(u² − n²d⁴). If μ(P) = u² + d⁴ ≤ B then
  |u| ≤ U and d ≤ D whenever B < (U+1)², B < (S+1)², S < (D+1)²; so it suffices that for every |u| ≤ U and
  1 ≤ d ≤ D the number u(u² − n²d⁴) is 0 or a certified non-square (allU, checked by rfl).
    allD_sound, allU_sound   the Boolean enumeration covers every (u, d) in range
    le_of_sq                 x² ≤ B < (U+1)² ⇒ x ≤ U
    box                      the box statement of no_point3 from the enumeration
    box1                     n = 1, B = 1024 (= (2c)²·2(N²+1)N² with c = 8, N = 1)
  Lean 4 core plus bsd/HalfDesc, bsd/HeegnerBigDefs, bsd/SqClass.
-/
import bsd.HalfDesc
import bsd.HeegnerBigDefs
import bsd.SqClass

namespace BoxN
open HalfDesc HeegnerBigDefs

/-- zero test by pattern matching (Int's `==` brings axioms) -/
def isZ : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

theorem isZ_eq : ∀ m : Int, isZ m = true → m = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (_ + 1), h => Bool.noConfusion h
  | Int.negSucc _, h => Bool.noConfusion h

theorem and_l : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_r : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem or_c : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl
  | false, false, h => Bool.noConfusion h

/-- u(u² − n²d⁴) -/
def wv (n u : Int) (d : Nat) : Int :=
  u * (u * u - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d)))

/-- u(u² − n²d⁴) is 0 or a certified non-square -/
def okUD (n u : Int) (d : Nat) : Bool := isZ (wv n u d) || nsqI (wv n u d)

/-- okUD for d = 1, …, D -/
def allD (n u : Int) : Nat → Bool
  | 0 => true
  | k + 1 => okUD n u (k + 1) && allD n u k

/-- allD for u = −U, …, U -/
def allU (n : Int) (D : Nat) : Nat → Bool
  | 0 => allD n 0 D
  | k + 1 => allD n (Int.ofNat (k + 1)) D && allD n (Int.negSucc k) D && allU n D k

theorem not_le0 (a : Nat) (h : a + 1 ≤ 0) : False := Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (Nat.succ_pos a) h)

theorem allD_sound (n u : Int) : ∀ (D d : Nat), allD n u D = true → 1 ≤ d → d ≤ D → okUD n u d = true
  | 0, _, _, h1, h2 => absurd (Nat.le_trans h1 h2) (not_le0 0)
  | k + 1, d, h, h1, h2 => by
    cases Nat.lt_or_ge d (k + 1) with
    | inl h3 => exact allD_sound n u k d (and_r h) h1 (Nat.le_of_lt_succ h3)
    | inr h3 => exact (Nat.le_antisymm h3 h2) ▸ and_l h

theorem allU_sound (n : Int) (D : Nat) :
    ∀ (U : Nat) (u : Int), allU n D U = true → u.natAbs ≤ U → allD n u D = true
  | 0, Int.ofNat 0, h, _ => h
  | 0, Int.ofNat (a + 1), _, h2 => absurd h2 (not_le0 a)
  | 0, Int.negSucc a, _, h2 => absurd h2 (not_le0 a)
  | k + 1, Int.ofNat a, h, h2 => by
    have h2' : a ≤ k + 1 := h2
    cases Nat.lt_or_ge a (k + 1) with
    | inl h3 => exact allU_sound n D k (Int.ofNat a) (and_r h) (Nat.le_of_lt_succ h3)
    | inr h3 => exact (Nat.le_antisymm h3 h2') ▸ and_l (and_l h)
  | k + 1, Int.negSucc a, h, h2 => by
    have h2' : a + 1 ≤ k + 1 := h2
    cases Nat.lt_or_ge (a + 1) (k + 1) with
    | inl h3 => exact allU_sound n D k (Int.negSucc a) (and_r h) (Nat.le_of_lt_succ h3)
    | inr h3 =>
      have e : k = a := Nat.le_antisymm (Nat.le_of_succ_le_succ h3) (Nat.le_of_succ_le_succ h2')
      exact e ▸ and_r (and_l h)

theorem le_of_sq (x U B : Nat) (hx : x * x ≤ B) (hB : B < (U + 1) * (U + 1)) : x ≤ U := by
  cases Nat.lt_or_ge x (U + 1) with
  | inl h => exact Nat.le_of_lt_succ h
  | inr h => exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul h h) hx) hB) (Nat.lt_irrefl _)

/-- **The box of no_point3 from the enumeration.** -/
theorem box (n : Int) (B U S D : Nat) (hU : B < (U + 1) * (U + 1)) (hS : B < (S + 1) * (S + 1))
    (hD : S < (D + 1) * (D + 1)) (hc : allU n D U = true) (Q : Pt) (hQ : NT n Q) (hm : mu Q ≤ B) : False := by
  obtain ⟨hd, _, hv, hv0⟩ := hQ
  have hm' : Q.u.natAbs * Q.u.natAbs + Q.d * Q.d * (Q.d * Q.d) ≤ B := hm
  have hu : Q.u.natAbs ≤ U := le_of_sq _ U B (Nat.le_trans (Nat.le_add_right _ _) hm') hU
  have hdd : Q.d * Q.d ≤ S := le_of_sq _ S B (Nat.le_trans (Nat.le_add_left _ _) hm') hS
  have hdD : Q.d ≤ D := le_of_sq _ D S hdd hD
  have hok : okUD n Q.u Q.d = true := allD_sound n Q.u D Q.d (allU_sound n D U Q.u hc hu) hd hdD
  have hw : Q.v * Q.v = wv n Q.u Q.d := hv
  cases or_c hok with
  | inl hz => exact SqClass.mul_ne_zero' hv0 hv0 (hw.trans (isZ_eq _ hz))
  | inr hs => exact nsqI_sound _ hs Q.v hw

theorem chk1 : allU 1 5 32 = true := rfl

/-- **n = 1: no reduced point with v ≠ 0 and μ ≤ 1024.** -/
theorem box1 (Q : Pt) (hQ : NT 1 Q) (hm : mu Q ≤ 1024) : False :=
  box 1 1024 32 32 5 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
    chk1 Q hQ hm

end BoxN

#print axioms BoxN.not_le0
#print axioms BoxN.allD_sound
#print axioms BoxN.allU_sound
#print axioms BoxN.le_of_sq
#print axioms BoxN.box
#print axioms BoxN.chk1
#print axioms BoxN.box1
