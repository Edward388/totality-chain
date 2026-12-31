/-
  lib/ABoxHole.lean — T46 shared library (range certificates with holes):
    HCert            ABoxRange certificates (base leaves) plus `hole` leaves: the current box must be one of a given list
    eqRB_eq, memH    Boolean box equality and membership, sound
    anyIn L Hs       L lies in one of the boxes Hs
    checkH           the check (split / tight nodes as in LibABoxRange.checkR)
    checkH_sound     odd perfect L in B, checkH Hs B c = true  ⇒  L lies in one of the hole boxes
    perfect_in_holes the same with the Euler form supplied
  Used to prove "an odd perfect number of this shape lies in one of finitely many named boxes" when some boxes are
  still open (the hard cells of ω = 6).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ABoxRange

namespace LibABoxHole
open LibAOddPerfectList LibAOddEuler LibABoxCheck LibABoxRange LibANoSets

inductive HCert where
  | base (c : RCert)
  | hole
  | splitE (i v : Nat) (l r : HCert)
  | splitP (i m : Nat) (l r : HCert)
  | tight (i : Nat) (c : HCert)

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

theorem or_split {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

def optEq : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => Nat.beq a b
  | none, some _ => false
  | some _, none => false

theorem optEq_eq : ∀ a b : Option Nat, optEq a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h => congrArg some (Nat.eq_of_beq_eq_true h)
  | none, some _, h => Bool.noConfusion h
  | some _, none, h => Bool.noConfusion h

def eqRB (a b : RB) : Bool := Nat.beq a.PB b.PB && optEq a.PC b.PC && Nat.beq a.lo b.lo && optEq a.hi b.hi

theorem eqRB_eq (a b : RB) (h : eqRB a b = true) : a = b := by
  obtain ⟨h123, h4⟩ := and_split h
  obtain ⟨h12, h3⟩ := and_split h123
  obtain ⟨h1, h2⟩ := and_split h12
  cases a with
  | mk a1 a2 a3 a4 => cases b with
    | mk b1 b2 b3 b4 =>
      have e1 : a1 = b1 := Nat.eq_of_beq_eq_true h1
      have e2 : a2 = b2 := optEq_eq _ _ h2
      have e3 : a3 = b3 := Nat.eq_of_beq_eq_true h3
      have e4 : a4 = b4 := optEq_eq _ _ h4
      rw [e1, e2, e3, e4]

def eqL : List RB → List RB → Bool
  | [], [] => true
  | a :: A, b :: B => eqRB a b && eqL A B
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem eqL_eq : ∀ A B : List RB, eqL A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    obtain ⟨h1, h2⟩ := and_split h
    rw [eqRB_eq a b h1, eqL_eq A B h2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

def memH (B : List RB) : List (List RB) → Bool
  | [] => false
  | H :: Hs => eqL B H || memH B Hs

def anyIn (L : List (Nat × Nat)) : List (List RB) → Prop
  | [] => False
  | H :: Hs => inRL L H ∨ anyIn L Hs

theorem memH_in (L : List (Nat × Nat)) (B : List RB) (hB : inRL L B) : ∀ Hs, memH B Hs = true → anyIn L Hs
  | [], h => Bool.noConfusion h
  | H :: Hs, h => by
    cases or_split h with
    | inl e => rw [← eqL_eq B H e]; exact Or.inl hB
    | inr e => exact Or.inr (memH_in L B hB Hs e)

def checkH (Hs : List (List RB)) : List RB → HCert → Bool
  | B, HCert.base c => checkR B c
  | B, HCert.hole => memH B Hs
  | B, HCert.splitE i v l r => Nat.blt i B.length &&
      checkH Hs (upd B i { nthR B i with hi := some v }) l && checkH Hs (upd B i { nthR B i with lo := v + 1 }) r
  | B, HCert.splitP i m l r => Nat.blt i B.length &&
      checkH Hs (upd B i { nthR B i with PC := some m }) l && checkH Hs (upd B i { nthR B i with PB := m + 1 }) r
  | B, HCert.tight i c => Nat.blt (i + 1) B.length &&
      checkH Hs (upd B (i + 1) { nthR B (i + 1) with PB := maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) }) c

/-- **Soundness: a checked certificate with holes puts every odd perfect L of the box into a hole box.** -/
theorem checkH_sound (Hs : List (List RB)) (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L)
    (hc : LibAOddPerfectNo3.chainP L) (ha : allL admP L) (h : Perf L) :
    ∀ (c : HCert) (B : List RB), checkH Hs B c = true → inRL L B → anyIn L Hs := by
  intro c
  induction c with
  | base c => intro B hcB hB; exact (checkR_sound L hp hd hc ha h c B hcB hB).elim
  | hole => intro B hcB hB; exact memH_in L B hB Hs hcB
  | splitE i v l r ihl ihr =>
    intro B hcB hB
    obtain ⟨h1, hr⟩ := and_split hcB
    obtain ⟨hi, hl⟩ := and_split h1
    have hi' : i < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin := inR_nth L B i hB hi'
    cases Nat.lt_or_ge v (nthP L i).2 with
    | inl hv => exact ihr _ hr (upd_in L B i _ hB ⟨hin.1, hin.2.1, hv, hin.2.2.2⟩)
    | inr hv => exact ihl _ hl (upd_in L B i _ hB ⟨hin.1, hin.2.1, hin.2.2.1, hv⟩)
  | splitP i m l r ihl ihr =>
    intro B hcB hB
    obtain ⟨h1, hr⟩ := and_split hcB
    obtain ⟨hi, hl⟩ := and_split h1
    have hi' : i < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin := inR_nth L B i hB hi'
    cases Nat.lt_or_ge m (nthP L i).1 with
    | inl hv => exact ihr _ hr (upd_in L B i _ hB ⟨hv, hin.2.1, hin.2.2.1, hin.2.2.2⟩)
    | inr hv => exact ihl _ hl (upd_in L B i _ hB ⟨hin.1, hv, hin.2.2.1, hin.2.2.2⟩)
  | tight i c ih =>
    intro B hcB hB
    obtain ⟨hi, hr⟩ := and_split hcB
    have hi' : i + 1 < L.length := by rw [← len_R L B hB]; exact Nat.le_of_ble_eq_true hi
    have hin0 := inR_nth L B i hB (Nat.lt_trans (Nat.lt_succ_self i) hi')
    have hin1 := inR_nth L B (i + 1) hB hi'
    have hch := chain_nth L i hc hi'
    have hmax : maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) ≤ (nthP L (i + 1)).1 := by
      unfold maxN
      cases Nat.ble (nthR B (i + 1)).PB ((nthR B i).PB + 1) with
      | true => exact Nat.le_trans (Nat.succ_le_succ hin0.1) hch
      | false => exact hin1.1
    exact ih _ hr (upd_in L B (i + 1) _ hB ⟨hmax, hin1.2.1, hin1.2.2.1, hin1.2.2.2⟩)

/-- **An odd perfect number in the box B lies in one of the hole boxes.** -/
theorem perfect_in_holes (Hs : List (List RB)) (L : List (Nat × Nat)) (B : List RB) (c : HCert)
    (hcB : checkH Hs B c = true) (hB : inRL L B) (hp : primesP L) (hc : LibAOddPerfectNo3.chainP L)
    (ho : oddsP L) (h : Perf L) : anyIn L Hs := by
  have hd := LibAOddPerfectNo3.chain_distinct L hc
  exact checkH_sound Hs L hp hd hc (euler_adm L (euler_form L hp hd ho h)) h c B hcB hB

/-! ### Composition (each child checked in its own module) -/

theorem base_okH {Hs : List (List RB)} {B : List RB} {c : RCert} (h : checkR B c = true) :
    checkH Hs B (HCert.base c) = true := h

theorem hole_okH {Hs : List (List RB)} {B : List RB} (h : memH B Hs = true) : checkH Hs B HCert.hole = true := h

theorem splitE_okH {Hs : List (List RB)} {B : List RB} {i v : Nat} {l r : HCert} (h0 : Nat.blt i B.length = true)
    (h1 : checkH Hs (upd B i { nthR B i with hi := some v }) l = true)
    (h2 : checkH Hs (upd B i { nthR B i with lo := v + 1 }) r = true) :
    checkH Hs B (HCert.splitE i v l r) = true := by
  show ((Nat.blt i B.length && checkH Hs (upd B i { nthR B i with hi := some v }) l) &&
    checkH Hs (upd B i { nthR B i with lo := v + 1 }) r) = true
  rw [h0, h1, h2]; rfl

theorem splitP_okH {Hs : List (List RB)} {B : List RB} {i m : Nat} {l r : HCert} (h0 : Nat.blt i B.length = true)
    (h1 : checkH Hs (upd B i { nthR B i with PC := some m }) l = true)
    (h2 : checkH Hs (upd B i { nthR B i with PB := m + 1 }) r = true) :
    checkH Hs B (HCert.splitP i m l r) = true := by
  show ((Nat.blt i B.length && checkH Hs (upd B i { nthR B i with PC := some m }) l) &&
    checkH Hs (upd B i { nthR B i with PB := m + 1 }) r) = true
  rw [h0, h1, h2]; rfl

theorem tight_okH {Hs : List (List RB)} {B : List RB} {i : Nat} {c : HCert} (h0 : Nat.blt (i + 1) B.length = true)
    (h1 : checkH Hs (upd B (i + 1) { nthR B (i + 1) with PB := maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) }) c = true) :
    checkH Hs B (HCert.tight i c) = true := by
  show (Nat.blt (i + 1) B.length &&
    checkH Hs (upd B (i + 1) { nthR B (i + 1) with PB := maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) }) c) = true
  rw [h0, h1]; rfl

/-- Example: the (3, 5, 11, s) box, s ≥ 23, with the whole box declared a hole (trivial) and with the full certificate. -/
theorem test_hole : checkH [[⟨2, some 2, 1, none⟩]] [⟨2, some 2, 1, none⟩] HCert.hole = true := by decide

theorem test_base : checkH [] [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩]
    (HCert.base cert_3_5_11) = true := cert_3_5_11_ok

end LibABoxHole

#print axioms LibABoxHole.eqRB_eq
#print axioms LibABoxHole.eqL_eq
#print axioms LibABoxHole.memH_in
#print axioms LibABoxHole.checkH_sound
#print axioms LibABoxHole.perfect_in_holes
#print axioms LibABoxHole.splitE_okH
#print axioms LibABoxHole.splitP_okH
#print axioms LibABoxHole.tight_okH
#print axioms LibABoxHole.test_hole
#print axioms LibABoxHole.test_base

#print axioms LibABoxHole.and_split
#print axioms LibABoxHole.or_split
#print axioms LibABoxHole.optEq_eq
#print axioms LibABoxHole.base_okH
#print axioms LibABoxHole.hole_okH
