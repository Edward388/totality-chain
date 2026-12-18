/-
  bsd/CovDeg.lean — BSD goal T39F-E1c-4 (the cover is bihomogeneous): every tuple of the cover cov E = [L9, L6] is
  bihomogeneous of bidegree (2, 2) in (X1, Y1, Z1), (X2, Y2, Z2) and uses at most 6 variables, for every curve E.
  This is the hypothesis hdeg of the transports bsd/MapsO, bsd/MapsAff, bsd/MapsRep, bsd/MapsSlot2. The exponent
  vectors of the tuples are literal data (only the coefficients depend on E), so a Boolean check of the exponents
  evaluates by rfl with E free, and a soundness lemma turns it into the statement.
    bchk          the Boolean check of a polynomial (degrees of the two blocks, number of variables)
    and_t         (a && b) = true gives a = true and b = true
    bchk_sound    a passing check gives BiHomog and the variable bound
    mem3          a property of the three entries of a tuple
    cov_deg       the statement
  Lean 4 core plus bsd/MapsAtO. Proofs by hand.
-/
import bsd.MapsAtO

namespace CovDeg
open LibRat Open.RQ Open.BSDF

/-- The check: both blocks of every monomial have the given degrees, and at most L variables. -/
def bchk (a d1 d2 L : Nat) : IPoly → Bool
  | [] => true
  | m :: p => Nat.beq (sumN (takeN a m.2)) d1 && (Nat.beq (sumN (dropN a m.2)) d2 &&
      (Nat.ble m.2.length L && bchk a d1 d2 L p))

theorem and_t {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact nomatch h
  | true => exact ⟨rfl, h⟩

/-- **A passing check gives bihomogeneity and the variable bound.** -/
theorem bchk_sound (a d1 d2 L : Nat) : ∀ p : IPoly, bchk a d1 d2 L p = true →
    BiHomog a p d1 d2 ∧ ∀ m, m ∈ p → m.2.length ≤ L
  | [], _ => ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | m :: p, h => by
    obtain ⟨h1, h'⟩ := and_t h
    obtain ⟨h2, h''⟩ := and_t h'
    obtain ⟨h3, h4⟩ := and_t h''
    obtain ⟨ih1, ih2⟩ := bchk_sound a d1 d2 L p h4
    show (∀ m', m' ∈ m :: p → sumN (takeN a m'.2) = d1 ∧ sumN (dropN a m'.2) = d2) ∧
      ∀ m', m' ∈ m :: p → m'.2.length ≤ L
    refine ⟨fun m' hm' => ?_, fun m' hm' => ?_⟩
    · cases hm' with
      | head => exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
      | tail _ hm'' => exact ih1 m' hm''
    · cases hm' with
      | head => exact Nat.le_of_ble_eq_true h3
      | tail _ hm'' => exact ih2 m' hm''

theorem mem3 {α : Type} (P : α → Prop) (a b c : α) (ha : P a) (hb : P b) (hc : P c) : ∀ x, x ∈ [a, b, c] → P x
  | _, .head _ => ha
  | _, .tail _ (.head _) => hb
  | _, .tail _ (.tail _ (.head _)) => hc
  | _, .tail _ (.tail _ (.tail _ h)) => nomatch h

/-- A tuple all of whose entries pass the check of bidegree (2, 2) in six variables. -/
theorem tup_deg (x y z : IPoly) (hx : bchk 3 2 2 6 x = true) (hy : bchk 3 2 2 6 y = true)
    (hz : bchk 3 2 2 6 z = true) :
    ∃ d1 d2 : Nat, (∀ p, p ∈ [x, y, z] → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ [x, y, z] → ∀ m, m ∈ p → m.2.length ≤ 3 + 3) :=
  ⟨2, 2, mem3 (fun (p : IPoly) => BiHomog 3 p 2 2) x y z (bchk_sound 3 2 2 6 x hx).1 (bchk_sound 3 2 2 6 y hy).1
      (bchk_sound 3 2 2 6 z hz).1,
    mem3 (fun (p : IPoly) => ∀ m, m ∈ p → m.2.length ≤ 3 + 3) x y z (bchk_sound 3 2 2 6 x hx).2 (bchk_sound 3 2 2 6 y hy).2
      (bchk_sound 3 2 2 6 z hz).2⟩

/-- **Every tuple of cov E is bihomogeneous of bidegree (2, 2) in six variables.** -/
theorem cov_deg (E : WCurve) : ∀ tup, tup ∈ MapsAtO.cov E → ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
    (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + 3) :=
  MapsAtO.mem2 (fun (tup : List IPoly) => ∃ d1 d2 : Nat, (∀ p, p ∈ tup → BiHomog 3 p d1 d2) ∧
      (∀ p, p ∈ tup → ∀ m, m ∈ p → m.2.length ≤ 3 + 3)) _ _
    (tup_deg _ _ _ rfl rfl rfl) (tup_deg _ _ _ rfl rfl rfl)

end CovDeg

#print axioms CovDeg.and_t
#print axioms CovDeg.bchk_sound
#print axioms CovDeg.mem3
#print axioms CovDeg.tup_deg
#print axioms CovDeg.cov_deg
