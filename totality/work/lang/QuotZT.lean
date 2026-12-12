/-
  lang/QuotZT — the quotient S[y]/(G) of a ring with a zero test has a zero test (LGL P2d-0, T4). A class is 0
  exactly when its reduced representative is the empty list. Iterating monic quotients therefore needs no
  factorisation: the universal splitting ring of a monic polynomial (adjoin a root, divide by x − θ, repeat) is a
  ring with a zero test, the setting for N(g) = Π g(θ_i) and for the choice of the Trager shift.
    isNil, qIsZ, qzero_val, qIsZ_sound, qIsZ_zero, qTestZ
  Lean 4 core plus lang/PolQuotZ; proofs by hand, no axioms.
-/
import lang.PolQuotZ

namespace QuotZT

open DetChain
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing red_short)

variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- the empty-list test. -/
def isNil : List R → Bool
  | [] => true
  | _ :: _ => false

/-- the zero test of the quotient. -/
def qIsZ (q : QT K Z h) : Bool := isNil q.1.1

theorem qzero_val : (qRing K Z h).zero.1 = (polRing K Z).zero :=
  red_short K Z h (polRing K Z).zero (Nat.zero_le _)

theorem qIsZ_sound (q : QT K Z h) (hq : qIsZ K Z h q = true) : q = (qRing K Z h).zero := by
  apply Subtype.ext
  rw [qzero_val]
  apply Subtype.ext
  cases e : q.1.1 with
  | nil => rfl
  | cons x t =>
    have hq' : isNil q.1.1 = true := hq
    rw [e] at hq'
    exact nomatch hq'

theorem qIsZ_zero : qIsZ K Z h (qRing K Z h).zero = true := by
  show isNil (qRing K Z h).zero.1.1 = true
  rw [qzero_val]
  rfl

/-- **the zero test of S[y]/(G)** as a ZTest. -/
def qTestZ : ZTest (qRing K Z h) where
  isZ := qIsZ K Z h
  sound := qIsZ_sound K Z h
  zero := qIsZ_zero K Z h

end QuotZT

#print axioms QuotZT.qzero_val
#print axioms QuotZT.qIsZ_sound
#print axioms QuotZT.qIsZ_zero
#print axioms QuotZT.qTestZ
