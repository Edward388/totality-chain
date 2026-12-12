/-
  lib/ABoxSplit.lean — T46 shared library (splitting a large ABoxRange certificate into separately checked pieces):
    splitE_ok, splitP_ok, tight_ok   checkR of a node from checkR of its children (each child proved by its own `decide`)
  With these a certificate of any size is checked as many small kernel evaluations in several modules.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ABoxRange

namespace LibABoxSplit
open LibABoxRange

theorem splitE_ok {B : List RB} {i v : Nat} {l r : RCert} (h0 : Nat.blt i B.length = true)
    (h1 : checkR (upd B i { nthR B i with hi := some v }) l = true)
    (h2 : checkR (upd B i { nthR B i with lo := v + 1 }) r = true) :
    checkR B (RCert.splitE i v l r) = true := by
  show ((Nat.blt i B.length && checkR (upd B i { nthR B i with hi := some v }) l) &&
    checkR (upd B i { nthR B i with lo := v + 1 }) r) = true
  rw [h0, h1, h2]; rfl

theorem splitP_ok {B : List RB} {i m : Nat} {l r : RCert} (h0 : Nat.blt i B.length = true)
    (h1 : checkR (upd B i { nthR B i with PC := some m }) l = true)
    (h2 : checkR (upd B i { nthR B i with PB := m + 1 }) r = true) :
    checkR B (RCert.splitP i m l r) = true := by
  show ((Nat.blt i B.length && checkR (upd B i { nthR B i with PC := some m }) l) &&
    checkR (upd B i { nthR B i with PB := m + 1 }) r) = true
  rw [h0, h1, h2]; rfl

theorem tight_ok {B : List RB} {i : Nat} {c : RCert} (h0 : Nat.blt (i + 1) B.length = true)
    (h1 : checkR (upd B (i + 1) { nthR B (i + 1) with PB := maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) }) c = true) :
    checkR B (RCert.tight i c) = true := by
  show (Nat.blt (i + 1) B.length &&
    checkR (upd B (i + 1) { nthR B (i + 1) with PB := maxN (nthR B (i + 1)).PB ((nthR B i).PB + 1) }) c) = true
  rw [h0, h1]; rfl

/-! ### Test: the (3, 5, 11, s) certificate of ABoxRange, root split checked from its two halves -/

def tB : List RB := [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩]

set_option maxRecDepth 100000 in
theorem test_split : checkR tB cert_3_5_11 = true := splitE_ok (by decide) (by decide) (by decide)

end LibABoxSplit

#print axioms LibABoxSplit.splitE_ok
#print axioms LibABoxSplit.splitP_ok
#print axioms LibABoxSplit.tight_ok
#print axioms LibABoxSplit.test_split
