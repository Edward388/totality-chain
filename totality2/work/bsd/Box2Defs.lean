/-
  bsd/Box2Defs.lean — T39 goal G906a4-3d2f-5c4 (tool): the box enumeration of bsd/BoxN in u-ranges.
  allR n D lo k checks u = ±(lo + 1), …, ±(lo + k); allU_ext joins allU n D lo with allR n D lo k into
  allU n D (lo + k), so a large box is checked in independent rfl chunks.
    and3, allR, allU_ext
  Lean 4 core plus bsd/BoxN.
-/
import bsd.BoxN

namespace Box2Defs
open BoxN

theorem and3 {a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true) : (a && b && c) = true := by
  rw [ha, hb, hc] <;> rfl

/-- allD for u = ±(lo + 1), …, ±(lo + k) -/
def allR (n : Int) (D lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => allD n (Int.ofNat (lo + k + 1)) D && allD n (Int.negSucc (lo + k)) D && allR n D lo k

theorem allU_ext (n : Int) (D lo : Nat) : ∀ k, allU n D lo = true → allR n D lo k = true → allU n D (lo + k) = true
  | 0, h, _ => h
  | k + 1, h, hr => by
    show (allD n (Int.ofNat (lo + k + 1)) D && allD n (Int.negSucc (lo + k)) D && allU n D (lo + k)) = true
    exact and3 (and_l (and_l hr)) (and_r (and_l hr)) (allU_ext n D lo k h (and_r hr))

end Box2Defs

#print axioms Box2Defs.and3
#print axioms Box2Defs.allU_ext
