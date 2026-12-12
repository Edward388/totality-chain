/-
  lib/ORingCover.lean — T46 shared library, cycle 176: interval covering stated with the ORing order.

    cover_O       O.le a t, O.le t (a + (n+1)·2w), 0 ≤ w ⇒ ∃ k ≤ n, Near (center k) w — with two O.le
    cover_prop_O  Q on each box ⇒ Q on the whole interval
  (β-covering of the agent3 CertCover kind in the O.le setting.)
  Lean 4 core only, no axioms.
-/
import lib.ORingNear
import lib.ORingAbs
import lib.Cover

namespace LibORC
open DetChain LibRing LibCS LibGron LibCauchy LibCover

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem cover_O {w : R} (hw : O.le K.zero w) (n : Nat) (a t : R) (h1 : O.le a t)
    (h2 : O.le t (K.add a (K.mul (castN K (n + 1)) (K.add w w)))) :
    ∃ k, k ≤ n ∧ O.le t (K.add (center K a w k) w) ∧ O.le (center K a w k) (K.add t w) := by
  obtain ⟨k, hk, hc⟩ := cover K (LibORB.posOf K O) (LibORAbs.total_O K O) hw n a t (LibORB.ofO K O h1) (LibORB.ofO K O h2)
  exact ⟨k, hk, LibORNear.near_of_close K O hc⟩

theorem cover_prop_O {w : R} (hw : O.le K.zero w) (n : Nat) (a : R) (Q : R → Prop)
    (hQ : ∀ k, k ≤ n → ∀ t, O.le t (K.add (center K a w k) w) → O.le (center K a w k) (K.add t w) → Q t)
    (t : R) (h1 : O.le a t) (h2 : O.le t (K.add a (K.mul (castN K (n + 1)) (K.add w w)))) : Q t := by
  obtain ⟨k, hk, n1, n2⟩ := cover_O K O hw n a t h1 h2
  exact hQ k hk t n1 n2

end LibORC

#print axioms LibORC.cover_O
#print axioms LibORC.cover_prop_O
