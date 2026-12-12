/-
  bsd/HeegnerBigDefs.lean — T39 goal G853b: the certified non-square test on integers and the descent-image check
  built on it, for the Heegner points whose coordinates exceed the fuel of DescentCert.isSqN (bsd/HeegnerBig<k>).
    sq_int       s·s = ofNat (natAbs s · natAbs s) for every integer s (by cases, rfl)
    nsqI_sound   nsqI x = true ⇒ x is not the square of an integer
    nontrivC     Rank2Cert.nontriv with nsqI in place of !isSqI (for each torsion image (u, v): X·u or Y·v is a
                 certified non-square)
  Lean 4 core plus bsd/SqTest, bsd/Rank2Cert.
-/
import bsd.SqTest
import bsd.Rank2Cert

namespace HeegnerBigDefs

/-- certified non-square test on integers (negative numbers are never squares) -/
def nsqI : Int → Bool
  | Int.ofNat k => SqTest.nsq k
  | Int.negSucc _ => true

theorem sq_int : ∀ s : Int, ∃ a : Nat, s * s = Int.ofNat (a * a)
  | Int.ofNat a => ⟨a, rfl⟩
  | Int.negSucc a => ⟨a + 1, rfl⟩

/-- **nsqI x = true ⇒ no integer s has s·s = x.** -/
theorem nsqI_sound : ∀ (x : Int), nsqI x = true → ∀ s : Int, s * s ≠ x
  | Int.ofNat k, h, s, e => by
    obtain ⟨a, ha⟩ := sq_int s
    rw [ha] at e
    exact SqTest.nsq_sound k h a (Int.ofNat.inj e)
  | Int.negSucc _, _, s, e => by
    obtain ⟨a, ha⟩ := sq_int s
    rw [ha] at e
    exact Int.noConfusion e

/-- the descent-image check of Rank2Cert.nontriv with certified non-squares -/
def nontrivC (n : Nat) (xy : Int × Int) : Bool :=
  let m : Int := n
  [((1 : Int), (1 : Int)), (-1, -m), (m, 2), (-m, -2 * m)].all (fun (u, v) => nsqI (xy.1 * u) || nsqI (xy.2 * v))

end HeegnerBigDefs

#print axioms HeegnerBigDefs.sq_int
#print axioms HeegnerBigDefs.nsqI_sound
