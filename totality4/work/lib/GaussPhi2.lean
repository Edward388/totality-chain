/-
  lib/GaussPhi2.lean — T46 shared library, cycle 208: Σ_{d∣n} φ(d) = n (usual form), flipping natural-number divisor sums.

    cast_lsum        Int.ofNat (lsum f l) = Σ_{x∈l} Int.ofNat (f x)    (LibSum.sum, integer ring)
    lsum_flip        Σ_{d∣n} f d = Σ_{d∣n} f (n/d)        (natural-number values; DivSum.divsum_flip transported to ℤ)
    gauss_phi'       n > 0 ⇒ Σ_{d∣n} φ(d) = n
  Lean 4 core only, no axioms.
-/
import lib.GaussPhi

namespace LibGaussPhi2
open LibSum LibDivs LibDivSum LibGaussPhi LibPhi

theorem cast_lsum (f : Nat → Nat) : ∀ l : List Nat,
    Int.ofNat (lsum f l) = sum (LibSum.toSemi LibInt.intR) (fun d => Int.ofNat (f d)) l
  | [] => rfl
  | a :: l => by
    show Int.ofNat (f a + lsum f l) = Int.ofNat (f a) + sum (LibSum.toSemi LibInt.intR) (fun d => Int.ofNat (f d)) l
    rw [← cast_lsum f l]; rfl

theorem lsum_flip {n : Nat} (hn : 0 < n) (f : Nat → Nat) :
    lsum f (divs n) = lsum (fun d => f (cof n d)) (divs n) :=
  Int.ofNat.inj (by rw [cast_lsum, cast_lsum]; exact divsum_flip LibInt.intR n hn (fun d => Int.ofNat (f d)))

/-- **Σ_{d∣n} φ(d) = n.** -/
theorem gauss_phi' {n : Nat} (hn : 0 < n) : lsum phi (divs n) = n := by
  rw [lsum_flip hn]; exact gauss_phi hn

example : lsum phi (divs 30) = 30 := by decide

end LibGaussPhi2

#print axioms LibGaussPhi2.lsum_flip
#print axioms LibGaussPhi2.gauss_phi'

#print axioms LibGaussPhi2.cast_lsum
