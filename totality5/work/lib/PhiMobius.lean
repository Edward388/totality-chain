/-
  lib/PhiMobius.lean — T46 shared library, cycle 296: φ(n) = Σ_{d ∣ n} μ(d) · (n/d).

    castN_lsum     castN (lsum f l) = Σ castN (f x)
    phi_mobius     n > 0 ⇒ φ(n) = Σ_{d ∣ n} μ(d) · (n/d)   (in a commutative ring K)
  (GaussPhi2.gauss_phi' (Σ_{d∣m} φ(d) = m) inverted by MobiusInv.mobius_inv.)
  Lean 4 core only, no axioms.
-/
import lib.MobiusInv
import lib.GaussPhi2

namespace LibPhiMobius
open DetChain LibRing LibSum LibSemi LibDivs LibMobius LibMobiusInv LibGaussPhi

variable {R : Type} (K : CRing R)

theorem castN_lsum (f : Nat → Nat) : ∀ l : List Nat, castN K (lsum f l) = sum (toSemi K) (fun x => castN K (f x)) l
  | [] => rfl
  | x :: l => by
    show castN K (f x + lsum f l) = K.add (castN K (f x)) (sum (toSemi K) (fun x => castN K (f x)) l)
    rw [LibBinom.castN_add, castN_lsum f l]

/-- **φ(n) = Σ_{d ∣ n} μ(d)·(n/d).** -/
theorem phi_mobius (n : Nat) (hn : 0 < n) :
    castN K (LibPhi.phi n) = sum (toSemi K) (fun d => K.mul (mu K d) (castN K (LibDivSum.cof n d))) (divs n) := by
  rw [← mobius_inv K n hn (fun e => castN K (LibPhi.phi e))]
  apply sum_ext_mem (toSemi K); intro d hd
  have hd0 := pos_of_mem hd
  have hc := LibDivSum.cof_pos hn hd0 (mem_divs hd).2
  rw [← castN_lsum K LibPhi.phi, LibGaussPhi2.gauss_phi' hc]

end LibPhiMobius

#print axioms LibPhiMobius.castN_lsum
#print axioms LibPhiMobius.phi_mobius
