/-
  lib/WittPhi.lean — T46 shared library: in characteristic p the map (x_0, x_1, …) ↦ (x_0^p, x_1^p, …) is a ring
  endomorphism of the Witt vectors W(R), for every commutative ring R with p·1 = 0 (the Frobenius of A_inf = W(O-flat)).
    frobHm         a ↦ a^p is a ring endomorphism of R when p·1 = 0
    op_map         a ring homomorphism applied to every coordinate commutes with every Witt operation
    phi_add, phi_mul, phi_neg, phi_one, phi_zero, phi_teich
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittTeich
import lib.WittZero

namespace LibWittPhi
open DetChain LibRing LibZp LibRingHm LibWittFun LibWittAny LibWittVT LibWittTeich

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **a ↦ a^p in characteristic p.** -/
def frobHm {S : Type} (L : CRing S) (hc : castN L (k + 2) = L.zero) : Hm L L where
  f a := pw L a (k + 2)
  add a b := LibFrob.frob_add L (k + 1) hp hc a b
  mul a b := LibEuler.mul_pw_r L a b (k + 2)
  one := LibFermat.pw_one L (k + 2)
  zero := LibFrobTower.zero_pw L (k + 1)

section Map
variable {S T : Type} (L : CRing S) (M : CRing T) (φ : Hm L M)

/-- **A homomorphism applied coordinatewise commutes with the operations.** -/
theorem op_map (E : Ex) (a b : Nat → S) (n : Nat) :
    φ.f (opW hp L E (pr a b) n) = opW hp M E (pr (fun i => φ.f (a i)) (fun i => φ.f (b i))) n := by
  rw [op_hm]
  exact op_ext hp M E _ _ n (fun j i _ => match j with
    | .x => rfl
    | .y => rfl
    | .z => rfl)

theorem map_add (a b : Nat → S) (n : Nat) : φ.f (wadd hp L a b n) = wadd hp M (fun i => φ.f (a i)) (fun i => φ.f (b i)) n :=
  op_map hp L M φ _ a b n

theorem map_mul (a b : Nat → S) (n : Nat) : φ.f (wmul hp L a b n) = wmul hp M (fun i => φ.f (a i)) (fun i => φ.f (b i)) n :=
  op_map hp L M φ _ a b n

theorem map_neg (a : Nat → S) (n : Nat) : φ.f (wneg hp L a n) = wneg hp M (fun i => φ.f (a i)) n :=
  op_map hp L M φ _ a a n

theorem map_one (n : Nat) : φ.f (wone L n) = wone M n := by
  cases n with
  | zero => exact φ.one
  | succ _ => exact φ.zero

theorem map_zero (n : Nat) : φ.f (wzero L n) = wzero M n := φ.zero

theorem map_teich (a : S) (n : Nat) : φ.f (teich L a n) = teich M (φ.f a) n := hm_teich φ a n

end Map

section Phi
variable {S : Type} (L : CRing S) (hc : castN L (k + 2) = L.zero)

/-- The Frobenius of W(R): every coordinate to the power p. -/
def phiW (k : Nat) (a : Nat → S) : Nat → S := fun i => pw L (a i) (k + 2)

include hc in
theorem phi_add (a b : Nat → S) (n : Nat) : phiW L k (wadd hp L a b) n = wadd hp L (phiW L k a) (phiW L k b) n :=
  map_add hp L L (frobHm hp L hc) a b n

include hc in
theorem phi_mul (a b : Nat → S) (n : Nat) : phiW L k (wmul hp L a b) n = wmul hp L (phiW L k a) (phiW L k b) n :=
  map_mul hp L L (frobHm hp L hc) a b n

include hc in
theorem phi_neg (a : Nat → S) (n : Nat) : phiW L k (wneg hp L a) n = wneg hp L (phiW L k a) n :=
  map_neg hp L L (frobHm hp L hc) a n

include hp hc in
theorem phi_one (n : Nat) : phiW L k (wone L) n = wone L n := map_one L L (frobHm hp L hc) n

include hp hc in
theorem phi_zero (n : Nat) : phiW L k (wzero L) n = wzero L n := map_zero L L (frobHm hp L hc) n

include hp hc in
theorem phi_teich (a : S) (n : Nat) : phiW L k (teich L a) n = teich L (pw L a (k + 2)) n :=
  map_teich L L (frobHm hp L hc) a n

end Phi
end LibWittPhi

#print axioms LibWittPhi.frobHm
#print axioms LibWittPhi.op_map
#print axioms LibWittPhi.map_add
#print axioms LibWittPhi.map_mul
#print axioms LibWittPhi.map_neg
#print axioms LibWittPhi.map_one
#print axioms LibWittPhi.map_zero
#print axioms LibWittPhi.map_teich
#print axioms LibWittPhi.phiW
#print axioms LibWittPhi.phi_add
#print axioms LibWittPhi.phi_mul
#print axioms LibWittPhi.phi_neg
#print axioms LibWittPhi.phi_one
#print axioms LibWittPhi.phi_zero
#print axioms LibWittPhi.phi_teich
