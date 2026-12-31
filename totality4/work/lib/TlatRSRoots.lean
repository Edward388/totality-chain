/-
  lib/TlatRSRoots.lean — T46 shared library: the Rankin-Selberg root list of two degree-2 parameters,
  [al1 al2, al1 be2, be1 al2, be1 be2], and its elementary symmetric sums (lib/Newton.esym). They are the
  coefficients of the degree-4 factor proved along the other route in lib/TlatSymL.rs4_factor, so the two
  routes agree.
    rsl          the four roots
    rs_e1        e_1 = a1 a2
    rs_e2        e_2 = d1 a2^2 + d2 a1^2 - 2 d1 d2
    rs_e3        e_3 = a1 a2 d1 d2
    rs_e4        e_4 = d1^2 d2^2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymRev

namespace LibTlatRSRoots
open DetChain LibRing LibNewton

section
variable {V : Type} (K : CRing V)

/-- The four roots of the tensor product. -/
def rsl (al1 be1 al2 be2 : V) : List V :=
  [K.mul al1 al2, K.mul al1 be2, K.mul be1 al2, K.mul be1 be2]

variable (al1 be1 al2 be2 a1 d1 a2 d2 : V)

theorem cons_succ (u : V) (L : List V) (k : Nat) :
    esym K (u :: L) (k + 1) = K.add (esym K L (k + 1)) (K.mul u (esym K L k)) := rfl

theorem cons_zero (u : V) (L : List V) : esym K (u :: L) 0 = K.one := rfl

theorem nil_zero : esym K ([] : List V) 0 = K.one := rfl

theorem nil_succ (k : Nat) : esym K ([] : List V) (k + 1) = K.zero := rfl

theorem rs_e1 (ha1 : a1 = K.add al1 be1) (ha2 : a2 = K.add al2 be2) :
    esym K (rsl K al1 be1 al2 be2) 1 = K.mul a1 a2 := by
  show K.add (K.add (K.add (K.add K.zero (K.mul (K.mul be1 be2) K.one))
      (K.mul (K.mul be1 al2) K.one)) (K.mul (K.mul al1 be2) K.one))
      (K.mul (K.mul al1 al2) K.one) = _
  rw [ha1, ha2]
  lib_ring

theorem rs_e2 (ha1 : a1 = K.add al1 be1) (ha2 : a2 = K.add al2 be2)
    (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    esym K (rsl K al1 be1 al2 be2) 2
      = K.add (K.add (K.mul d1 (K.mul a2 a2)) (K.mul d2 (K.mul a1 a1)))
        (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2))) := by
  rw [ha1, ha2, hd1, hd2]
  simp only [rsl, cons_succ, cons_zero, nil_zero, nil_succ]
  lib_ring

theorem rs_e3 (ha1 : a1 = K.add al1 be1) (ha2 : a2 = K.add al2 be2)
    (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    esym K (rsl K al1 be1 al2 be2) 3 = K.mul (K.mul a1 a2) (K.mul d1 d2) := by
  rw [ha1, ha2, hd1, hd2]
  simp only [rsl, cons_succ, cons_zero, nil_zero, nil_succ]
  lib_ring

theorem rs_e4 (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    esym K (rsl K al1 be1 al2 be2) 4 = K.mul (K.mul d1 d1) (K.mul d2 d2) := by
  rw [hd1, hd2]
  simp only [rsl, cons_succ, nil_zero, nil_succ]
  lib_ring
end

end LibTlatRSRoots

#print axioms LibTlatRSRoots.rs_e1
#print axioms LibTlatRSRoots.rs_e2
#print axioms LibTlatRSRoots.rs_e3
#print axioms LibTlatRSRoots.rs_e4

#print axioms LibTlatRSRoots.cons_succ
#print axioms LibTlatRSRoots.cons_zero
#print axioms LibTlatRSRoots.nil_zero
#print axioms LibTlatRSRoots.nil_succ
