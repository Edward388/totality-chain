/-
  lib/QuadT.lean — T46 shared library (G2157, for agent1 T51/G4): the quadratic ring R[θ]/(θ² − tθ + n) over any
  commutative ring, with its conjugation θ ↦ t − θ as an involution (LibCDQuat.Inv), so LibCDQuat builds the
  quaternion order O ⊕ Oj over it.  (a + bθ)(c + dθ) = (ac − n bd) + (ad + bc + t bd)θ.
    tR K t n : CRing (R × R)
    cjT, cjInv          conjugation (a + t b) − bθ, as an involution
    nT, nT_mul          norm a² + t ab + n b² and its multiplicativity
    quat11              agent1's order Λ = ℤ[θ] ⊕ ℤ[θ]j (θ² = θ − 3, j² = −1): its product is LibCDQuat.qm, so
                        qn_mul / qm_assoc / qm_qc hold for it (quat11_qn_mul, quat11_assoc)
    quat11_qm           the product written out on integer pairs (agent1 lang/Quat11M.qm, same formula)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.CDQuat
import lib.QuadExt

namespace LibQuadT
open DetChain LibRing LibCDQuat LibQuad

variable {R : Type} (K : CRing R) (t n : R)

def tR : CRing (R × R) where
  add x y := (K.add x.1 y.1, K.add x.2 y.2)
  mul x y := (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2))),
    K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2)))
  neg x := (K.neg x.1, K.neg x.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc x y z := pext (by show K.add (K.add x.1 y.1) z.1 = K.add x.1 (K.add y.1 z.1); lib_ring)
    (by show K.add (K.add x.2 y.2) z.2 = K.add x.2 (K.add y.2 z.2); lib_ring)
  add_comm x y := pext (by show K.add x.1 y.1 = K.add y.1 x.1; lib_ring) (by show K.add x.2 y.2 = K.add y.2 x.2; lib_ring)
  zero_add x := pext (by show K.add K.zero x.1 = x.1; lib_ring) (by show K.add K.zero x.2 = x.2; lib_ring)
  add_neg x := pext (by show K.add x.1 (K.neg x.1) = K.zero; lib_ring) (by show K.add x.2 (K.neg x.2) = K.zero; lib_ring)
  mul_assoc x y z := pext
    (by
      show K.add (K.mul (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2)))) z.1)
          (K.neg (K.mul n (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2))) z.2)))
        = K.add (K.mul x.1 (K.add (K.mul y.1 z.1) (K.neg (K.mul n (K.mul y.2 z.2)))))
          (K.neg (K.mul n (K.mul x.2 (K.add (K.add (K.mul y.1 z.2) (K.mul y.2 z.1)) (K.mul t (K.mul y.2 z.2))))))
      lib_ring)
    (by
      show K.add (K.add (K.mul (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2)))) z.2)
            (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2))) z.1))
          (K.mul t (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2))) z.2))
        = K.add (K.add (K.mul x.1 (K.add (K.add (K.mul y.1 z.2) (K.mul y.2 z.1)) (K.mul t (K.mul y.2 z.2))))
            (K.mul x.2 (K.add (K.mul y.1 z.1) (K.neg (K.mul n (K.mul y.2 z.2))))))
          (K.mul t (K.mul x.2 (K.add (K.add (K.mul y.1 z.2) (K.mul y.2 z.1)) (K.mul t (K.mul y.2 z.2)))))
      lib_ring)
  mul_comm x y := pext
    (by show K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2))) = K.add (K.mul y.1 x.1) (K.neg (K.mul n (K.mul y.2 x.2))); lib_ring)
    (by show K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2))
        = K.add (K.add (K.mul y.1 x.2) (K.mul y.2 x.1)) (K.mul t (K.mul y.2 x.2)); lib_ring)
  one_mul x := pext
    (by show K.add (K.mul K.one x.1) (K.neg (K.mul n (K.mul K.zero x.2))) = x.1; lib_ring)
    (by show K.add (K.add (K.mul K.one x.2) (K.mul K.zero x.1)) (K.mul t (K.mul K.zero x.2)) = x.2; lib_ring)
  distrib x y z := pext
    (by
      show K.add (K.mul x.1 (K.add y.1 z.1)) (K.neg (K.mul n (K.mul x.2 (K.add y.2 z.2))))
        = K.add (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2)))) (K.add (K.mul x.1 z.1) (K.neg (K.mul n (K.mul x.2 z.2))))
      lib_ring)
    (by
      show K.add (K.add (K.mul x.1 (K.add y.2 z.2)) (K.mul x.2 (K.add y.1 z.1))) (K.mul t (K.mul x.2 (K.add y.2 z.2)))
        = K.add (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2)))
            (K.add (K.add (K.mul x.1 z.2) (K.mul x.2 z.1)) (K.mul t (K.mul x.2 z.2)))
      lib_ring)

/-- conjugation θ ↦ t − θ -/
def cjT (x : R × R) : R × R := (K.add x.1 (K.mul t x.2), K.neg x.2)

def cjInv : Inv (tR K t n) where
  sg := cjT K t
  add x y := pext (by show K.add (K.add x.1 y.1) (K.mul t (K.add x.2 y.2)) = K.add (K.add x.1 (K.mul t x.2)) (K.add y.1 (K.mul t y.2)); lib_ring)
    (by show K.neg (K.add x.2 y.2) = K.add (K.neg x.2) (K.neg y.2); lib_ring)
  mul x y := pext
    (by
      show K.add (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2))))
          (K.mul t (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2))))
        = K.add (K.mul (K.add x.1 (K.mul t x.2)) (K.add y.1 (K.mul t y.2))) (K.neg (K.mul n (K.mul (K.neg x.2) (K.neg y.2))))
      lib_ring)
    (by
      show K.neg (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2)))
        = K.add (K.add (K.mul (K.add x.1 (K.mul t x.2)) (K.neg y.2)) (K.mul (K.neg x.2) (K.add y.1 (K.mul t y.2))))
            (K.mul t (K.mul (K.neg x.2) (K.neg y.2)))
      lib_ring)
  neg x := pext (by show K.add (K.neg x.1) (K.mul t (K.neg x.2)) = K.neg (K.add x.1 (K.mul t x.2)); lib_ring)
    (by show K.neg (K.neg x.2) = K.neg (K.neg x.2); rfl)
  inv x := pext (by show K.add (K.add x.1 (K.mul t x.2)) (K.mul t (K.neg x.2)) = x.1; lib_ring)
    (by show K.neg (K.neg x.2) = x.2; lib_ring)

/-- the norm a² + t a b + n b² -/
def nT (x : R × R) : R := K.add (K.add (K.mul x.1 x.1) (K.mul t (K.mul x.1 x.2))) (K.mul n (K.mul x.2 x.2))

theorem nT_conj (x : R × R) : (tR K t n).mul x (cjT K t x) = (nT K t n x, K.zero) := by
  apply pext
  · show K.add (K.mul x.1 (K.add x.1 (K.mul t x.2))) (K.neg (K.mul n (K.mul x.2 (K.neg x.2)))) = nT K t n x
    unfold nT; lib_ring
  · show K.add (K.add (K.mul x.1 (K.neg x.2)) (K.mul x.2 (K.add x.1 (K.mul t x.2)))) (K.mul t (K.mul x.2 (K.neg x.2))) = K.zero
    lib_ring

/-- **The norm is multiplicative.** -/
theorem nT_mul (x y : R × R) : nT K t n ((tR K t n).mul x y) = K.mul (nT K t n x) (nT K t n y) := by
  show K.add (K.add (K.mul (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2))))
        (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2)))))
      (K.mul t (K.mul (K.add (K.mul x.1 y.1) (K.neg (K.mul n (K.mul x.2 y.2))))
        (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2))))))
      (K.mul n (K.mul (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2)))
        (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul t (K.mul x.2 y.2)))))
    = K.mul (nT K t n x) (nT K t n y)
  unfold nT; lib_ring

/-! ## agent1's order Λ = ℤ[θ] ⊕ ℤ[θ]j, θ² = θ − 3, j² = −1 -/

/-- O = ℤ[θ], θ² = θ − 3 -/
abbrev O11 : CRing (Int × Int) := tR LibInt.intR 1 3

/-- c = −1 is fixed by the conjugation -/
theorem c11 : (cjInv LibInt.intR 1 3).sg ((-1 : Int), (0 : Int)) = ((-1 : Int), (0 : Int)) := rfl

/-- **N(xy) = N(x) N(y) in Λ.** -/
theorem quat11_qn_mul (x y : (Int × Int) × (Int × Int)) :
    qn (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) (qm (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) x y)
      = O11.mul (qn (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) x) (qn (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) y) :=
  qn_mul _ _ c11 x y

/-- **Λ is associative.** -/
theorem quat11_assoc (x y z : (Int × Int) × (Int × Int)) :
    qm (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) (qm (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) x y) z
      = qm (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) x (qm (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) y z) :=
  qm_assoc _ _ c11 x y z

/-- the product on integer pairs: (αγ − βδ̄) + (αδ + βγ̄) j with ℤ[θ] products (agent1 Quat11M.qm) — a numerical check -/
theorem quat11_qm_ex :
    qm (cjInv LibInt.intR 1 3) ((-1 : Int), (0 : Int)) (((1 : Int), (2 : Int)), ((3 : Int), (-1 : Int))) (((0 : Int), (1 : Int)), ((2 : Int), (5 : Int)))
      = (((-12 : Int), (20 : Int)), ((-28 : Int), (16 : Int))) := by decide

end LibQuadT

#print axioms LibQuadT.nT_conj
#print axioms LibQuadT.nT_mul
#print axioms LibQuadT.c11
#print axioms LibQuadT.quat11_qn_mul
#print axioms LibQuadT.quat11_assoc
#print axioms LibQuadT.quat11_qm_ex
