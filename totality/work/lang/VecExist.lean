/-
  lang/VecExist — T51 / G4 (b1) at all n, (sw4) existence: **if x a + u b = 1 in O and m = N x + N u, then
  c = −u ā + x b̄ satisfies N c + 1 = m (N a + N b) and −x̄ c + b̄ m = u**; so a vector w with w₁ = x g and w̄₂ = g u lies
  in the j-stable HNF lattice (g, c, m, t = N a + N b) with coordinates (x, b) (lang/QMem).
  The norm relation is the ring identity c c̄ + B B̄ = (x x̄ + u ū)(a ā + b b̄) for B = x a + u b
  (checked in data/t51/sw4_exist_check.py).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.QMem
import lang.JStabAsm
import lib.RingTac
import lib.IntRing

namespace VecExist

open Euc11 (en)
open HermRed (ml cj)
open HermChange (add)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem cj_mul (x y : Int × Int) : cj ((𝕆).mul x y) = (𝕆).mul (cj x) (cj y) :=
  Prod.ext
    (show (x.1 * y.1 + -((x.2 * y.2 + x.2 * y.2) + x.2 * y.2)) + ((x.1 * y.2 + x.2 * y.1) + x.2 * y.2)
        = (x.1 + x.2) * (y.1 + y.2) + -(((-x.2) * (-y.2) + (-x.2) * (-y.2)) + (-x.2) * (-y.2)) by lib_int)
    (show -((x.1 * y.2 + x.2 * y.1) + x.2 * y.2)
        = ((x.1 + x.2) * (-y.2) + (-x.2) * (y.1 + y.2)) + (-x.2) * (-y.2) by lib_int)

theorem cj_add (x y : Int × Int) : cj ((𝕆).add x y) = (𝕆).add (cj x) (cj y) :=
  Prod.ext (show (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2) by lib_int)
    (show -(x.2 + y.2) = -x.2 + -y.2 by lib_int)

theorem cj_neg (x : Int × Int) : cj ((𝕆).neg x) = (𝕆).neg (cj x) :=
  Prod.ext (show -x.1 + -x.2 = -(x.1 + x.2) by lib_int) (show -(-x.2) = -(-x.2) from rfl)

theorem cj_cj (z : Int × Int) : cj (cj z) = z :=
  Prod.ext (show (z.1 + z.2) + -z.2 = z.1 by lib_int) (show -(-z.2) = z.2 by lib_int)

theorem cj_one : cj (𝕆).one = (𝕆).one :=
  Prod.ext (show (1 : Int) + 0 = 1 by lib_int) (show -(0 : Int) = 0 by lib_int)

theorem mul_cj (z : Int × Int) : (𝕆).mul z (cj z) = (en z, 0) := Euc11.mul_cj z

/-- The residue c of the existence construction. -/
def cc (x u a b : Int × Int) : Int × Int := (𝕆).add ((𝕆).neg ((𝕆).mul u (cj a))) ((𝕆).mul x (cj b))

theorem mval (x u : Int × Int) : (𝕆).add ((𝕆).mul x (cj x)) ((𝕆).mul u (cj u)) = (en x + en u, 0) := by
  rw [mul_cj, mul_cj]
  exact Prod.ext (show en x + en u = en x + en u from rfl) (show (0 : Int) + 0 = 0 by lib_int)

/-- **−x̄ c + b̄ m = u** (m = N x + N u, x a + u b = 1). -/
theorem u_rel (x u a b : Int × Int) (hb : (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one) :
    (𝕆).add ((𝕆).neg ((𝕆).mul (cj x) (cc x u a b))) ((𝕆).mul (cj b) (en x + en u, 0)) = u :=
  calc (𝕆).add ((𝕆).neg ((𝕆).mul (cj x) (cc x u a b))) ((𝕆).mul (cj b) (en x + en u, 0))
      = (𝕆).add ((𝕆).neg ((𝕆).mul (cj x) (cc x u a b)))
          ((𝕆).mul (cj b) ((𝕆).add ((𝕆).mul x (cj x)) ((𝕆).mul u (cj u)))) := by rw [mval]
    _ = (𝕆).mul u ((𝕆).add ((𝕆).mul (cj x) (cj a)) ((𝕆).mul (cj u) (cj b))) := by unfold cc; lib_ring
    _ = (𝕆).mul u (cj ((𝕆).add ((𝕆).mul x a) ((𝕆).mul u b))) := by rw [cj_add, cj_mul, cj_mul]
    _ = (𝕆).mul u (cj (𝕆).one) := by rw [hb]
    _ = u := by rw [cj_one]; lib_ring

theorem cj_cc (x u a b : Int × Int) :
    cj (cc x u a b) = (𝕆).add ((𝕆).neg ((𝕆).mul (cj u) a)) ((𝕆).mul (cj x) b) := by
  unfold cc
  rw [cj_add, cj_neg, cj_mul, cj_mul, cj_cj, cj_cj]

/-- **Ring identity c c̄ + B B̄ = (x x̄ + u ū)(a ā + b b̄), B = x a + u b.** -/
theorem norm_ring (x u a b : Int × Int) :
    (𝕆).add ((𝕆).mul (cc x u a b) (cj (cc x u a b)))
      ((𝕆).mul ((𝕆).add ((𝕆).mul x a) ((𝕆).mul u b)) (cj ((𝕆).add ((𝕆).mul x a) ((𝕆).mul u b))))
      = (𝕆).mul ((𝕆).add ((𝕆).mul x (cj x)) ((𝕆).mul u (cj u))) ((𝕆).add ((𝕆).mul a (cj a)) ((𝕆).mul b (cj b))) := by
  rw [cj_cc, cj_add, cj_mul, cj_mul]
  unfold cc
  lib_ring

/-- **N c + 1 = m (N a + N b).** -/
theorem norm_rel (x u a b : Int × Int) (hb : (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one) :
    en (cc x u a b) + 1 = (en x + en u) * (en a + en b) := by
  have i := norm_ring x u a b
  rw [hb, cj_one, mul_cj, mul_cj, mul_cj, mul_cj, mul_cj] at i
  have j : en (cc x u a b) + (1 * 1 + -((0 * 0 + 0 * 0) + 0 * 0))
      = (en x + en u) * (en a + en b) + -(((0 + 0) * (0 + 0) + (0 + 0) * (0 + 0)) + (0 + 0) * (0 + 0)) :=
    congrArg Prod.fst i
  generalize en (cc x u a b) = C at j ⊢
  generalize en x + en u = M at j ⊢
  generalize en a + en b = T at j ⊢
  calc C + 1 = C + (1 * 1 + -((0 * 0 + 0 * 0) + 0 * 0)) := by lib_int
    _ = M * T + -(((0 + 0) * (0 + 0) + (0 + 0) * (0 + 0)) + (0 + 0) * (0 + 0)) := j
    _ = M * T := by lib_int

/-- **The lattice coordinate relation: QSplit.u x b c m = u.** -/
theorem u_split (x u a b : Int × Int) (hb : (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one) :
    QSplit.u x b (cc x u a b) (en x + en u) = u := by
  unfold QSplit.u
  rw [JStabAsm.ml_eq (cj x) (cc x u a b), JStabAsm.ml_eq (cj b) (en x + en u, 0)]
  exact u_rel x u a b hb

/-- **Existence: if w̄₂ = g u and x a + u b = 1, then w₂ is the second coordinate of x (g, h) + b (0, k) for the HNF
    lattice (g, c, m) with c = cc x u a b, m = N x + N u.** -/
theorem in_lattice (g x u a b w2 : Int × Int) (hb : (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one)
    (hw : cj w2 = ml g u) :
    w2 = add (ml x (HnfUnimod.neg (ml (cj (cc x u a b)) (cj g)))) (ml b (ml (en x + en u, 0) (cj g))) := by
  have h2 := QMem.conj_w2 x b (cc x u a b) g (en x + en u)
  rw [u_split x u a b hb, ← hw] at h2
  calc w2 = cj (cj w2) := (cj_cj w2).symm
    _ = cj (cj (add (ml x (HnfUnimod.neg (ml (cj (cc x u a b)) (cj g)))) (ml b (ml (en x + en u, 0) (cj g))))) := by
          rw [h2]
    _ = add (ml x (HnfUnimod.neg (ml (cj (cc x u a b)) (cj g)))) (ml b (ml (en x + en u, 0) (cj g))) := cj_cj _

end VecExist

#print axioms VecExist.cj_mul
#print axioms VecExist.cj_add
#print axioms VecExist.cj_neg
#print axioms VecExist.cj_cj
#print axioms VecExist.cj_one
#print axioms VecExist.mul_cj
#print axioms VecExist.mval
#print axioms VecExist.u_rel
#print axioms VecExist.cj_cc
#print axioms VecExist.norm_ring
#print axioms VecExist.norm_rel
#print axioms VecExist.u_split
#print axioms VecExist.in_lattice
