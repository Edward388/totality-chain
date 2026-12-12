/-
  bsd/KInt.lean — BSD goal T39F-E1c-1d (second piece): integers in ℚ[t]/(g). The embedding c ↦ kofInt g c is a ring
  map, and in the ring kRing (bsd/KCRing) it is the canonical cast castZ:
    qI_add, qI_mul           qI (a + b) = qI a + qI b,  qI (a b) = qI a · qI b         (in the chain's ℚ)
    kofInt_add, kofInt_mul   the same for kofInt g, through pmod (bsd/KRem.pmod_eq)
    kofIntK_add, kofIntK_mul, kofIntK_zero, kofIntK_one
    neg_of_add               y + x = 0 ⇒ y = −x  in any commutative ring
    kofIntK_castN, kofIntK_neg, kofIntK_castZ   kofIntK c = castZ kRing c
  So the integer coefficients of a polynomial tuple (built from the curve's a_i) evaluate to ring expressions that
  lib_ring can compare with the addition-law certificates.
  Lean 4 core plus bsd/KEval, bsd/KDom. Proofs by hand.
-/
import bsd.KEval
import bsd.KDom

namespace KInt
open LibRat LibInt Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing

theorem qI_add (a b : Int) : qI (a + b) = addQ (qI a) (qI b) := by
  show normQ (a + b) 1 _ = addQ (normQ a 1 _) (normQ b 1 _)
  rw [add_nn]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  show (a + b) * 1 = (a * 1 + b * 1) * 1
  lib_int

theorem qI_mul (a b : Int) : qI (a * b) = mulQ (qI a) (qI b) := by
  show normQ (a * b) 1 _ = mulQ (normQ a 1 _) (normQ b 1 _)
  rw [mul_nn]

theorem ceq_zero : CEq [zeroQ] [] := fun k => by
  cases k with
  | zero => rfl
  | succ k => rfl

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
theorem kofInt_add (a b : Int) : kofInt g (a + b) = kadd g (kofInt g a) (kofInt g b) := by
  have e : kadd g (kofInt g a) (kofInt g b) = pmod g (padd [qI a] [qI b]) :=
    pmod_eq g n hg hg1 (cong_padd g (cong_symm g (pmod_cong g [qI a])) (cong_symm g (pmod_cong g [qI b])))
  rw [e]
  show pmod g [qI (a + b)] = pmod g [addQ (qI a) (qI b)]
  rw [qI_add]

include hg hg1 in
theorem kofInt_mul (a b : Int) : kofInt g (a * b) = kmul g (kofInt g a) (kofInt g b) := by
  have e : kmul g (kofInt g a) (kofInt g b) = pmod g [mulQ (qI a) (qI b)] :=
    pmod_eq g n hg hg1 (cong_trans g (cong_pmul g (cong_symm g (pmod_cong g [qI a])) (cong_symm g (pmod_cong g [qI b])))
      (cong_of_ceq g (KDom.mul_single (qI a) (qI b))))
  rw [e]
  show pmod g [qI (a * b)] = pmod g [mulQ (qI a) (qI b)]
  rw [qI_mul]

theorem kofIntK_add (a b : Int) :
    kofIntK g n hg hg1 (a + b) = (kRing g n hg hg1).add (kofIntK g n hg hg1 a) (kofIntK g n hg hg1 b) :=
  Subtype.ext (kofInt_add g n hg hg1 a b)

theorem kofIntK_mul (a b : Int) :
    kofIntK g n hg hg1 (a * b) = (kRing g n hg hg1).mul (kofIntK g n hg hg1 a) (kofIntK g n hg hg1 b) :=
  Subtype.ext (kofInt_mul g n hg hg1 a b)

theorem kofIntK_zero : kofIntK g n hg hg1 0 = (kRing g n hg hg1).zero := by
  apply Subtype.ext
  show pmod g [qI 0] = []
  have e : pmod g [qI 0] = pmod g [] := pmod_eq g n hg hg1 (cong_of_ceq g ceq_zero)
  rw [e]
  exact pmod_nil g n hg hg1

theorem kofIntK_one : kofIntK g n hg hg1 1 = (kRing g n hg hg1).one := rfl

theorem kofIntK_castN : ∀ m : Nat, kofIntK g n hg hg1 (Int.ofNat m) = castN (kRing g n hg hg1) m
  | 0 => kofIntK_zero g n hg hg1
  | m + 1 => by
    show kofIntK g n hg hg1 (Int.ofNat m + 1) = (kRing g n hg hg1).add (kRing g n hg hg1).one (castN (kRing g n hg hg1) m)
    rw [kofIntK_add, kofIntK_castN m, kofIntK_one]
    exact (kRing g n hg hg1).add_comm _ _

end

theorem neg_of_add {R : Type} (K : CRing R) (x y : R) (h : K.add y x = K.zero) : y = K.neg x := by
  have e : y = K.add (K.add y x) (K.neg x) := by lib_ring
  rw [e, h]
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

theorem kofIntK_neg (a : Int) : kofIntK g n hg hg1 (-a) = (kRing g n hg hg1).neg (kofIntK g n hg hg1 a) := by
  apply neg_of_add (kRing g n hg hg1)
  rw [← kofIntK_add]
  have e : -a + a = 0 := by lib_int
  rw [e]
  exact kofIntK_zero g n hg hg1

/-- **kofIntK is the canonical cast.** -/
theorem kofIntK_castZ : ∀ c : Int, kofIntK g n hg hg1 c = castZ (kRing g n hg hg1) c
  | .ofNat m => kofIntK_castN g n hg hg1 m
  | .negSucc m => by
    show kofIntK g n hg hg1 (-(Int.ofNat (m + 1))) = (kRing g n hg hg1).neg (castN (kRing g n hg hg1) (m + 1))
    rw [kofIntK_neg, kofIntK_castN]

end

end KInt

#print axioms KInt.qI_add
#print axioms KInt.qI_mul
#print axioms KInt.ceq_zero
#print axioms KInt.kofInt_add
#print axioms KInt.kofInt_mul
#print axioms KInt.kofIntK_add
#print axioms KInt.kofIntK_mul
#print axioms KInt.kofIntK_zero
#print axioms KInt.kofIntK_one
#print axioms KInt.kofIntK_castN
#print axioms KInt.neg_of_add
#print axioms KInt.kofIntK_neg
#print axioms KInt.kofIntK_castZ
