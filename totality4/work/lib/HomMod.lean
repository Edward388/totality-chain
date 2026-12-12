/-
  lib/HomMod.lean — T46 shared library: Hom(R^n, R^m) as matrices (any commutative ring): the action is linear in
  the matrix, and composition (rectangular, inner size n) is bilinear and associative.
    madd', msmul, mzero     sum, scalar multiple and zero of matrices
    mvec_madd, mvec_msmul, mvec_mzero   (A + B)x = Ax + Bx, (cA)x = c(Ax), 0x = 0
    mcomp n A B             (AB)_il = Σ_{k<n} A_ik B_kl
    mcomp_add_l, mcomp_add_r, mcomp_smul_l   bilinearity
    mvec_mcomp              (AB)x = A(Bx)   (ModFin.mvec_comp)
    mcomp_assoc             (AB)C = A(BC)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModFin

namespace LibHomMod
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin

variable {R : Type} (K : CRing R)

def madd' (A B : Nat → Nat → R) : Nat → Nat → R := fun i j => K.add (A i j) (B i j)
def msmul (c : R) (A : Nat → Nat → R) : Nat → Nat → R := fun i j => K.mul c (A i j)
def mzero : Nat → Nat → R := fun _ _ => K.zero

theorem mvec_madd (n : Nat) (A B : Nat → Nat → R) (x : Nat → R) (i : Nat) :
    mvec (toSemi K) n (madd' K A B) x i = K.add (mvec (toSemi K) n A x i) (mvec (toSemi K) n B x i) :=
  (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (K.add (A i k) (B i k)) (x k) = K.add (K.mul (A i k) (x k)) (K.mul (B i k) (x k)); lib_ring) (rng n)).trans
    (sum_add (toSemi K) (fun k => K.mul (A i k) (x k)) (fun k => K.mul (B i k) (x k)) (rng n))

theorem mvec_msmul (n : Nat) (c : R) (A : Nat → Nat → R) (x : Nat → R) (i : Nat) :
    mvec (toSemi K) n (msmul K c A) x i = K.mul c (mvec (toSemi K) n A x i) :=
  (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (K.mul c (A i k)) (x k) = K.mul c (K.mul (A i k) (x k)); lib_ring) (rng n)).trans
    (mul_sum (toSemi K) c (fun k => K.mul (A i k) (x k)) (rng n)).symm

theorem mvec_mzero (n : Nat) (x : Nat → R) (i : Nat) : mvec (toSemi K) n (mzero K) x i = K.zero :=
  (sum_ext (toSemi K) _ (fun _ => K.zero) (fun k => by show K.mul K.zero (x k) = K.zero; lib_ring) (rng n)).trans
    (sum_zero (toSemi K) _)

/-- (AB)_il with inner size n. -/
def mcomp (n : Nat) (A B : Nat → Nat → R) : Nat → Nat → R := fun i l =>
  sum (toSemi K) (fun k => K.mul (A i k) (B k l)) (rng n)

theorem mcomp_add_l (n : Nat) (A A' B : Nat → Nat → R) (i l : Nat) :
    mcomp K n (madd' K A A') B i l = K.add (mcomp K n A B i l) (mcomp K n A' B i l) :=
  (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (K.add (A i k) (A' i k)) (B k l) = K.add (K.mul (A i k) (B k l)) (K.mul (A' i k) (B k l)); lib_ring) (rng n)).trans
    (sum_add (toSemi K) _ _ (rng n))

theorem mcomp_add_r (n : Nat) (A B B' : Nat → Nat → R) (i l : Nat) :
    mcomp K n A (madd' K B B') i l = K.add (mcomp K n A B i l) (mcomp K n A B' i l) :=
  (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (A i k) (K.add (B k l) (B' k l)) = K.add (K.mul (A i k) (B k l)) (K.mul (A i k) (B' k l)); lib_ring) (rng n)).trans
    (sum_add (toSemi K) _ _ (rng n))

theorem mcomp_smul_l (n : Nat) (c : R) (A B : Nat → Nat → R) (i l : Nat) :
    mcomp K n (msmul K c A) B i l = K.mul c (mcomp K n A B i l) :=
  (sum_ext (toSemi K) _ _ (fun k => by
    show K.mul (K.mul c (A i k)) (B k l) = K.mul c (K.mul (A i k) (B k l)); lib_ring) (rng n)).trans
    (mul_sum (toSemi K) c _ (rng n)).symm

/-- (AB)x = A(Bx) (A : R^n → R^m, B : R^p → R^n). -/
theorem mvec_mcomp (n p : Nat) (A B : Nat → Nat → R) (x : Nat → R) (i : Nat) :
    mvec (toSemi K) p (mcomp K n A B) x i = mvec (toSemi K) n A (mvec (toSemi K) p B x) i :=
  (mvec_comp K n p A B x i).symm

/-- **(AB)C = A(BC).** -/
theorem mcomp_assoc (n p : Nat) (A B C : Nat → Nat → R) (i l : Nat) :
    mcomp K p (mcomp K n A B) C i l = mcomp K n A (mcomp K p B C) i l :=
  (mvec_mcomp K n p A B (fun k => C k l) i)

end LibHomMod

#print axioms LibHomMod.mvec_madd
#print axioms LibHomMod.mvec_msmul
#print axioms LibHomMod.mvec_mzero
#print axioms LibHomMod.mcomp_add_l
#print axioms LibHomMod.mcomp_add_r
#print axioms LibHomMod.mcomp_smul_l
#print axioms LibHomMod.mvec_mcomp
#print axioms LibHomMod.mcomp_assoc
