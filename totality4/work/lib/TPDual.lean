/-
  lib/TPDual.lean — T46 shared library (G1087d): truncated polynomials with dual-number coefficients.

  D₀ = TP R 1 = R[ε]/(ε²) (DualNum), A ∈ TP D₀ r = D₀[X]/(X^{r+1}):
    fstM A, sndM A ∈ TP R r     coefficientwise ε⁰- and ε¹-parts
    fstM_mul   fstM (AB) = fstM A · fstM B                    (ring homomorphism, with fstM_add, fstM_one)
    sndM_mul   sndM (AB) = fstM A · sndM B + sndM A · fstM B  (derivation, with sndM_add)
    fstM_iota, sndM_iota, fstM_X, sndM_X, fstM_sum, sndM_sum, fstM_pw
  So the ε-part of an identity in D₀[X]/(X^{r+1}) is an identity in R[X]/(X^{r+1}) (formal derivatives in a parameter).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DualNum

namespace LibTPDual
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibQPoch LibCvAlg LibNewton LibDualNum

variable {R : Type} (K : CRing R)

def f0 (a : TP R 1) : R := coeff K 1 a 0
def f1 (a : TP R 1) : R := coeff K 1 a 1

theorem dn_coeff (a : TP R 1) : a = dn K (f0 K a) (f1 K a) := by
  apply tp_ext K 1
  intro k hk
  cases k with
  | zero => exact (dn_fst K _ _).symm
  | succ k =>
    cases k with
    | zero => exact (dn_snd K _ _).symm
    | succ k => exact absurd (Nat.le_of_succ_le_succ hk) (Nat.not_succ_le_zero k)

theorem f0_add (a b : TP R 1) : f0 K ((tpR K 1).add a b) = K.add (f0 K a) (f0 K b) := coeff_add K 1 a b 0 (Nat.zero_le 1)
theorem f1_add (a b : TP R 1) : f1 K ((tpR K 1).add a b) = K.add (f1 K a) (f1 K b) := coeff_add K 1 a b 1 (Nat.le_refl 1)

theorem mul_dn (a b : TP R 1) :
    (tpR K 1).mul a b = dn K (K.mul (f0 K a) (f0 K b)) (K.add (K.mul (f0 K a) (f1 K b)) (K.mul (f1 K a) (f0 K b))) := by
  have h := dn_mul K (f0 K a) (f1 K a) (f0 K b) (f1 K b)
  rw [← dn_coeff K a, ← dn_coeff K b] at h
  exact h

theorem f0_mul (a b : TP R 1) : f0 K ((tpR K 1).mul a b) = K.mul (f0 K a) (f0 K b) := by
  unfold f0; rw [mul_dn K a b]; exact dn_fst K _ _
theorem f1_mul (a b : TP R 1) : f1 K ((tpR K 1).mul a b) = K.add (K.mul (f0 K a) (f1 K b)) (K.mul (f1 K a) (f0 K b)) := by
  unfold f1; rw [mul_dn K a b]; exact dn_snd K _ _

theorem f0_zero : f0 K (tpR K 1).zero = K.zero := coeff_zero K 1 0 (Nat.zero_le 1)
theorem f1_zero : f1 K (tpR K 1).zero = K.zero := coeff_zero K 1 1 (Nat.le_refl 1)
theorem f0_dn (a b : R) : f0 K (dn K a b) = a := dn_fst K a b
theorem f1_dn (a b : R) : f1 K (dn K a b) = b := dn_snd K a b

theorem cv_f0 : ∀ (k : Nat) (f g : Nat → TP R 1), f0 K (cv (tpR K 1) f g k) = cv K (fun i => f0 K (f i)) (fun i => f0 K (g i)) k
  | 0, f, g => f0_mul K (f 0) (g 0)
  | k + 1, f, g => by
    show f0 K ((tpR K 1).add ((tpR K 1).mul (f 0) (g (k + 1))) (cv (tpR K 1) (fun i => f (i + 1)) g k))
      = K.add (K.mul (f0 K (f 0)) (f0 K (g (k + 1)))) (cv K (fun i => f0 K (f (i + 1))) (fun i => f0 K (g i)) k)
    rw [f0_add, f0_mul, cv_f0 k]

theorem cv_f1 : ∀ (k : Nat) (f g : Nat → TP R 1), f1 K (cv (tpR K 1) f g k)
    = K.add (cv K (fun i => f0 K (f i)) (fun i => f1 K (g i)) k) (cv K (fun i => f1 K (f i)) (fun i => f0 K (g i)) k)
  | 0, f, g => f1_mul K (f 0) (g 0)
  | k + 1, f, g => by
    show f1 K ((tpR K 1).add ((tpR K 1).mul (f 0) (g (k + 1))) (cv (tpR K 1) (fun i => f (i + 1)) g k))
      = K.add (K.add (K.mul (f0 K (f 0)) (f1 K (g (k + 1)))) (cv K (fun i => f0 K (f (i + 1))) (fun i => f1 K (g i)) k))
          (K.add (K.mul (f1 K (f 0)) (f0 K (g (k + 1)))) (cv K (fun i => f1 K (f (i + 1))) (fun i => f0 K (g i)) k))
    rw [f1_add, f1_mul, cv_f1 k]
    lib_ring

section Maps
variable (r : Nat)

def fstM (A : TP (TP R 1) r) : TP R r := build r (fun d => f0 K (coeff (tpR K 1) r A d))
def sndM (A : TP (TP R 1) r) : TP R r := build r (fun d => f1 K (coeff (tpR K 1) r A d))

theorem coeff_fstM (A : TP (TP R 1) r) (d : Nat) (hd : d ≤ r) : coeff K r (fstM K r A) d = f0 K (coeff (tpR K 1) r A d) :=
  coeff_build K r _ d hd
theorem coeff_sndM (A : TP (TP R 1) r) (d : Nat) (hd : d ≤ r) : coeff K r (sndM K r A) d = f1 K (coeff (tpR K 1) r A d) :=
  coeff_build K r _ d hd

theorem fstM_add (A B : TP (TP R 1) r) : fstM K r ((tpR (tpR K 1) r).add A B) = (tpR K r).add (fstM K r A) (fstM K r B) := by
  apply tp_ext K r; intro d hd
  rw [coeff_fstM K r _ d hd, coeff_add (tpR K 1) r A B d hd, f0_add, coeff_add K r _ _ d hd, coeff_fstM K r _ d hd, coeff_fstM K r _ d hd]

theorem sndM_add (A B : TP (TP R 1) r) : sndM K r ((tpR (tpR K 1) r).add A B) = (tpR K r).add (sndM K r A) (sndM K r B) := by
  apply tp_ext K r; intro d hd
  rw [coeff_sndM K r _ d hd, coeff_add (tpR K 1) r A B d hd, f1_add, coeff_add K r _ _ d hd, coeff_sndM K r _ d hd, coeff_sndM K r _ d hd]

theorem fstM_mul (A B : TP (TP R 1) r) : fstM K r ((tpR (tpR K 1) r).mul A B) = (tpR K r).mul (fstM K r A) (fstM K r B) := by
  apply tp_ext K r; intro d hd
  rw [coeff_fstM K r _ d hd, coeff_mul (tpR K 1) r A B d hd, cv_f0, coeff_mul K r _ _ d hd]
  unfold fstM
  rw [cv_build_l K r _ _ d hd, cv_build_r K r _ _ d hd]

theorem sndM_mul (A B : TP (TP R 1) r) : sndM K r ((tpR (tpR K 1) r).mul A B)
    = (tpR K r).add ((tpR K r).mul (fstM K r A) (sndM K r B)) ((tpR K r).mul (sndM K r A) (fstM K r B)) := by
  apply tp_ext K r; intro d hd
  rw [coeff_sndM K r _ d hd, coeff_mul (tpR K 1) r A B d hd, cv_f1, coeff_add K r _ _ d hd, coeff_mul K r _ _ d hd, coeff_mul K r _ _ d hd]
  unfold fstM sndM
  rw [cv_build_l K r _ _ d hd, cv_build_r K r _ _ d hd, cv_build_l K r _ _ d hd, cv_build_r K r _ _ d hd]

theorem fstM_iota (a : TP R 1) : fstM K r (iota (tpR K 1) r a) = iota K r (f0 K a) := by
  apply tp_ext K r; intro d hd
  rw [coeff_fstM K r _ d hd]
  show f0 K (coeff (tpR K 1) r (build r (dl (tpR K 1) a)) d) = coeff K r (build r (dl K (f0 K a))) d
  rw [coeff_build (tpR K 1) r _ d hd, coeff_build K r _ d hd]
  cases d with
  | zero => rfl
  | succ d => exact f0_zero K

theorem sndM_iota (a : TP R 1) : sndM K r (iota (tpR K 1) r a) = iota K r (f1 K a) := by
  apply tp_ext K r; intro d hd
  rw [coeff_sndM K r _ d hd]
  show f1 K (coeff (tpR K 1) r (build r (dl (tpR K 1) a)) d) = coeff K r (build r (dl K (f1 K a))) d
  rw [coeff_build (tpR K 1) r _ d hd, coeff_build K r _ d hd]
  cases d with
  | zero => rfl
  | succ d => exact f1_zero K

theorem f0_one : f0 K (tpR K 1).one = K.one := by
  show coeff K 1 (build 1 (dl K K.one)) 0 = K.one
  rw [coeff_build K 1 _ 0 (Nat.zero_le 1)]; rfl
theorem f1_one : f1 K (tpR K 1).one = K.zero := by
  show coeff K 1 (build 1 (dl K K.one)) 1 = K.zero
  rw [coeff_build K 1 _ 1 (Nat.le_refl 1)]; rfl

theorem fstM_one : fstM K r (tpR (tpR K 1) r).one = (tpR K r).one := by
  rw [show (tpR (tpR K 1) r).one = iota (tpR K 1) r (tpR K 1).one from rfl, fstM_iota, f0_one]; rfl

theorem sndM_one : sndM K r (tpR (tpR K 1) r).one = (tpR K r).zero := by
  rw [show (tpR (tpR K 1) r).one = iota (tpR K 1) r (tpR K 1).one from rfl, sndM_iota, f1_one, iota_zero]

theorem fstM_zero : fstM K r (tpR (tpR K 1) r).zero = (tpR K r).zero := by
  apply tp_ext K r; intro d hd
  rw [coeff_fstM K r _ d hd, coeff_zero (tpR K 1) r d hd, f0_zero, coeff_zero K r d hd]

theorem sndM_zero : sndM K r (tpR (tpR K 1) r).zero = (tpR K r).zero := by
  apply tp_ext K r; intro d hd
  rw [coeff_sndM K r _ d hd, coeff_zero (tpR K 1) r d hd, f1_zero, coeff_zero K r d hd]

theorem fstM_X : fstM K r (X (tpR K 1) r) = X K r := by
  apply tp_ext K r; intro d hd
  rw [coeff_fstM K r _ d hd]
  show f0 K (coeff (tpR K 1) r (build r (sh (tpR K 1) (dl (tpR K 1) (tpR K 1).one))) d) = coeff K r (build r (sh K (dl K K.one))) d
  rw [coeff_build (tpR K 1) r _ d hd, coeff_build K r _ d hd]
  cases d with
  | zero => exact f0_zero K
  | succ d =>
    cases d with
    | zero => exact f0_one K
    | succ d => exact f0_zero K

theorem sndM_X : sndM K r (X (tpR K 1) r) = (tpR K r).zero := by
  apply tp_ext K r; intro d hd
  rw [coeff_sndM K r _ d hd, coeff_zero K r d hd]
  show f1 K (coeff (tpR K 1) r (build r (sh (tpR K 1) (dl (tpR K 1) (tpR K 1).one))) d) = K.zero
  rw [coeff_build (tpR K 1) r _ d hd]
  cases d with
  | zero => exact f1_zero K
  | succ d =>
    cases d with
    | zero => exact f1_one K
    | succ d => exact f1_zero K

theorem fstM_sum {A : Type} (F : A → TP (TP R 1) r) : ∀ l : List A,
    fstM K r (sum (toSemi (tpR (tpR K 1) r)) F l) = sum (toSemi (tpR K r)) (fun a => fstM K r (F a)) l
  | [] => fstM_zero K r
  | a :: l => by
    show fstM K r ((tpR (tpR K 1) r).add (F a) (sum (toSemi (tpR (tpR K 1) r)) F l)) = (tpR K r).add _ _
    rw [fstM_add, fstM_sum F l]

theorem sndM_sum {A : Type} (F : A → TP (TP R 1) r) : ∀ l : List A,
    sndM K r (sum (toSemi (tpR (tpR K 1) r)) F l) = sum (toSemi (tpR K r)) (fun a => sndM K r (F a)) l
  | [] => sndM_zero K r
  | a :: l => by
    show sndM K r ((tpR (tpR K 1) r).add (F a) (sum (toSemi (tpR (tpR K 1) r)) F l)) = (tpR K r).add _ _
    rw [sndM_add, sndM_sum F l]

theorem fstM_pw (A : TP (TP R 1) r) : ∀ n, fstM K r (pw (tpR (tpR K 1) r) A n) = pw (tpR K r) (fstM K r A) n
  | 0 => fstM_one K r
  | n + 1 => by
    show fstM K r ((tpR (tpR K 1) r).mul (pw (tpR (tpR K 1) r) A n) A) = (tpR K r).mul _ _
    rw [fstM_mul, fstM_pw A n]

end Maps

end LibTPDual

#print axioms LibTPDual.fstM_mul
#print axioms LibTPDual.sndM_mul
#print axioms LibTPDual.fstM_X
#print axioms LibTPDual.sndM_X
#print axioms LibTPDual.fstM_sum
#print axioms LibTPDual.fstM_pw

#print axioms LibTPDual.dn_coeff
#print axioms LibTPDual.f0_add
#print axioms LibTPDual.f1_add
#print axioms LibTPDual.mul_dn
#print axioms LibTPDual.f0_mul
#print axioms LibTPDual.f1_mul
#print axioms LibTPDual.f0_zero
#print axioms LibTPDual.f1_zero
#print axioms LibTPDual.f0_dn
#print axioms LibTPDual.f1_dn
#print axioms LibTPDual.cv_f0
#print axioms LibTPDual.cv_f1
#print axioms LibTPDual.coeff_fstM
#print axioms LibTPDual.coeff_sndM
#print axioms LibTPDual.fstM_add
#print axioms LibTPDual.sndM_add
#print axioms LibTPDual.fstM_iota
#print axioms LibTPDual.sndM_iota
#print axioms LibTPDual.f0_one
#print axioms LibTPDual.f1_one
#print axioms LibTPDual.fstM_one
#print axioms LibTPDual.sndM_one
#print axioms LibTPDual.fstM_zero
#print axioms LibTPDual.sndM_zero
#print axioms LibTPDual.sndM_sum
