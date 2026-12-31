/-
  lib/RSTrace.lean — T46 shared library, cycle 574 (G281, G283): traces of Sym^j ⊗ Sym^s (j ≤ s ≤ 4) and twists of RS traces.

  Any commutative ring, A any 2×2, χ = SU2Char.chi (tr A) (det A):
    tr_A_chi      tr A = χ₁
    tr_j_s        tr(Sym^jA ⊗ Sym^sA) = χ_jχ_s = Σ_{i≤j} d^{j−i} χ_{s−j+2i}   ((1,3), (1,4), (2,4), (3,3), (3,4), (4,4))
    mpow_smul     (cX)^k = c^k X^k   (entries)
    tr_twist_pow  tr(cX)^k = c^k tr X^k                     (G283: unramified twist of the RS trace)
  Lean 4 core only, no axioms.
-/
import lib.RSTwist2

namespace LibRSTrace
open DetChain LibRing LibSum LibSemi LibMat LibDet LibKron LibKronDetGen LibSym2 LibSym3 LibSym22 LibSU2Char

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

theorem tr_A_chi : trace (toSemi K) 2 A = chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 1 := by
  rw [LibGL2Inv.tr2]
  show _ = K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))
  lib_ring

/-- **tr(Sym^1A ⊗ Sym^3A) = χ_1χ_3 = Σ_(i≤1) d^(1−i) χ_(2+2i).** -/
theorem tr_1_3 : trace (toSemi K) (4 * 2) (fl 4 (kron K A (s3 K A))) = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 1 2 := by
  refine (LibSU2Trace.tr_kron_flat K 1 3 _ _).trans ?_
  rw [tr_A_chi K A, LibSU2Char.tr_s3_chi K A]
  exact (cg_char K _ _ 1).1 2

/-- **tr(Sym^1A ⊗ Sym^4A) = χ_1χ_4 = Σ_(i≤1) d^(1−i) χ_(3+2i).** -/
theorem tr_1_4 : trace (toSemi K) (5 * 2) (fl 5 (kron K A (S4 K A))) = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 1 3 := by
  refine (LibSU2Trace.tr_kron_flat K 1 4 _ _).trans ?_
  rw [tr_A_chi K A, LibSU2Char.tr_S4_chi K A]
  exact (cg_char K _ _ 1).1 3

/-- **tr(Sym^2A ⊗ Sym^4A) = χ_2χ_4 = Σ_(i≤2) d^(2−i) χ_(2+2i).** -/
theorem tr_2_4 : trace (toSemi K) (5 * 3) (fl 5 (kron K (s2 K A) (S4 K A))) = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2 2 := by
  refine (LibSU2Trace.tr_kron_flat K 2 4 _ _).trans ?_
  rw [LibSU2Char.tr_s2_chi K A, LibSU2Char.tr_S4_chi K A]
  exact (cg_char K _ _ 2).1 2

/-- **tr(Sym^3A ⊗ Sym^3A) = χ_3χ_3 = Σ_(i≤3) d^(3−i) χ_(0+2i).** -/
theorem tr_3_3 : trace (toSemi K) (4 * 4) (fl 4 (kron K (s3 K A) (s3 K A))) = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 3 0 := by
  refine (LibSU2Trace.tr_kron_flat K 3 3 _ _).trans ?_
  rw [LibSU2Char.tr_s3_chi K A]
  exact (cg_char K _ _ 3).1 0

/-- **tr(Sym^3A ⊗ Sym^4A) = χ_3χ_4 = Σ_(i≤3) d^(3−i) χ_(1+2i).** -/
theorem tr_3_4 : trace (toSemi K) (5 * 4) (fl 5 (kron K (s3 K A) (S4 K A))) = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 3 1 := by
  refine (LibSU2Trace.tr_kron_flat K 3 4 _ _).trans ?_
  rw [LibSU2Char.tr_s3_chi K A, LibSU2Char.tr_S4_chi K A]
  exact (cg_char K _ _ 3).1 1

/-- **tr(Sym^4A ⊗ Sym^4A) = χ_4χ_4 = Σ_(i≤4) d^(4−i) χ_(0+2i).** -/
theorem tr_4_4 : trace (toSemi K) (5 * 5) (fl 5 (kron K (S4 K A) (S4 K A))) = cgS K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 4 0 := by
  refine (LibSU2Trace.tr_kron_flat K 4 4 _ _).trans ?_
  rw [LibSU2Char.tr_S4_chi K A]
  exact (cg_char K _ _ 4).1 0

theorem mpow_smul (n : Nat) (c : R) (X : Nat → Nat → R) : ∀ k i j,
    mpow (toSemi K) n (fun a b => K.mul c (X a b)) k i j = K.mul (pw K c k) (mpow (toSemi K) n X k i j)
  | 0, i, j => by show idM K i j = K.mul K.one (idM K i j); generalize idM K i j = I; lib_ring
  | k + 1, i, j => by
    show sum (toSemi K) (fun l => K.mul (mpow (toSemi K) n (fun a b => K.mul c (X a b)) k i l) (K.mul c (X l j))) (rng n)
      = K.mul (K.mul (pw K c k) c) (sum (toSemi K) (fun l => K.mul (mpow (toSemi K) n X k i l) (X l j)) (rng n))
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    exact sum_ext (toSemi K) _ _ (fun l => by
      rw [mpow_smul n c X k i l]
      show K.mul (K.mul (pw K c k) (mpow (toSemi K) n X k i l)) (K.mul c (X l j)) = K.mul (K.mul (pw K c k) c) (K.mul (mpow (toSemi K) n X k i l) (X l j))
      generalize pw K c k = p; generalize mpow (toSemi K) n X k i l = q; lib_ring) _

/-- **tr(cX)^k = c^k tr X^k.** -/
theorem tr_twist_pow (n : Nat) (c : R) (X : Nat → Nat → R) (k : Nat) :
    trace (toSemi K) n (mpow (toSemi K) n (fun a b => K.mul c (X a b)) k) = K.mul (pw K c k) (trace (toSemi K) n (mpow (toSemi K) n X k)) := by
  show sum (toSemi K) (fun i => mpow (toSemi K) n (fun a b => K.mul c (X a b)) k i i) (rng n) = K.mul (pw K c k) (sum (toSemi K) (fun i => mpow (toSemi K) n X k i i) (rng n))
  refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
  exact sum_ext (toSemi K) _ _ (fun i => mpow_smul K n c X k i i) _

end LibRSTrace

#print axioms LibRSTrace.tr_A_chi
#print axioms LibRSTrace.tr_1_3
#print axioms LibRSTrace.tr_1_4
#print axioms LibRSTrace.tr_2_4
#print axioms LibRSTrace.tr_3_3
#print axioms LibRSTrace.tr_3_4
#print axioms LibRSTrace.tr_4_4
#print axioms LibRSTrace.tr_twist_pow

#print axioms LibRSTrace.mpow_smul
