/-
  stmt/clay/RMAlg — T45C-b5: algebra of real 2 x 2 complex matrices (GaugeGrp.RM) up to equality of reals.
  Real sequences: sums, differences and products respect REq (eA, eS, eM; products need Cauchy factors) and keep
  Cauchy (cA, cS', cM).  For matrices with Cauchy entries (RCm): rmMul 2 respects rmEq (rmMul_congr), keeps Cauchy
  entries (rmMul_cauchy), and is associative entrywise (rmMul_assoc, an exact rational identity at every index);
  rmEq is an equivalence (rmEq_refl, rmEq_symm, rmEq_trans).  Lean 4 core only, no axioms.
-/
import stmt.clay.Normalize

namespace Open.YangMillsC.RMAlg

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.Normalize Open.YangMillsC.AngleR

/-! ## real sequences -/

theorem eA {s s' t t' : RS} (h1 : REq s s') (h2 : REq t t') :
    REq (fun n => ratR.add (s n) (t n)) (fun n => ratR.add (s' n) (t' n)) := eqv_add ratR ratPos ratOF h1 h2

theorem eN {s s' : RS} (h1 : REq s s') : REq (fun n => ratR.neg (s n)) (fun n => ratR.neg (s' n)) :=
  eqv_neg ratR ratPos h1

theorem eS {s s' t t' : RS} (h1 : REq s s') (h2 : REq t t') :
    REq (fun n => sub ratR (s n) (t n)) (fun n => sub ratR (s' n) (t' n)) := eA h1 (eN h2)

theorem eM {s s' t t' : RS} (hs : RCauchy s) (ht' : RCauchy t') (h1 : REq s s') (h2 : REq t t') :
    REq (fun n => ratR.mul (s n) (t n)) (fun n => ratR.mul (s' n) (t' n)) :=
  eqv_mul ratR ratPos ratOF h10 hs ht' h1 h2

theorem cA {s t : RS} (hs : RCauchy s) (ht : RCauchy t) : RCauchy (fun n => ratR.add (s n) (t n)) :=
  cauchy_add ratR ratPos ratOF hs ht

theorem cN {s : RS} (hs : RCauchy s) : RCauchy (fun n => ratR.neg (s n)) := cauchy_neg ratR ratPos hs

theorem cS' {s t : RS} (hs : RCauchy s) (ht : RCauchy t) : RCauchy (fun n => sub ratR (s n) (t n)) := cA hs (cN ht)

theorem cM {s t : RS} (hs : RCauchy s) (ht : RCauchy t) : RCauchy (fun n => ratR.mul (s n) (t n)) :=
  cauchy_mul ratR ratPos ratOF h10 hs ht

/-! ## matrices -/

/-- the four entries are Cauchy -/
def RCm (A : RM) : Prop := ∀ i j, i < 2 → j < 2 → RCauchy (A i j).1 ∧ RCauchy (A i j).2

theorem rmEq_refl (A : RM) : rmEq 2 A A := fun _ _ _ _ => ⟨eqv_refl ratR ratPos _, eqv_refl ratR ratPos _⟩

theorem rmEq_symm {A B : RM} (h : rmEq 2 A B) : rmEq 2 B A := fun i j hi hj =>
  ⟨eqv_symm ratR ratPos (h i j hi hj).1, eqv_symm ratR ratPos (h i j hi hj).2⟩

theorem rmEq_trans {A B C : RM} (h1 : rmEq 2 A B) (h2 : rmEq 2 B C) : rmEq 2 A C := fun i j hi hj =>
  ⟨eqv_trans ratR ratPos ratOF (h1 i j hi hj).1 (h2 i j hi hj).1,
   eqv_trans ratR ratPos ratOF (h1 i j hi hj).2 (h2 i j hi hj).2⟩

/-- the entries of a 2 x 2 product -/
theorem mul_re (A B : RM) (i j n : Nat) : (rmMul 2 A B i j).1 n =
    ratR.add (sub ratR (ratR.mul ((A i 0).1 n) ((B 0 j).1 n)) (ratR.mul ((A i 0).2 n) ((B 0 j).2 n)))
      (sub ratR (ratR.mul ((A i 1).1 n) ((B 1 j).1 n)) (ratR.mul ((A i 1).2 n) ((B 1 j).2 n))) := by
  show ratR.add (ratR.add ratR.zero
      (ratR.add (ratR.mul ((A i 0).1 n) ((B 0 j).1 n)) (ratR.neg (ratR.mul ((A i 0).2 n) ((B 0 j).2 n)))))
      (ratR.add (ratR.mul ((A i 1).1 n) ((B 1 j).1 n)) (ratR.neg (ratR.mul ((A i 1).2 n) ((B 1 j).2 n)))) = _
  unfold sub; lib_ring

theorem mul_im (A B : RM) (i j n : Nat) : (rmMul 2 A B i j).2 n =
    ratR.add (ratR.add (ratR.mul ((A i 0).1 n) ((B 0 j).2 n)) (ratR.mul ((A i 0).2 n) ((B 0 j).1 n)))
      (ratR.add (ratR.mul ((A i 1).1 n) ((B 1 j).2 n)) (ratR.mul ((A i 1).2 n) ((B 1 j).1 n))) := by
  show ratR.add (ratR.add ratR.zero
      (ratR.add (ratR.mul ((A i 0).1 n) ((B 0 j).2 n)) (ratR.mul ((A i 0).2 n) ((B 0 j).1 n))))
      (ratR.add (ratR.mul ((A i 1).1 n) ((B 1 j).2 n)) (ratR.mul ((A i 1).2 n) ((B 1 j).1 n))) = _
  lib_ring

/-- the canonical form of the real part of a product entry -/
def pre (A B : RM) (i j : Nat) : RS := fun n =>
  ratR.add (sub ratR (ratR.mul ((A i 0).1 n) ((B 0 j).1 n)) (ratR.mul ((A i 0).2 n) ((B 0 j).2 n)))
    (sub ratR (ratR.mul ((A i 1).1 n) ((B 1 j).1 n)) (ratR.mul ((A i 1).2 n) ((B 1 j).2 n)))

def pim (A B : RM) (i j : Nat) : RS := fun n =>
  ratR.add (ratR.add (ratR.mul ((A i 0).1 n) ((B 0 j).2 n)) (ratR.mul ((A i 0).2 n) ((B 0 j).1 n)))
    (ratR.add (ratR.mul ((A i 1).1 n) ((B 1 j).2 n)) (ratR.mul ((A i 1).2 n) ((B 1 j).1 n)))

theorem re_eq (A B : RM) (i j : Nat) : REq (rmMul 2 A B i j).1 (pre A B i j) := eqv_ev ⟨0, fun n _ => mul_re A B i j n⟩
theorem im_eq (A B : RM) (i j : Nat) : REq (rmMul 2 A B i j).2 (pim A B i j) := eqv_ev ⟨0, fun n _ => mul_im A B i j n⟩

theorem lt2_0 : 0 < 2 := Nat.succ_le_succ (Nat.zero_le 1)
theorem lt2_1 : 1 < 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0))

theorem pre_cauchy {A B : RM} (hA : RCm A) (hB : RCm B) {i j : Nat} (hi : i < 2) (hj : j < 2) :
    RCauchy (pre A B i j) :=
  cA (cS' (cM (hA i 0 hi lt2_0).1 (hB 0 j lt2_0 hj).1) (cM (hA i 0 hi lt2_0).2 (hB 0 j lt2_0 hj).2))
    (cS' (cM (hA i 1 hi lt2_1).1 (hB 1 j lt2_1 hj).1) (cM (hA i 1 hi lt2_1).2 (hB 1 j lt2_1 hj).2))

theorem pim_cauchy {A B : RM} (hA : RCm A) (hB : RCm B) {i j : Nat} (hi : i < 2) (hj : j < 2) :
    RCauchy (pim A B i j) :=
  cA (cA (cM (hA i 0 hi lt2_0).1 (hB 0 j lt2_0 hj).2) (cM (hA i 0 hi lt2_0).2 (hB 0 j lt2_0 hj).1))
    (cA (cM (hA i 1 hi lt2_1).1 (hB 1 j lt2_1 hj).2) (cM (hA i 1 hi lt2_1).2 (hB 1 j lt2_1 hj).1))

/-- **the product keeps Cauchy entries** -/
theorem rmMul_cauchy {A B : RM} (hA : RCm A) (hB : RCm B) : RCm (rmMul 2 A B) := fun i j hi hj =>
  ⟨cauchy_of_eqv (pre_cauchy hA hB hi hj) (re_eq A B i j), cauchy_of_eqv (pim_cauchy hA hB hi hj) (im_eq A B i j)⟩

/-- **the product respects equality of reals** -/
theorem rmMul_congr {A A' B B' : RM} (hA : RCm A) (hB' : RCm B') (eA' : rmEq 2 A A') (eB : rmEq 2 B B') :
    rmEq 2 (rmMul 2 A B) (rmMul 2 A' B') := fun i j hi hj => by
  have a0 := eA' i 0 hi lt2_0
  have a1 := eA' i 1 hi lt2_1
  have b0 := eB 0 j lt2_0 hj
  have b1 := eB 1 j lt2_1 hj
  have ca0 := hA i 0 hi lt2_0
  have ca1 := hA i 1 hi lt2_1
  have cb0 := hB' 0 j lt2_0 hj
  have cb1 := hB' 1 j lt2_1 hj
  refine ⟨eqv_trans ratR ratPos ratOF (re_eq A B i j) (eqv_trans ratR ratPos ratOF ?_ (eqv_symm ratR ratPos (re_eq A' B' i j))),
    eqv_trans ratR ratPos ratOF (im_eq A B i j) (eqv_trans ratR ratPos ratOF ?_ (eqv_symm ratR ratPos (im_eq A' B' i j)))⟩
  · exact eA (eS (eM ca0.1 cb0.1 a0.1 b0.1) (eM ca0.2 cb0.2 a0.2 b0.2)) (eS (eM ca1.1 cb1.1 a1.1 b1.1) (eM ca1.2 cb1.2 a1.2 b1.2))
  · exact eA (eA (eM ca0.1 cb0.2 a0.1 b0.2) (eM ca0.2 cb0.1 a0.2 b0.1)) (eA (eM ca1.1 cb1.2 a1.1 b1.2) (eM ca1.2 cb1.1 a1.2 b1.1))

/-- **associativity** (exact at every index) -/
theorem rmMul_assoc (A B C : RM) : rmEq 2 (rmMul 2 (rmMul 2 A B) C) (rmMul 2 A (rmMul 2 B C)) := fun i j _ _ =>
  ⟨eqv_ev ⟨0, fun n _ => by
      rw [mul_re (rmMul 2 A B) C, mul_re A (rmMul 2 B C)]
      rw [mul_re A B i 0, mul_re A B i 1, mul_im A B i 0, mul_im A B i 1, mul_re B C 0 j, mul_re B C 1 j,
        mul_im B C 0 j, mul_im B C 1 j]
      unfold sub; lib_ring⟩,
   eqv_ev ⟨0, fun n _ => by
      rw [mul_im (rmMul 2 A B) C, mul_im A (rmMul 2 B C)]
      rw [mul_re A B i 0, mul_re A B i 1, mul_im A B i 0, mul_im A B i 1, mul_re B C 0 j, mul_re B C 1 j,
        mul_im B C 0 j, mul_im B C 1 j]
      unfold sub; lib_ring⟩⟩

end Open.YangMillsC.RMAlg

#print axioms Open.YangMillsC.RMAlg.eA
#print axioms Open.YangMillsC.RMAlg.eN
#print axioms Open.YangMillsC.RMAlg.eS
#print axioms Open.YangMillsC.RMAlg.eM
#print axioms Open.YangMillsC.RMAlg.cA
#print axioms Open.YangMillsC.RMAlg.cN
#print axioms Open.YangMillsC.RMAlg.cS'
#print axioms Open.YangMillsC.RMAlg.cM
#print axioms Open.YangMillsC.RMAlg.rmEq_refl
#print axioms Open.YangMillsC.RMAlg.rmEq_symm
#print axioms Open.YangMillsC.RMAlg.rmEq_trans
#print axioms Open.YangMillsC.RMAlg.mul_re
#print axioms Open.YangMillsC.RMAlg.mul_im
#print axioms Open.YangMillsC.RMAlg.re_eq
#print axioms Open.YangMillsC.RMAlg.im_eq
#print axioms Open.YangMillsC.RMAlg.pre_cauchy
#print axioms Open.YangMillsC.RMAlg.pim_cauchy
#print axioms Open.YangMillsC.RMAlg.rmMul_cauchy
#print axioms Open.YangMillsC.RMAlg.rmMul_congr
#print axioms Open.YangMillsC.RMAlg.rmMul_assoc
