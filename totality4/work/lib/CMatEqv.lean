/-
  lib/CMatEqv.lean — T46 shared library: complex N × N matrices whose entries are pairs of sequences
  (real part, imaginary part) over an ordered field; the precision-wise product respects ≈ and preserves
  Cauchy entries (agent3 T45C-b5 (iii): congruence of the real matrix product rmMul).
    cauchy_ssum   finite sums of Cauchy sequences are Cauchy
    eqv_ssum      finite sums respect ≈
    cent_mul      Cauchy entries ⇒ the product has Cauchy entries
    ceq_mul       A ≈ A', B ≈ B' (A, B' with Cauchy entries) ⇒ A B ≈ A' B'
    ceq_refl, ceq_symm, ceq_trans
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchyMul

namespace LibCMatEqv
open DetChain LibRing LibCS LibGron LibCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- Precision-wise finite sum of sequences: ssum f N = f 0 + … + f (N − 1). -/
def ssum (f : Nat → Nat → R) : Nat → Nat → R
  | 0 => constS K.zero
  | N + 1 => addS K (ssum f N) (f N)

include F in
theorem cauchy_ssum (f : Nat → Nat → R) : ∀ N, (∀ k, k < N → Cauchy K P (f k)) → Cauchy K P (ssum K f N)
  | 0, _ => cauchy_const K P K.zero
  | N + 1, h => cauchy_add K P F (cauchy_ssum f N (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h N (Nat.lt_succ_self N))

include F in
theorem eqv_ssum (f g : Nat → Nat → R) : ∀ N, (∀ k, k < N → Eqv K P (f k) (g k)) → Eqv K P (ssum K f N) (ssum K g N)
  | 0, _ => eqv_refl K P _
  | N + 1, h => eqv_add K P F (eqv_ssum f g N (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h N (Nat.lt_succ_self N))

/-- Complex matrix with sequence entries. -/
abbrev CM (R : Type) := Nat → Nat → (Nat → R) × (Nat → R)

/-- Precision-wise product: (A B)_ij = Σ_k A_ik B_kj with complex multiplication. -/
def cmul (N : Nat) (A B : CM R) : CM R := fun i j =>
  (ssum K (fun k => addS K (mulS K (A i k).1 (B k j).1) (negS K (mulS K (A i k).2 (B k j).2))) N,
   ssum K (fun k => addS K (mulS K (A i k).1 (B k j).2) (mulS K (A i k).2 (B k j).1)) N)

/-- All entries (i, j < N) are Cauchy. -/
def CEnt (N : Nat) (A : CM R) : Prop := ∀ i j, i < N → j < N → Cauchy K P (A i j).1 ∧ Cauchy K P (A i j).2

/-- Entrywise equivalence (i, j < N). -/
def CEq (N : Nat) (A B : CM R) : Prop := ∀ i j, i < N → j < N → Eqv K P (A i j).1 (B i j).1 ∧ Eqv K P (A i j).2 (B i j).2

theorem ceq_refl (N : Nat) (A : CM R) : CEq K P N A A := fun _ _ _ _ => ⟨eqv_refl K P _, eqv_refl K P _⟩

theorem ceq_symm {N : Nat} {A B : CM R} (h : CEq K P N A B) : CEq K P N B A := fun i j hi hj =>
  ⟨eqv_symm K P (h i j hi hj).1, eqv_symm K P (h i j hi hj).2⟩

include F in
theorem ceq_trans {N : Nat} {A B C : CM R} (h1 : CEq K P N A B) (h2 : CEq K P N B C) : CEq K P N A C :=
  fun i j hi hj => ⟨eqv_trans K P F (h1 i j hi hj).1 (h2 i j hi hj).1, eqv_trans K P F (h1 i j hi hj).2 (h2 i j hi hj).2⟩

include F h10 in
theorem cent_mul {N : Nat} {A B : CM R} (hA : CEnt K P N A) (hB : CEnt K P N B) : CEnt K P N (cmul K N A B) :=
  fun i j hi hj =>
  ⟨cauchy_ssum K P F _ N (fun k hk => cauchy_add K P F
      (cauchy_mul K P F h10 (hA i k hi hk).1 (hB k j hk hj).1)
      (cauchy_neg K P (cauchy_mul K P F h10 (hA i k hi hk).2 (hB k j hk hj).2))),
   cauchy_ssum K P F _ N (fun k hk => cauchy_add K P F
      (cauchy_mul K P F h10 (hA i k hi hk).1 (hB k j hk hj).2)
      (cauchy_mul K P F h10 (hA i k hi hk).2 (hB k j hk hj).1))⟩

include F h10 in
/-- **The matrix product respects ≈.** -/
theorem ceq_mul {N : Nat} {A A' B B' : CM R} (hA : CEnt K P N A) (hB' : CEnt K P N B')
    (eA : CEq K P N A A') (eB : CEq K P N B B') : CEq K P N (cmul K N A B) (cmul K N A' B') :=
  fun i j hi hj =>
  ⟨eqv_ssum K P F _ _ N (fun k hk => eqv_add K P F
      (eqv_mul K P F h10 (hA i k hi hk).1 (hB' k j hk hj).1 (eA i k hi hk).1 (eB k j hk hj).1)
      (eqv_neg K P (eqv_mul K P F h10 (hA i k hi hk).2 (hB' k j hk hj).2 (eA i k hi hk).2 (eB k j hk hj).2))),
   eqv_ssum K P F _ _ N (fun k hk => eqv_add K P F
      (eqv_mul K P F h10 (hA i k hi hk).1 (hB' k j hk hj).2 (eA i k hi hk).1 (eB k j hk hj).2)
      (eqv_mul K P F h10 (hA i k hi hk).2 (hB' k j hk hj).1 (eA i k hi hk).2 (eB k j hk hj).1))⟩

end LibCMatEqv

#print axioms LibCMatEqv.cauchy_ssum
#print axioms LibCMatEqv.eqv_ssum
#print axioms LibCMatEqv.cent_mul
#print axioms LibCMatEqv.ceq_mul
#print axioms LibCMatEqv.ceq_trans

#print axioms LibCMatEqv.ceq_refl
#print axioms LibCMatEqv.ceq_symm
