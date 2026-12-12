/-
  lib/HeckeAct.lean — T46 shared library: right multiplication by SL_2(ℤ) permutes the Hecke representatives
  U(A, B, D) = [[A, B], [0, D]] (A D = n, 0 ≤ B < D) of lib/HeckeRep, lib/HeckeUniq.
    det_U          det U(A, B, D) = A D
    mul_adj_one    det P = 1 ⇒ P adj P = I
    hecke_move     U γ = γ' U' for some γ' ∈ Gen and some representative U'      (det γ = 1)
    hecke_move_inj U1 γ = γ1 U', U2 γ = γ2 U' (γ, γ1, γ2 of det 1) ⇒ U1 = U2 as triples
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeUniq
import lib.Gamma0Coset

namespace LibHeckeAct
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSL2ZInv LibHeckeRep LibHeckeUniq

def U (A B D : Nat) : M2 Int := ⟨(A : Int), (B : Int), Z.zero, (D : Int)⟩

theorem det_U (A B D : Nat) : det2 Z (U A B D) = ((A * D : Nat) : Int) := by
  rw [Int.natCast_mul]
  show Z.add (Z.mul (A : Int) (D : Int)) (Z.neg (Z.mul (B : Int) Z.zero)) = Z.mul (A : Int) (D : Int)
  lib_ring

theorem mul_adj_one (P : M2 Int) (h : det2 Z P = Z.one) : mmul Z P (adj2 Z P) = id2 Z := by
  rw [mul_adj, h]; rfl

/-- **SL_2(ℤ) moves Hecke representatives**: U γ = γ' U'. -/
theorem hecke_move (n A B D : Nat) (hAD : A * D = n + 1) (γ : M2 Int) (hγ : det2 Z γ = Z.one) :
    ∃ γ' : M2 Int, Gen γ' ∧ ∃ A' B' D' : Nat, A' * D' = n + 1 ∧ B' < D' ∧
      mmul Z (U A B D) γ = mmul Z γ' (U A' B' D') := by
  have hdet : det2 Z (mmul Z (U A B D) γ) = ((n + 1 : Nat) : Int) := by
    rw [det_mul, hγ, det_U, hAD]; lib_ring
  obtain ⟨g, hg, A', B', D', e, hA'D', hB'⟩ := hecke_rep _ n hdet
  refine ⟨adj2 Z g, gen_adj hg, A', B', D', hA'D', hB', ?_⟩
  show _ = mmul Z (adj2 Z g) (U A' B' D')
  have e' : mmul Z g (mmul Z (U A B D) γ) = U A' B' D' := e
  rw [← e', ← mmul_assoc, LibGamma0Coset.adj_mul_self Z g (gen_det hg), id_mul]

/-- **The move is injective**: two representatives sent to the same U' agree. -/
theorem hecke_move_inj (n A1 B1 D1 A2 B2 D2 : Nat) (_h1 : A1 * D1 = n + 1) (hB1 : B1 < D1)
    (h2 : A2 * D2 = n + 1) (hB2 : B2 < D2) (γ γ1 γ2 U' : M2 Int)
    (hγ : det2 Z γ = Z.one) (hγ1 : det2 Z γ1 = Z.one) (hγ2 : det2 Z γ2 = Z.one)
    (e1 : mmul Z (U A1 B1 D1) γ = mmul Z γ1 U') (e2 : mmul Z (U A2 B2 D2) γ = mmul Z γ2 U') :
    A1 = A2 ∧ B1 = B2 ∧ D1 = D2 := by
  have back : ∀ V : M2 Int, mmul Z (mmul Z V γ) (adj2 Z γ) = V := fun V => by
    rw [mmul_assoc, mul_adj_one γ hγ]
    cases V with
    | mk a b c d => apply m2_ext <;> (simp only [mmul, id2]; lib_ring)
  have hU1 : U A1 B1 D1 = mmul Z (mmul Z γ1 (adj2 Z γ2)) (U A2 B2 D2) := by
    rw [← back (U A1 B1 D1), ← back (U A2 B2 D2), e1, e2, mmul_assoc Z γ1 (adj2 Z γ2), mmul_assoc Z γ2 U',
      ← mmul_assoc Z (adj2 Z γ2) γ2, LibGamma0Coset.adj_mul_self Z γ2 hγ2, id_mul, mmul_assoc Z γ1 U']
  have hA2 : 0 < A2 := by
    cases A2 with
    | zero => exact Nat.noConfusion ((Nat.zero_mul D2).symm.trans h2)
    | succ a => exact Nat.succ_le_succ (Nat.zero_le a)
  have hdet : det2 Z (mmul Z γ1 (adj2 Z γ2)) = Z.one := by
    rw [det_mul, LibGamma0.det_adj, hγ1, hγ2]; lib_ring
  obtain ⟨eA, eB, eD⟩ := hecke_unique _ hdet A2 B2 D2 A1 B1 D1 hA2 hB2 hB1 hU1.symm
  exact ⟨eA.symm, eB.symm, eD.symm⟩

end LibHeckeAct

#print axioms LibHeckeAct.det_U
#print axioms LibHeckeAct.mul_adj_one
#print axioms LibHeckeAct.hecke_move
#print axioms LibHeckeAct.hecke_move_inj
