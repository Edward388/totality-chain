/-
  lang/IdealCnt11b — T51 / G4 (b2), (E1b uniform) step (L4), row 2: **the vectors of the ideal I_c of the class A
  (O² with H₂ = Hi(2, θ, 2)) with H₂ = p N are counted by the Hermitian form Hi(A, b′, 2p)**.  For an integer c with
  Q(c) = p A (p = e + 1),
    Σ_{x ∈ box4 B₂} [α ≡ c β (mod p) ∧ H₂(α, β) = p N] = Σ_{y ∈ box4 B₁} [Hi(A, b′, 2p)(y) = N],
  with the same maps as lang/IdealCnt11 (lang/Ideal11b.scaled2, BijCount.bij_count); box bounds are hypotheses.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Ideal11
import lang.IdealCnt11
import lang.Ideal11b
import lib.IntRing

namespace IdealCnt11b

open FTAChain DetChain YMChain FiniteRecChain BijCount
open ScaleCnt11 (cancel rs_mul)
open IdealCnt11 (dif phi psi dif_phi phi_psi psi_phi)
open Euc11 (en)
open HermRed (ml cj tr)
open HermChange (Hi add)

local notation "Z" => LibInt.intR

def h2 (x : P4) : Int := Hi 2 (0, 1) 2 x.1 x.2

def P2 (e N : Nat) (c : Int × Int) (x : P4) : Int :=
  if (ResP.rs e (dif c x).1 = 0 ∧ ResP.rs e (dif c x).2 = 0) ∧ h2 x = ((e + 1 : Nat) : Int) * (N : Int) then 1 else 0

def Q2 (e N : Nat) (A : Int) (c : Int × Int) (y : P4) : Int :=
  if Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) y.1 y.2 = (N : Int) then 1 else 0

theorem h2_phi (e : Nat) (A : Int) (c : Int × Int) (hA : Ideal11b.Q c = ((e + 1 : Nat) : Int) * A) (y : P4) :
    h2 (phi ((e + 1 : Nat) : Int) c y) = ((e + 1 : Nat) : Int) * Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) y.1 y.2 :=
  Ideal11b.scaled2 _ A c hA y.1 y.2

/-- **the ideal count.** -/
theorem ideal_count2 (e N B1 B2 : Nat) (A : Int) (c : Int × Int) (hA : Ideal11b.Q c = ((e + 1 : Nat) : Int) * A)
    (h1 : ∀ y : P4, Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) y.1 y.2 = (N : Int) → inB B1 y)
    (hb : ∀ x : P4, h2 x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) :
    sumK Z (P2 e N c) (box4 B2) = sumK Z (Q2 e N A c) (box4 B1) := by
  refine bij_count B2 B1 (P2 e N c) (Q2 e N A c) (psi e c) (phi ((e + 1 : Nat) : Int) c) ?_ ?_
  · intro x hx
    have hc : (ResP.rs e (dif c x).1 = 0 ∧ ResP.rs e (dif c x).2 = 0) ∧ h2 x = ((e + 1 : Nat) : Int) * (N : Int) := by
      by_cases k : (ResP.rs e (dif c x).1 = 0 ∧ ResP.rs e (dif c x).2 = 0) ∧ h2 x = ((e + 1 : Nat) : Int) * (N : Int)
      · exact k
      · exact absurd (by unfold P2; rw [ite_neg' _ _ k]; rfl) hx
    obtain ⟨⟨d1, d2⟩, hq⟩ := hc
    have back := phi_psi e c x d1 d2
    have hy : Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) (psi e c x).1 (psi e c x).2 = (N : Int) := by
      apply cancel e
      rw [← h2_phi e A c hA (psi e c x), back, hq]
    refine ⟨h1 _ hy, back, ?_⟩
    unfold P2 Q2
    rw [ite_pos' _ _ hy, ite_pos' _ _ ⟨⟨d1, d2⟩, hq⟩]
  · intro y hy
    have hq : Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) y.1 y.2 = (N : Int) := by
      by_cases k : Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) y.1 y.2 = (N : Int)
      · exact k
      · exact absurd (by unfold Q2; rw [ite_neg' _ _ k]; rfl) hy
    have hq2 : h2 (phi ((e + 1 : Nat) : Int) c y) = ((e + 1 : Nat) : Int) * (N : Int) := by
      rw [h2_phi e A c hA, hq]
    have hd : ResP.rs e (dif c (phi ((e + 1 : Nat) : Int) c y)).1 = 0 ∧ ResP.rs e (dif c (phi ((e + 1 : Nat) : Int) c y)).2 = 0 := by
      rw [dif_phi]
      exact ⟨rs_mul e _, rs_mul e _⟩
    refine ⟨hb _ hq2, psi_phi e c y, ?_⟩
    unfold P2 Q2
    rw [ite_pos' _ _ ⟨hd, hq2⟩, ite_pos' _ _ hq]

end IdealCnt11b

#print axioms IdealCnt11b.h2
#print axioms IdealCnt11b.P2
#print axioms IdealCnt11b.Q2
#print axioms IdealCnt11b.h2_phi
#print axioms IdealCnt11b.ideal_count2
