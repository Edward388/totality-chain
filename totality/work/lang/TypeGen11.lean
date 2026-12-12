/-
  lang/TypeGen11 — T51 / G4 (b2), (E1b uniform) step (L4), general form: **a count parametrised by a unimodular
  Hermitian form Hi(2, b, C) (2C − N b = 1) is r₁ for every N or r_A for every N**.
  Given a count P N on box vectors and maps ψ (vectors → coordinates), φ (coordinates → vectors) with φ ψ = id on the
  support, ψ φ = id, and the support of P N the φ-image of {Hi(2, b, C) = N}, lang/HermFinal.final gives the basis
  change to N ⊕ N or to Hi(2, θ, 2), and lang/TypeCnt11.Mf the isometry with qA4 (as lang/TypeCnt11.type_count).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.TypeCnt11
import lib.IntRing

namespace TypeGen11

open DetChain YMChain FiniteRecChain BijCount
open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)
open TypeCnt11 (Mf Mi mf_mi mi_mf iso_A box12 box120)

/-- **composite count** through an isometry T : Q₂ → Hi(2, b, C). -/
theorem comp_gen (N B2 B' : Nat) (b : Int × Int) (C : Int) (P : P4 → Int) (ψ φ : P4 → P4)
    (h1 : ∀ x, P x ≠ ZZ.zero → φ (ψ x) = x ∧ Hi ((1 + 1 : Nat) : Int) b C (ψ x).1 (ψ x).2 = (N : Int) ∧ P x = 1)
    (h2 : ∀ u : P4, Hi ((1 + 1 : Nat) : Int) b C u.1 u.2 = (N : Int) → inB B2 (φ u) ∧ ψ (φ u) = u ∧ P (φ u) = 1)
    (T S : P4 → P4) (Q2 : P4 → Int) (hST : ∀ s, S (T s) = s) (hTS : ∀ v, T (S v) = v)
    (hQ : ∀ s, Hi ((1 + 1 : Nat) : Int) b C (T s).1 (T s).2 = Q2 s)
    (hB' : ∀ s, Q2 s = (N : Int) → inB B' s) :
    sumK ZZ P (box4 B2) = sumK ZZ (fun s => if Q2 s = (N : Int) then (1 : Int) else ZZ.zero) (box4 B') := by
  refine bij_count B2 B' P (fun s => if Q2 s = (N : Int) then (1 : Int) else ZZ.zero)
    (fun x => S (ψ x)) (fun s => φ (T s)) ?_ ?_
  · intro x hx
    obtain ⟨bk, hy, h1x⟩ := h1 x hx
    have hy2 : Q2 (S (ψ x)) = (N : Int) := by rw [← hQ, hTS]; exact hy
    refine ⟨hB' _ hy2, ?_, ?_⟩
    · show φ (T (S (ψ x))) = x
      rw [hTS]; exact bk
    · show (if Q2 (S (ψ x)) = (N : Int) then (1 : Int) else ZZ.zero) = P x
      rw [ite_pos' _ _ hy2, h1x]
  · intro s hs
    have hq0 : Q2 s = (N : Int) := by
      by_cases k : Q2 s = (N : Int)
      · exact k
      · exact absurd (show (if Q2 s = (N : Int) then (1 : Int) else ZZ.zero) = ZZ.zero by rw [ite_neg' _ _ k]) hs
    obtain ⟨hb, bk, hp⟩ := h2 (T s) ((hQ s).trans hq0)
    refine ⟨hb, ?_, ?_⟩
    · show S (ψ (φ (T s))) = s
      rw [bk, hST]
    · show P (φ (T s)) = (if Q2 s = (N : Int) then (1 : Int) else ZZ.zero)
      rw [hp, ite_pos' _ _ hq0]

/-- **the type of a parametrised count.** -/
theorem type_gen (b : Int × Int) (C : Nat) (hE : ((1 + 1 : Nat) : Int) * ((C : Nat) : Int) - en b = 1)
    (P : Nat → P4 → Int) (ψ φ : P4 → P4)
    (h1 : ∀ (N : Nat) x, P N x ≠ ZZ.zero → φ (ψ x) = x ∧ Hi ((1 + 1 : Nat) : Int) b ((C : Nat) : Int) (ψ x).1 (ψ x).2 = (N : Int)
      ∧ P N x = 1)
    (h2 : ∀ (N : Nat) (u : P4), Hi ((1 + 1 : Nat) : Int) b ((C : Nat) : Int) u.1 u.2 = (N : Int) → ψ (φ u) = u ∧ P N (φ u) = 1) :
    (∀ N B2 : Nat, (∀ u : P4, Hi ((1 + 1 : Nat) : Int) b ((C : Nat) : Int) u.1 u.2 = (N : Int) → inB B2 (φ u)) →
        sumK ZZ (P N) (box4 B2) = Iso11T2z.S1 N) ∨
    (∀ N B2 : Nat, (∀ u : P4, Hi ((1 + 1 : Nat) : Int) b ((C : Nat) : Int) u.1 u.2 = (N : Int) → inB B2 (φ u)) →
        sumK ZZ (P N) (box4 B2) = Iso11T2z.SA N) := by
  rcases HermFinal.final 1 C b hE with ⟨u1, u2, w1, w2, Bv, h⟩ | ⟨u1, u2, w1, w2, h⟩
  · have hdd := LatBij.hdd_of _ _ _ 1 Bv (en Bv + 1) hE
      (show 1 * (en Bv + 1) - en Bv = 1 by generalize en Bv = E; lib_int) u1 u2 w1 w2
      (fun x y => (h x y).trans (BasisDet.std1 Bv x y))
    have hQ : ∀ s : P4, Hi ((1 + 1 : Nat) : Int) b ((C : Nat) : Int)
        (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)).1 (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)).2 = Iso11T2f.qn s :=
      fun s => (h (add s.1 (HnfUnimod.neg (ml Bv s.2))) s.2).trans (by rw [LatBij.cancel1]; rfl)
    have hST : ∀ s, LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s))) = s := fun s => by
      rw [LatBij.st0 u1 u2 w1 w2 hdd, LatBij.sh_l]
    have hTS : ∀ v, LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv (LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 v))) = v := fun v => by
      rw [LatBij.sh_r, LatBij.ts0 u1 u2 w1 w2 hdd]
    exact Or.inl (fun N B2 hb => comp_gen N B2 (192 * N) b _ (P N) ψ φ (h1 N)
      (fun u hu => ⟨hb u hu, h2 N u hu⟩)
      (fun s => LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)) (fun v => LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 v))
      Iso11T2f.qn hST hTS hQ (box12 N))
  · have hdd := LatBij.hdd_of _ _ _ 2 (0, 1) 2 hE rfl u1 u2 w1 w2 h
    have hQ : ∀ s : P4, Hi ((1 + 1 : Nat) : Int) b ((C : Nat) : Int)
        (LatBij.T0 u1 u2 w1 w2 (Mi s)).1 (LatBij.T0 u1 u2 w1 w2 (Mi s)).2 = Iso11T2h.qA4 s :=
      fun s => (h (Mi s).1 (Mi s).2).trans ((iso_A (Mi s)).symm.trans (by rw [mf_mi]))
    have hST : ∀ s, Mf (LatBij.S0 u1 u2 w1 w2 (LatBij.T0 u1 u2 w1 w2 (Mi s))) = s := fun s => by
      rw [LatBij.st0 u1 u2 w1 w2 hdd, mf_mi]
    have hTS : ∀ v, LatBij.T0 u1 u2 w1 w2 (Mi (Mf (LatBij.S0 u1 u2 w1 w2 v))) = v := fun v => by
      rw [mi_mf, LatBij.ts0 u1 u2 w1 w2 hdd]
    exact Or.inr (fun N B2 hb => comp_gen N B2 (192 * N) b _ (P N) ψ φ (h1 N)
      (fun u hu => ⟨hb u hu, h2 N u hu⟩)
      (fun s => LatBij.T0 u1 u2 w1 w2 (Mi s)) (fun v => Mf (LatBij.S0 u1 u2 w1 w2 v))
      Iso11T2h.qA4 hST hTS hQ (box120 N))

end TypeGen11

#print axioms TypeGen11.comp_gen
#print axioms TypeGen11.type_gen
