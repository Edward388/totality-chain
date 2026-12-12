/-
  lang/TypeCnt11b — T51 / G4 (b2), (E1b uniform) step (L4), row 2: **every ideal I_c of the class A = (O², H₂)
  (Q(c) = p A) counts its vectors with H₂ = p N like Λ or like A, for all N at once**:
    either  Σ_{x ∈ box4 B} [x ∈ I_c ∧ H₂ x = p N] = r₁(N)  for every N,
    or      Σ_{x ∈ box4 B} [x ∈ I_c ∧ H₂ x = p N] = r_A(N) for every N.
  As lang/TypeCnt11: (u, v) ↦ (c u + p v, u) turns H₂/p on I_c into Hi(A, b′, 2p) (lang/Ideal11b.scaled2,
  unimodular by Ideal11b.unimod2), lang/HermFinal.final gives the basis change, lang/TypeCnt11.Mf the isometry with qA4.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.TypeCnt11
import lang.IdealCnt11b
import lib.IntRing

namespace TypeCnt11b

open DetChain YMChain FiniteRecChain BijCount
open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)
open TypeCnt11 (Mf Mi mf_mi mi_mf iso_A box12 box120)

/-- **the composite count**: from I_c (H₂ = p N) to any form Q₂ isometric to Hi(A, b′, 2p) by a bijection T. -/
theorem comp_count2 (e N B2 B' : Nat) (A : Int) (c : Int × Int) (hA : Ideal11b.Q c = ((e + 1 : Nat) : Int) * A)
    (T S : P4 → P4) (Q2 : P4 → Int) (hST : ∀ s, S (T s) = s) (hTS : ∀ v, T (S v) = v)
    (hQ : ∀ s, Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) (T s).1 (T s).2 = Q2 s)
    (hB' : ∀ s, Q2 s = (N : Int) → inB B' s)
    (h2 : ∀ x : P4, IdealCnt11b.h2 x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) :
    sumK ZZ (IdealCnt11b.P2 e N c) (box4 B2) = sumK ZZ (fun s => if Q2 s = (N : Int) then (1 : Int) else ZZ.zero) (box4 B') := by
  refine bij_count B2 B' (IdealCnt11b.P2 e N c) (fun s => if Q2 s = (N : Int) then (1 : Int) else ZZ.zero)
    (fun x => S (IdealCnt11.psi e c x)) (fun s => IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s)) ?_ ?_
  · intro x hx
    have hc : (ResP.rs e (IdealCnt11.dif c x).1 = 0 ∧ ResP.rs e (IdealCnt11.dif c x).2 = 0)
        ∧ IdealCnt11b.h2 x = ((e + 1 : Nat) : Int) * (N : Int) := by
      by_cases k : (ResP.rs e (IdealCnt11.dif c x).1 = 0 ∧ ResP.rs e (IdealCnt11.dif c x).2 = 0)
          ∧ IdealCnt11b.h2 x = ((e + 1 : Nat) : Int) * (N : Int)
      · exact k
      · exact absurd (by unfold IdealCnt11b.P2; rw [ite_neg' _ _ k]; rfl) hx
    obtain ⟨⟨d1, d2⟩, hq⟩ := hc
    have back := IdealCnt11.phi_psi e c x d1 d2
    have hy : Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) (IdealCnt11.psi e c x).1 (IdealCnt11.psi e c x).2 = (N : Int) := by
      apply ScaleCnt11.cancel e
      rw [← IdealCnt11b.h2_phi e A c hA (IdealCnt11.psi e c x), back, hq]
    have hy2 : Q2 (S (IdealCnt11.psi e c x)) = (N : Int) := by
      rw [← hQ, hTS]; exact hy
    refine ⟨hB' _ hy2, ?_, ?_⟩
    · show IdealCnt11.phi ((e + 1 : Nat) : Int) c (T (S (IdealCnt11.psi e c x))) = x
      rw [hTS]; exact back
    · show (if Q2 (S (IdealCnt11.psi e c x)) = (N : Int) then (1 : Int) else ZZ.zero) = IdealCnt11b.P2 e N c x
      unfold IdealCnt11b.P2
      rw [ite_pos' _ _ hy2, ite_pos' _ _ ⟨⟨d1, d2⟩, hq⟩]
  · intro s hs
    have hq0 : Q2 s = (N : Int) := by
      by_cases k : Q2 s = (N : Int)
      · exact k
      · exact absurd (show (if Q2 s = (N : Int) then (1 : Int) else ZZ.zero) = ZZ.zero by rw [ite_neg' _ _ k]) hs
    have hq : Hi A (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int)) (T s).1 (T s).2 = (N : Int) := (hQ s).trans hq0
    have hq2 : IdealCnt11b.h2 (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s)) = ((e + 1 : Nat) : Int) * (N : Int) := by
      rw [IdealCnt11b.h2_phi e A c hA, hq]
    have hd : ResP.rs e (IdealCnt11.dif c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))).1 = 0
        ∧ ResP.rs e (IdealCnt11.dif c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))).2 = 0 := by
      rw [IdealCnt11.dif_phi]
      exact ⟨ScaleCnt11.rs_mul e _, ScaleCnt11.rs_mul e _⟩
    refine ⟨h2 _ hq2, ?_, ?_⟩
    · show S (IdealCnt11.psi e c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))) = s
      rw [IdealCnt11.psi_phi, hST]
    · show IdealCnt11b.P2 e N c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))
          = (if Q2 s = (N : Int) then (1 : Int) else ZZ.zero)
      unfold IdealCnt11b.P2
      rw [ite_pos' _ _ ⟨hd, hq2⟩, ite_pos' _ _ hq0]

/-- 2e + 2 = 2 (e + 1) as integers. -/
theorem two_p (e : Nat) : ((2 * e + 1 + 1 : Nat) : Int) = 2 * ((e + 1 : Nat) : Int) :=
  (congrArg Int.ofNat (show 2 * e + 1 + 1 = 2 * (e + 1) by lib_nat)).trans rfl

/-- N b′ + 1 = 2p A from Q(c) = p A. -/
theorem nb_one (e : Nat) (A : Int) (c : Int × Int) (hA : Ideal11b.Q c = ((e + 1 : Nat) : Int) * A) :
    en (Ideal11b.bp c) + 1 = ((2 * e + 1 + 1 : Nat) : Int) * A := by
  have hu := Ideal11b.unimod2 ((e + 1 : Nat) : Int) A c hA
  rw [two_p]
  generalize en (Ideal11b.bp c) = E at hu ⊢
  generalize ((e + 1 : Nat) : Int) = q at hu ⊢
  calc E + 1 = E + (A * (2 * q) - E) := by rw [hu]
    _ = 2 * q * A := by lib_int

/-- **the type of the A-ideal I_c (L4, row 2)**: its counts are r₁ for every N, or r_A for every N. -/
theorem type_count2 (e : Nat) (A : Int) (c : Int × Int) (hA : Ideal11b.Q c = ((e + 1 : Nat) : Int) * A) :
    (∀ N B2 : Nat, (∀ x : P4, IdealCnt11b.h2 x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) →
        sumK ZZ (IdealCnt11b.P2 e N c) (box4 B2) = Iso11T2z.S1 N) ∨
    (∀ N B2 : Nat, (∀ x : P4, IdealCnt11b.h2 x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) →
        sumK ZZ (IdealCnt11b.P2 e N c) (box4 B2) = Iso11T2z.SA N) := by
  obtain ⟨a0, hA0⟩ := HnfClass.pos_t (2 * e + 1) A (Ideal11b.bp c) (nb_one e A c hA)
  subst hA0
  have hE : ((a0 + 1 : Nat) : Int) * ((2 * e + 1 + 1 : Nat) : Int) - en (Ideal11b.bp c) = 1 := by
    rw [two_p]; exact Ideal11b.unimod2 ((e + 1 : Nat) : Int) _ c hA
  rcases HermFinal.final a0 (2 * e + 1 + 1) (Ideal11b.bp c) hE with ⟨u1, u2, w1, w2, Bv, h⟩ | ⟨u1, u2, w1, w2, h⟩
  · have hdd := LatBij.hdd_of _ _ _ 1 Bv (en Bv + 1) hE
      (show 1 * (en Bv + 1) - en Bv = 1 by generalize en Bv = E; lib_int) u1 u2 w1 w2
      (fun x y => (h x y).trans (BasisDet.std1 Bv x y))
    have hQ : ∀ s : P4, Hi ((a0 + 1 : Nat) : Int) (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int))
        (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)).1 (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)).2 = Iso11T2f.qn s := by
      rw [← two_p]
      exact fun s => (h (add s.1 (HnfUnimod.neg (ml Bv s.2))) s.2).trans (by rw [LatBij.cancel1]; rfl)
    have hST : ∀ s, LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s))) = s := fun s => by
      rw [LatBij.st0 u1 u2 w1 w2 hdd, LatBij.sh_l]
    have hTS : ∀ v, LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv (LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 v))) = v := fun v => by
      rw [LatBij.sh_r, LatBij.ts0 u1 u2 w1 w2 hdd]
    exact Or.inl (fun N B2 h2 => comp_count2 e N B2 (192 * N) _ c hA
      (fun s => LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)) (fun v => LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 v))
      Iso11T2f.qn hST hTS hQ (box12 N) h2)
  · have hdd := LatBij.hdd_of _ _ _ 2 (0, 1) 2 hE rfl u1 u2 w1 w2 h
    have hQ : ∀ s : P4, Hi ((a0 + 1 : Nat) : Int) (Ideal11b.bp c) (2 * ((e + 1 : Nat) : Int))
        (LatBij.T0 u1 u2 w1 w2 (Mi s)).1 (LatBij.T0 u1 u2 w1 w2 (Mi s)).2 = Iso11T2h.qA4 s := by
      rw [← two_p]
      exact fun s => (h (Mi s).1 (Mi s).2).trans ((iso_A (Mi s)).symm.trans (by rw [mf_mi]))
    have hST : ∀ s, Mf (LatBij.S0 u1 u2 w1 w2 (LatBij.T0 u1 u2 w1 w2 (Mi s))) = s := fun s => by
      rw [LatBij.st0 u1 u2 w1 w2 hdd, mf_mi]
    have hTS : ∀ v, LatBij.T0 u1 u2 w1 w2 (Mi (Mf (LatBij.S0 u1 u2 w1 w2 v))) = v := fun v => by
      rw [mi_mf, LatBij.ts0 u1 u2 w1 w2 hdd]
    exact Or.inr (fun N B2 h2 => comp_count2 e N B2 (192 * N) _ c hA
      (fun s => LatBij.T0 u1 u2 w1 w2 (Mi s)) (fun v => Mf (LatBij.S0 u1 u2 w1 w2 v))
      Iso11T2h.qA4 hST hTS hQ (box120 N) h2)

end TypeCnt11b

#print axioms TypeCnt11b.comp_count2
#print axioms TypeCnt11b.two_p
#print axioms TypeCnt11b.nb_one
#print axioms TypeCnt11b.type_count2
