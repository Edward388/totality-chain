/-
  lang/TypeCnt11 — T51 / G4 (b2), (E1b uniform) step (L4), row 1: **every ideal I_c of Λ = O² (N c + 1 = p A) counts its
  vectors of norm p N like Λ or like A, for all N at once**:
    either  Σ_{x ∈ box4 B} [x ∈ I_c ∧ N x = p N] = r₁(N)  for every N,
    or      Σ_{x ∈ box4 B} [x ∈ I_c ∧ N x = p N] = r_A(N) for every N,
  (r₁ = Iso11T2z.S1, r_A = Iso11T2z.SA; B any box containing the vectors of norm p N).  The map (u, v) ↦ (c u + p v, u)
  of lang/IdealCnt11 turns H₁/p on I_c into Hi(A, c̄, p) (unimodular), which lang/HermFinal.final puts in the form
  N(x + B y) + N(y) or Hi(2, θ, 2) by a basis change T₀ of determinant ±1 (lang/LatBij); the shear (lang/LatBij.Sh)
  and the isometry Mf : Hi(2, θ, 2) ≅ qA4 below finish.  One bijection (lang/BijCount.bij_count) from the I_c side to
  the standard side, so no box is needed for Hi(A, c̄, p).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.IdealCnt11
import lang.LatBij
import lang.Iso11T2z
import lib.IntRing

namespace TypeCnt11

open DetChain YMChain FiniteRecChain BijCount
open Euc11 (en)
open HermRed (ml cj)
open HermChange (Hi add)

/-- the isometry (s₀, s₁, s₂, s₃) ↦ (s₃ − s₀, s₃, −s₁ − s₂ − s₃, −s₁) from Hi(2, θ, 2) to qA4. -/
def Mf (u : P4) : P4 := ((-u.1.1 + u.2.2, u.2.2), (-u.1.2 - u.2.1 - u.2.2, -u.1.2))

/-- its inverse. -/
def Mi (w : P4) : P4 := ((w.1.2 - w.1.1, -w.2.2), (-w.2.1 + w.2.2 - w.1.2, w.1.2))

theorem mf_mi (w : P4) : Mf (Mi w) = w := by
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4⟩⟩ := w
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · show -(w2 - w1) + w2 = w1; lib_int
  · rfl
  · show -(-w4) - (-w3 + w4 - w2) - w2 = w3; lib_int
  · show -(-w4) = w4; lib_int

theorem mi_mf (u : P4) : Mi (Mf u) = u := by
  obtain ⟨⟨s0, s1⟩, ⟨s2, s3⟩⟩ := u
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · show s3 - (-s0 + s3) = s0; lib_int
  · show -(-s1) = s1; lib_int
  · show -(-s1 - s2 - s3) + -s1 - s3 = s2; lib_int
  · rfl

/-- **Mf is an isometry: qA4 (Mf u) = Hi(2, θ, 2)(u).** -/
theorem iso_A (u : P4) : Iso11T2h.qA4 (Mf u) = Hi 2 (0, 1) 2 u.1 u.2 := by
  obtain ⟨⟨s0, s1⟩, ⟨s2, s3⟩⟩ := u
  show 2 * ((-s0 + s3) * (-s0 + s3) + s3 * s3 + (-s1 - s2 - s3) * (-s1 - s2 - s3) + (-s1) * (-s1))
      + 2 * ((-s0 + s3) * s3) + (-s0 + s3) * (-s1 - s2 - s3) + (-s0 + s3) * (-s1) + s3 * (-s1 - s2 - s3)
      + 2 * ((-s1 - s2 - s3) * (-s1))
    = 2 * (s0 * s0 + s0 * s1 + 3 * (s1 * s1))
      + (2 * ((s0 + s1) * (0 * s2 - 3 * (1 * s3)) - 3 * ((-s1) * (0 * s3 + 1 * s2 + 1 * s3)))
        + ((s0 + s1) * (0 * s3 + 1 * s2 + 1 * s3) + (-s1) * (0 * s2 - 3 * (1 * s3)) + (-s1) * (0 * s3 + 1 * s2 + 1 * s3)))
      + 2 * (s2 * s2 + s2 * s3 + 3 * (s3 * s3))
  lib_int

/-- **the composite count**: from I_c (norm p N) to any form Q₂ isometric to Hi(A, c̄, p) by a bijection T. -/
theorem comp_count (e N B2 B' : Nat) (A : Int) (c : Int × Int) (hA : en c + 1 = ((e + 1 : Nat) : Int) * A)
    (T S : P4 → P4) (Q2 : P4 → Int) (hST : ∀ s, S (T s) = s) (hTS : ∀ v, T (S v) = v)
    (hQ : ∀ s, Hi A (cj c) ((e + 1 : Nat) : Int) (T s).1 (T s).2 = Q2 s)
    (hB' : ∀ s, Q2 s = (N : Int) → inB B' s)
    (h2 : ∀ x : P4, ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) :
    sumK ZZ (IdealCnt11.P e N c) (box4 B2) = sumK ZZ (fun s => if Q2 s = (N : Int) then (1 : Int) else ZZ.zero) (box4 B') := by
  refine bij_count B2 B' (IdealCnt11.P e N c) (fun s => if Q2 s = (N : Int) then (1 : Int) else ZZ.zero)
    (fun x => S (IdealCnt11.psi e c x)) (fun s => IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s)) ?_ ?_
  · intro x hx
    have hc : (ResP.rs e (IdealCnt11.dif c x).1 = 0 ∧ ResP.rs e (IdealCnt11.dif c x).2 = 0)
        ∧ ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int) := by
      by_cases k : (ResP.rs e (IdealCnt11.dif c x).1 = 0 ∧ ResP.rs e (IdealCnt11.dif c x).2 = 0)
          ∧ ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int)
      · exact k
      · exact absurd (by unfold IdealCnt11.P; rw [ite_neg' _ _ k]; rfl) hx
    obtain ⟨⟨d1, d2⟩, hq⟩ := hc
    have back := IdealCnt11.phi_psi e c x d1 d2
    have hy : Hi A (cj c) ((e + 1 : Nat) : Int) (IdealCnt11.psi e c x).1 (IdealCnt11.psi e c x).2 = (N : Int) := by
      apply ScaleCnt11.cancel e
      rw [← IdealCnt11.qn_phi e A c hA (IdealCnt11.psi e c x), back, hq]
    have hy2 : Q2 (S (IdealCnt11.psi e c x)) = (N : Int) := by
      rw [← hQ, hTS]; exact hy
    refine ⟨hB' _ hy2, ?_, ?_⟩
    · show IdealCnt11.phi ((e + 1 : Nat) : Int) c (T (S (IdealCnt11.psi e c x))) = x
      rw [hTS]; exact back
    · show (if Q2 (S (IdealCnt11.psi e c x)) = (N : Int) then (1 : Int) else ZZ.zero) = IdealCnt11.P e N c x
      unfold IdealCnt11.P
      rw [ite_pos' _ _ hy2, ite_pos' _ _ ⟨⟨d1, d2⟩, hq⟩]
  · intro s hs
    have hq0 : Q2 s = (N : Int) := by
      by_cases k : Q2 s = (N : Int)
      · exact k
      · exact absurd (show (if Q2 s = (N : Int) then (1 : Int) else ZZ.zero) = ZZ.zero by rw [ite_neg' _ _ k]) hs
    have hq : Hi A (cj c) ((e + 1 : Nat) : Int) (T s).1 (T s).2 = (N : Int) := (hQ s).trans hq0
    have hq2 : ScaleCnt11.qn (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s)) = ((e + 1 : Nat) : Int) * (N : Int) := by
      rw [IdealCnt11.qn_phi e A c hA, hq]
    have hd : ResP.rs e (IdealCnt11.dif c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))).1 = 0
        ∧ ResP.rs e (IdealCnt11.dif c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))).2 = 0 := by
      rw [IdealCnt11.dif_phi]
      exact ⟨ScaleCnt11.rs_mul e _, ScaleCnt11.rs_mul e _⟩
    refine ⟨h2 _ hq2, ?_, ?_⟩
    · show S (IdealCnt11.psi e c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))) = s
      rw [IdealCnt11.psi_phi, hST]
    · show IdealCnt11.P e N c (IdealCnt11.phi ((e + 1 : Nat) : Int) c (T s))
          = (if Q2 s = (N : Int) then (1 : Int) else ZZ.zero)
      unfold IdealCnt11.P
      rw [ite_pos' _ _ ⟨hd, hq2⟩, ite_pos' _ _ hq0]

/-- (a₀ + 1) p − N c̄ = 1 from N c + 1 = p (a₀ + 1). -/
theorem unimod (e a0 : Nat) (c : Int × Int) (hA : en c + 1 = ((e + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int)) :
    ((a0 + 1 : Nat) : Int) * ((e + 1 : Nat) : Int) - en (cj c) = 1 := by
  rw [Ideal11.en_cj]
  generalize en c = E at hA ⊢
  generalize ((e + 1 : Nat) : Int) = q at hA ⊢
  generalize ((a0 + 1 : Nat) : Int) = a at hA ⊢
  calc a * q - E = q * a - E := by lib_int
    _ = (E + 1) - E := by rw [← hA]
    _ = 1 := by lib_int

theorem box12 (N : Nat) (s : P4) (h : Iso11T2f.qn s = (N : Int)) : inB (192 * N) s :=
  Iso11T2z.inB_mono (12 * N) (192 * N) s (Iso11T2z.qn_inB N s h) (Iso11T2z.le_mul 12 192 N (Iso11T2z.cle _ _ rfl))

theorem box120 (N : Nat) (s : P4) (h : Iso11T2h.qA4 s = (N : Int)) : inB (192 * N) s :=
  Iso11T2z.inB_mono (120 * N) (192 * N) s (Iso11T2z.qA_inB N s h) (Iso11T2z.le_mul 120 192 N (Iso11T2z.cle _ _ rfl))

/-- **the type of I_c (L4)**: its counts are r₁ for every N, or r_A for every N. -/
theorem type_count (e : Nat) (A : Int) (c : Int × Int) (hA : en c + 1 = ((e + 1 : Nat) : Int) * A) :
    (∀ N B2 : Nat, (∀ x : P4, ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) →
        sumK ZZ (IdealCnt11.P e N c) (box4 B2) = Iso11T2z.S1 N) ∨
    (∀ N B2 : Nat, (∀ x : P4, ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) →
        sumK ZZ (IdealCnt11.P e N c) (box4 B2) = Iso11T2z.SA N) := by
  obtain ⟨a0, hA0⟩ := HnfClass.pos_t e A c hA
  subst hA0
  have hE := unimod e a0 c hA
  rcases HermFinal.final a0 (e + 1) (cj c) hE with ⟨u1, u2, w1, w2, Bv, h⟩ | ⟨u1, u2, w1, w2, h⟩
  · have hdd := LatBij.hdd_of _ _ _ 1 Bv (en Bv + 1) hE
      (show 1 * (en Bv + 1) - en Bv = 1 by generalize en Bv = E; lib_int) u1 u2 w1 w2
      (fun x y => (h x y).trans (BasisDet.std1 Bv x y))
    have hQ : ∀ s : P4, Hi ((a0 + 1 : Nat) : Int) (cj c) ((e + 1 : Nat) : Int)
        (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)).1 (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)).2 = Iso11T2f.qn s :=
      fun s => (h (add s.1 (HnfUnimod.neg (ml Bv s.2))) s.2).trans (by rw [LatBij.cancel1]; rfl)
    have hST : ∀ s, LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 (LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s))) = s := fun s => by
      rw [LatBij.st0 u1 u2 w1 w2 hdd, LatBij.sh_l]
    have hTS : ∀ v, LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv (LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 v))) = v := fun v => by
      rw [LatBij.sh_r, LatBij.ts0 u1 u2 w1 w2 hdd]
    exact Or.inl (fun N B2 h2 => comp_count e N B2 (192 * N) _ c hA
      (fun s => LatBij.T0 u1 u2 w1 w2 (LatBij.Sh Bv s)) (fun v => LatBij.Sh' Bv (LatBij.S0 u1 u2 w1 w2 v))
      Iso11T2f.qn hST hTS hQ (box12 N) h2)
  · have hdd := LatBij.hdd_of _ _ _ 2 (0, 1) 2 hE rfl u1 u2 w1 w2 h
    have hQ : ∀ s : P4, Hi ((a0 + 1 : Nat) : Int) (cj c) ((e + 1 : Nat) : Int)
        (LatBij.T0 u1 u2 w1 w2 (Mi s)).1 (LatBij.T0 u1 u2 w1 w2 (Mi s)).2 = Iso11T2h.qA4 s := fun s =>
      (h (Mi s).1 (Mi s).2).trans ((iso_A (Mi s)).symm.trans (by rw [mf_mi]))
    have hST : ∀ s, Mf (LatBij.S0 u1 u2 w1 w2 (LatBij.T0 u1 u2 w1 w2 (Mi s))) = s := fun s => by
      rw [LatBij.st0 u1 u2 w1 w2 hdd, mf_mi]
    have hTS : ∀ v, LatBij.T0 u1 u2 w1 w2 (Mi (Mf (LatBij.S0 u1 u2 w1 w2 v))) = v := fun v => by
      rw [mi_mf, LatBij.ts0 u1 u2 w1 w2 hdd]
    exact Or.inr (fun N B2 h2 => comp_count e N B2 (192 * N) _ c hA
      (fun s => LatBij.T0 u1 u2 w1 w2 (Mi s)) (fun v => Mf (LatBij.S0 u1 u2 w1 w2 v))
      Iso11T2h.qA4 hST hTS hQ (box120 N) h2)

end TypeCnt11

#print axioms TypeCnt11.Mf
#print axioms TypeCnt11.Mi
#print axioms TypeCnt11.mf_mi
#print axioms TypeCnt11.mi_mf
#print axioms TypeCnt11.iso_A
#print axioms TypeCnt11.comp_count
#print axioms TypeCnt11.unimod
#print axioms TypeCnt11.box12
#print axioms TypeCnt11.box120
#print axioms TypeCnt11.type_count
