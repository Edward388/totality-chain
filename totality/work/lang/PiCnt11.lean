/-
  lang/PiCnt11 — T51 / G4 (b2), (E1b uniform) step (L4) at a split prime, the two π-ideals: **for ρ, σ ∈ O of norm
  p = e + 1 the lattice ρO ⊕ σO, scaled by 1/p, is Λ**, so its vectors of norm p N count r₁(N):
    mem ρ α    ρ | α, tested by the remainders mod p of α ρ̄ (ρ ρ̄ = p)
    pi_count   Σ_{box4 B} [ρ | α ∧ σ | β ∧ N α + N β = p N] = r₁(N)       ((a, b) ↦ (ρ a, σ b), N(ρ a) = p N a)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.TypeCnt11
import lang.Ideal11
import lib.IntRing

namespace PiCnt11

open FTAChain YMChain FiniteRecChain BijCount
open Euc11 (en)
open HermRed (ml cj)

variable (e : Nat)

/-- ρ | α, read off by the remainders of α ρ̄ mod p. -/
abbrev mem (ρ α : Int × Int) : Prop := ResP.rs e (ml α (cj ρ)).1 = 0 ∧ ResP.rs e (ml α (cj ρ)).2 = 0

/-- the quotient by p, coordinatewise. -/
def dq (z : Int × Int) : Int × Int := (ResP.qt e z.1, ResP.qt e z.2)

/-- the indicator of x ∈ ρO ⊕ σO with N x = p N. -/
def PP (N : Nat) (ρ σ : Int × Int) (x : P4) : Int :=
  if (mem e ρ x.1 ∧ mem e σ x.2) ∧ ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int) then 1 else 0

/-- (ρ γ) ρ̄ = (N ρ) γ. -/
theorem ml_cj (ρ γ : Int × Int) : ml (ml ρ γ) (cj ρ) = (en ρ * γ.1, en ρ * γ.2) := by
  obtain ⟨r1, r2⟩ := ρ
  obtain ⟨g1, g2⟩ := γ
  refine Prod.ext ?_ ?_
  · show (r1 * g1 - 3 * (r2 * g2)) * (r1 + r2) - 3 * ((r1 * g2 + r2 * g1 + r2 * g2) * (-r2))
      = (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) * g1
    lib_int
  · show (r1 * g1 - 3 * (r2 * g2)) * (-r2) + (r1 * g2 + r2 * g1 + r2 * g2) * (r1 + r2)
        + (r1 * g2 + r2 * g1 + r2 * g2) * (-r2)
      = (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) * g2
    lib_int

/-- ρ (α ρ̄) = (N ρ) α. -/
theorem ml_back (ρ α : Int × Int) : ml ρ (ml α (cj ρ)) = (en ρ * α.1, en ρ * α.2) := by
  obtain ⟨r1, r2⟩ := ρ
  obtain ⟨a1, a2⟩ := α
  refine Prod.ext ?_ ?_
  · show r1 * (a1 * (r1 + r2) - 3 * (a2 * (-r2))) - 3 * (r2 * (a1 * (-r2) + a2 * (r1 + r2) + a2 * (-r2)))
      = (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) * a1
    lib_int
  · show r1 * (a1 * (-r2) + a2 * (r1 + r2) + a2 * (-r2)) + r2 * (a1 * (r1 + r2) - 3 * (a2 * (-r2)))
        + r2 * (a1 * (-r2) + a2 * (r1 + r2) + a2 * (-r2))
      = (r1 * r1 + r1 * r2 + 3 * (r2 * r2)) * a2
    lib_int

/-- ρ (P q) = P (ρ q). -/
theorem ml_sc (P : Int) (ρ q : Int × Int) : ml ρ (P * q.1, P * q.2) = (P * (ml ρ q).1, P * (ml ρ q).2) := by
  obtain ⟨r1, r2⟩ := ρ
  obtain ⟨q1, q2⟩ := q
  refine Prod.ext ?_ ?_
  · show r1 * (P * q1) - 3 * (r2 * (P * q2)) = P * (r1 * q1 - 3 * (r2 * q2))
    lib_int
  · show r1 * (P * q2) + r2 * (P * q1) + r2 * (P * q2) = P * (r1 * q2 + r2 * q1 + r2 * q2)
    lib_int

theorem mem_ml (ρ γ : Int × Int) (hρ : en ρ = ((e + 1 : Nat) : Int)) : mem e ρ (ml ρ γ) := by
  unfold mem
  rw [ml_cj, hρ]
  exact ⟨ScaleCnt11.rs_mul e _, ScaleCnt11.rs_mul e _⟩

theorem dq_ml (ρ γ : Int × Int) (hρ : en ρ = ((e + 1 : Nat) : Int)) : dq e (ml (ml ρ γ) (cj ρ)) = γ := by
  unfold dq
  rw [ml_cj, hρ]
  exact Prod.ext (ScaleCnt11.qt_mul e _) (ScaleCnt11.qt_mul e _)

/-- **ρ | α ⇒ ρ (α ρ̄ / p) = α.** -/
theorem back (ρ α : Int × Int) (hρ : en ρ = ((e + 1 : Nat) : Int)) (h : mem e ρ α) :
    ml ρ (dq e (ml α (cj ρ))) = α := by
  have hz : ml α (cj ρ) = (((e + 1 : Nat) : Int) * (dq e (ml α (cj ρ))).1, ((e + 1 : Nat) : Int) * (dq e (ml α (cj ρ))).2) :=
    Prod.ext (ScaleCnt11.of_rs e _ h.1) (ScaleCnt11.of_rs e _ h.2)
  have hb := ml_back ρ α
  rw [hz, ml_sc, hρ] at hb
  exact Prod.ext (ScaleCnt11.cancel e _ _ (congrArg Prod.fst hb)) (ScaleCnt11.cancel e _ _ (congrArg Prod.snd hb))

/-- N(ρ a) + N(σ b) = p (N a + N b). -/
theorem qn_phi (ρ σ : Int × Int) (hρ : en ρ = ((e + 1 : Nat) : Int)) (hσ : en σ = ((e + 1 : Nat) : Int)) (s : P4) :
    ScaleCnt11.qn (ml ρ s.1, ml σ s.2) = ((e + 1 : Nat) : Int) * Iso11T2f.qn s := by
  show en (ml ρ s.1) + en (ml σ s.2) = ((e + 1 : Nat) : Int) * (en s.1 + en s.2)
  rw [Ideal11.en_ml, Ideal11.en_ml, hρ, hσ]
  generalize ((e + 1 : Nat) : Int) = P
  generalize en s.1 = u
  generalize en s.2 = v
  lib_int

/-- **the π-ideal count (L4, split): r₁(N).** -/
theorem pi_count (N B2 : Nat) (ρ σ : Int × Int) (hρ : en ρ = ((e + 1 : Nat) : Int)) (hσ : en σ = ((e + 1 : Nat) : Int))
    (h2 : ∀ x : P4, ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) :
    sumK ZZ (PP e N ρ σ) (box4 B2) = Iso11T2z.S1 N := by
  refine (bij_count B2 (192 * N) (PP e N ρ σ) (fun s => if Iso11T2f.qn s = (N : Int) then (1 : Int) else ZZ.zero)
    (fun x => (dq e (ml x.1 (cj ρ)), dq e (ml x.2 (cj σ)))) (fun s => (ml ρ s.1, ml σ s.2)) ?_ ?_).trans rfl
  · intro x hx
    have hc : (mem e ρ x.1 ∧ mem e σ x.2) ∧ ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int) := by
      by_cases k : (mem e ρ x.1 ∧ mem e σ x.2) ∧ ScaleCnt11.qn x = ((e + 1 : Nat) : Int) * (N : Int)
      · exact k
      · exact absurd (by unfold PP; rw [ite_neg' _ _ k]; rfl) hx
    obtain ⟨⟨m1, m2⟩, hq⟩ := hc
    have bk : (ml ρ (dq e (ml x.1 (cj ρ))), ml σ (dq e (ml x.2 (cj σ)))) = x :=
      Prod.ext (back e ρ x.1 hρ m1) (back e σ x.2 hσ m2)
    have hy : Iso11T2f.qn (dq e (ml x.1 (cj ρ)), dq e (ml x.2 (cj σ))) = (N : Int) := by
      apply ScaleCnt11.cancel e
      rw [← qn_phi e ρ σ hρ hσ, bk, hq]
    refine ⟨TypeCnt11.box12 N _ hy, bk, ?_⟩
    show (if Iso11T2f.qn (dq e (ml x.1 (cj ρ)), dq e (ml x.2 (cj σ))) = (N : Int) then (1 : Int) else ZZ.zero) = PP e N ρ σ x
    unfold PP
    rw [ite_pos' _ _ hy, ite_pos' _ _ ⟨⟨m1, m2⟩, hq⟩]
  · intro s hs
    have hq0 : Iso11T2f.qn s = (N : Int) := by
      by_cases k : Iso11T2f.qn s = (N : Int)
      · exact k
      · exact absurd (show (if Iso11T2f.qn s = (N : Int) then (1 : Int) else ZZ.zero) = ZZ.zero by rw [ite_neg' _ _ k]) hs
    have hq2 : ScaleCnt11.qn (ml ρ s.1, ml σ s.2) = ((e + 1 : Nat) : Int) * (N : Int) := by
      rw [qn_phi e ρ σ hρ hσ, hq0]
    refine ⟨h2 _ hq2, Prod.ext (dq_ml e ρ s.1 hρ) (dq_ml e σ s.2 hσ), ?_⟩
    show PP e N ρ σ (ml ρ s.1, ml σ s.2) = (if Iso11T2f.qn s = (N : Int) then (1 : Int) else ZZ.zero)
    unfold PP
    rw [ite_pos' _ _ ⟨⟨mem_ml e ρ s.1 hρ, mem_ml e σ s.2 hσ⟩, hq2⟩, ite_pos' _ _ hq0]

end PiCnt11

#print axioms PiCnt11.mem
#print axioms PiCnt11.dq
#print axioms PiCnt11.PP
#print axioms PiCnt11.ml_cj
#print axioms PiCnt11.ml_back
#print axioms PiCnt11.ml_sc
#print axioms PiCnt11.mem_ml
#print axioms PiCnt11.dq_ml
#print axioms PiCnt11.back
#print axioms PiCnt11.qn_phi
#print axioms PiCnt11.pi_count
