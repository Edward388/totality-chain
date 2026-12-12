/-
  lang/IdealCnt11 — T51 / G4 (b2), (E1b uniform) step (L4), row 1: **the vectors of the ideal I_c of Λ = O² with
  norm p N are counted by the Hermitian form Hi(A, c̄, p)**.  For an integer c with N c + 1 = p A (p = e + 1),
    Σ_{x ∈ box4 B₂} [α ≡ c β (mod p) ∧ N α + N β = p N] = Σ_{y ∈ box4 B₁} [Hi(A, c̄, p)(y) = N],
  via (u, v) ↦ (c u + p v, u) and (α, β) ↦ (β, (α − c β)/p) (lang/Ideal11.scaled, BijCount.bij_count); the box
  bounds are hypotheses.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Ideal11
import lang.ScaleCnt11
import lib.IntRing

namespace IdealCnt11

open FTAChain DetChain YMChain FiniteRecChain BijCount
open ScaleCnt11 (qn cancel of_rs rs_mul qt_mul)
open Euc11 (en)
open HermRed (ml cj tr)
open HermChange (Hi add)

local notation "Z" => LibInt.intR

/-- α − c β. -/
def dif (c : Int × Int) (x : P4) : Int × Int := (x.1.1 - (ml c x.2).1, x.1.2 - (ml c x.2).2)

def P (e N : Nat) (c : Int × Int) (x : P4) : Int :=
  if (ResP.rs e (dif c x).1 = 0 ∧ ResP.rs e (dif c x).2 = 0) ∧ qn x = ((e + 1 : Nat) : Int) * (N : Int) then 1 else 0

def Q (e N : Nat) (A : Int) (c : Int × Int) (y : P4) : Int :=
  if Hi A (cj c) ((e + 1 : Nat) : Int) y.1 y.2 = (N : Int) then 1 else 0

def phi (p : Int) (c : Int × Int) (y : P4) : P4 := (add (ml c y.1) (ml (Ideal11.sc p) y.2), y.1)

def psi (e : Nat) (c : Int × Int) (x : P4) : P4 := (x.2, (ResP.qt e (dif c x).1, ResP.qt e (dif c x).2))

theorem qn_phi (e : Nat) (A : Int) (c : Int × Int) (hA : en c + 1 = ((e + 1 : Nat) : Int) * A) (y : P4) :
    qn (phi ((e + 1 : Nat) : Int) c y) = ((e + 1 : Nat) : Int) * Hi A (cj c) ((e + 1 : Nat) : Int) y.1 y.2 :=
  Ideal11.scaled _ A c hA y.1 y.2

theorem dif_phi (p : Int) (c : Int × Int) (y : P4) : dif c (phi p c y) = (p * y.2.1, p * y.2.2) := by
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩ := y
  obtain ⟨c1, c2⟩ := c
  refine Prod.ext ?_ ?_
  · show ((c1 * u1 - 3 * (c2 * u2)) + (p * v1 - 3 * (0 * v2))) - (c1 * u1 - 3 * (c2 * u2)) = p * v1
    lib_int
  · show ((c1 * u2 + c2 * u1 + c2 * u2) + (p * v2 + 0 * v1 + 0 * v2)) - (c1 * u2 + c2 * u1 + c2 * u2) = p * v2
    lib_int

theorem phi_psi (e : Nat) (c : Int × Int) (x : P4) (d1 : ResP.rs e (dif c x).1 = 0) (d2 : ResP.rs e (dif c x).2 = 0) :
    phi ((e + 1 : Nat) : Int) c (psi e c x) = x := by
  have h1 := of_rs e _ d1
  have h2 := of_rs e _ d2
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := x
  obtain ⟨c1, c2⟩ := c
  generalize hq1 : ResP.qt e (dif (c1, c2) ((a1, a2), (b1, b2))).1 = q1 at h1
  generalize hq2 : ResP.qt e (dif (c1, c2) ((a1, a2), (b1, b2))).2 = q2 at h2
  have e1 : a1 - (c1 * b1 - 3 * (c2 * b2)) = ((e + 1 : Nat) : Int) * q1 := h1
  have e2 : a2 - (c1 * b2 + c2 * b1 + c2 * b2) = ((e + 1 : Nat) : Int) * q2 := h2
  show ((((c1 * b1 - 3 * (c2 * b2)) + (((e + 1 : Nat) : Int) * ResP.qt e (dif (c1, c2) ((a1, a2), (b1, b2))).1
      - 3 * (0 * ResP.qt e (dif (c1, c2) ((a1, a2), (b1, b2))).2))),
      ((c1 * b2 + c2 * b1 + c2 * b2) + (((e + 1 : Nat) : Int) * ResP.qt e (dif (c1, c2) ((a1, a2), (b1, b2))).2
      + 0 * ResP.qt e (dif (c1, c2) ((a1, a2), (b1, b2))).1 + 0 * ResP.qt e (dif (c1, c2) ((a1, a2), (b1, b2))).2))),
      (b1, b2)) = ((a1, a2), (b1, b2))
  rw [hq1, hq2, ← e1, ← e2]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · show (c1 * b1 - 3 * (c2 * b2)) + ((a1 - (c1 * b1 - 3 * (c2 * b2))) - 3 * (0 * q2)) = a1
    lib_int
  · show (c1 * b2 + c2 * b1 + c2 * b2) + ((a2 - (c1 * b2 + c2 * b1 + c2 * b2)) + 0 * q1 + 0 * q2) = a2
    lib_int

theorem psi_phi (e : Nat) (c : Int × Int) (y : P4) : psi e c (phi ((e + 1 : Nat) : Int) c y) = y := by
  show ((phi ((e + 1 : Nat) : Int) c y).2, (ResP.qt e (dif c (phi ((e + 1 : Nat) : Int) c y)).1,
    ResP.qt e (dif c (phi ((e + 1 : Nat) : Int) c y)).2)) = y
  rw [dif_phi]
  obtain ⟨u, ⟨v1, v2⟩⟩ := y
  show (u, (ResP.qt e (((e + 1 : Nat) : Int) * v1), ResP.qt e (((e + 1 : Nat) : Int) * v2))) = (u, (v1, v2))
  rw [qt_mul, qt_mul]

/-- **the ideal count.** -/
theorem ideal_count (e N B1 B2 : Nat) (A : Int) (c : Int × Int) (hA : en c + 1 = ((e + 1 : Nat) : Int) * A)
    (h1 : ∀ y : P4, Hi A (cj c) ((e + 1 : Nat) : Int) y.1 y.2 = (N : Int) → inB B1 y)
    (h2 : ∀ x : P4, qn x = ((e + 1 : Nat) : Int) * (N : Int) → inB B2 x) :
    sumK Z (P e N c) (box4 B2) = sumK Z (Q e N A c) (box4 B1) := by
  refine bij_count B2 B1 (P e N c) (Q e N A c) (psi e c) (phi ((e + 1 : Nat) : Int) c) ?_ ?_
  · intro x hx
    have hc : (ResP.rs e (dif c x).1 = 0 ∧ ResP.rs e (dif c x).2 = 0) ∧ qn x = ((e + 1 : Nat) : Int) * (N : Int) := by
      by_cases k : (ResP.rs e (dif c x).1 = 0 ∧ ResP.rs e (dif c x).2 = 0) ∧ qn x = ((e + 1 : Nat) : Int) * (N : Int)
      · exact k
      · exact absurd (by unfold P; rw [ite_neg' _ _ k]; rfl) hx
    obtain ⟨⟨d1, d2⟩, hq⟩ := hc
    have back := phi_psi e c x d1 d2
    have hy : Hi A (cj c) ((e + 1 : Nat) : Int) (psi e c x).1 (psi e c x).2 = (N : Int) := by
      apply cancel e
      rw [← qn_phi e A c hA (psi e c x), back, hq]
    refine ⟨h1 _ hy, back, ?_⟩
    unfold P Q
    rw [ite_pos' _ _ hy, ite_pos' _ _ ⟨⟨d1, d2⟩, hq⟩]
  · intro y hy
    have hq : Hi A (cj c) ((e + 1 : Nat) : Int) y.1 y.2 = (N : Int) := by
      by_cases k : Hi A (cj c) ((e + 1 : Nat) : Int) y.1 y.2 = (N : Int)
      · exact k
      · exact absurd (by unfold Q; rw [ite_neg' _ _ k]; rfl) hy
    have hq2 : qn (phi ((e + 1 : Nat) : Int) c y) = ((e + 1 : Nat) : Int) * (N : Int) := by
      rw [qn_phi e A c hA, hq]
    have hd : ResP.rs e (dif c (phi ((e + 1 : Nat) : Int) c y)).1 = 0 ∧ ResP.rs e (dif c (phi ((e + 1 : Nat) : Int) c y)).2 = 0 := by
      rw [dif_phi]
      exact ⟨rs_mul e _, rs_mul e _⟩
    refine ⟨h2 _ hq2, psi_phi e c y, ?_⟩
    unfold P Q
    rw [ite_pos' _ _ ⟨hd, hq2⟩, ite_pos' _ _ hq]

end IdealCnt11

#print axioms IdealCnt11.dif
#print axioms IdealCnt11.P
#print axioms IdealCnt11.Q
#print axioms IdealCnt11.phi
#print axioms IdealCnt11.psi
#print axioms IdealCnt11.qn_phi
#print axioms IdealCnt11.dif_phi
#print axioms IdealCnt11.phi_psi
#print axioms IdealCnt11.psi_phi
#print axioms IdealCnt11.ideal_count
