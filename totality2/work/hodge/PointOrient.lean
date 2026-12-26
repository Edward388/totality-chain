/-
  hodge/PointOrient.lean — HODGE cell HB-0 (degree 0 of HodgeConjR5), the orientation of a point: over a 0-simplex σ
  (σ.d = 0) the net of u_0 ∫_σ V_0 is exactly 1 at every grid k and index n, so a point with sign + meets the
  orientation clause of AlgCycle5 with c = 1.
    subsets_zero  subsets 0 b = [[]]
    gdet_zero     gdet 0 l = 1
    uM_zero       u_0 = 1
    vol_pt        the pulled-back V_0 over a point is 1
    orient0       (u_0 · intNet σ (volForm N 0) k n).1 = 1 when σ.d = 0
    orient0_le    leQ 1 of it (TriangWLPO.leq_refl)
  The proofs never evaluate a normalized rational: only the ring lemmas DetScale.gone_mul and CornerSum.zero_gadd.
  Lean 4 core plus stmt/hodgef/CycleN, hodge/HB0Net. Proofs by hand.
-/
import stmt.hodgef.CycleN
import hodge.HB0Net
import hodge.TriangWLPO
import hodge.DetScale
import hodge.CornerSum

namespace PointOrient
open Open.HodgeF LibRat Open.RQ

theorem subsets_zero : ∀ b : Nat, subsets 0 b = [[]]
  | 0 => rfl
  | _ + 1 => rfl

theorem gdet_zero (l : List (List GQ)) : gdet 0 l = gone := by
  cases l with
  | nil => rfl
  | cons r rest => rfl

theorem uM_zero : uM 0 = gone := rfl

/-- The one term of V_0. -/
def vt0 : FTerm :=
  { coef := fun z => gdet 0 (([] : List Nat).map (fun j => ([] : List Nat).map (fun k => hFS z j k))),
    I := [], J := [] }

theorem vt0_coef (z : List GQ) : vt0.coef z = gone :=
  gdet_zero (([] : List Nat).map (fun j => ([] : List Nat).map (fun k => hFS z j k)))

theorem vol0 (N : Nat) : volForm N 0 = [vt0] := by
  unfold volForm
  rw [subsets_zero (N + 1)]
  rfl

theorem pf_single (σ : SSimplex) (τ : FTerm) (t : List Q) (n : Nat) :
    pullForm σ [τ] t n = gadd gzero (pullTerm σ τ t n) := rfl

theorem pt_d0 (map : List Q → CVec) (der : Nat → List Q → CVec) (τ : FTerm) (t : List Q) (n : Nat) :
    pullTerm ⟨0, map, der⟩ τ t n = gmul (τ.coef ((map t).map (fun c => c n))) gone := by
  show gmul (τ.coef ((map t).map (fun c => c n))) (gdet 0 _) = _
  rw [gdet_zero]

/-- **The pulled-back V_0 over a point is 1.** -/
theorem vol_pt (N : Nat) (map : List Q → CVec) (der : Nat → List Q → CVec) (n : Nat) :
    pullForm ⟨0, map, der⟩ (volForm N 0) [] n = gone := by
  rw [vol0 N, pf_single, pt_d0, CornerSum.zero_gadd, vt0_coef, DetScale.gone_mul]

/-- **Orientation of a point.** -/
theorem orient0 (N : Nat) (σ : SSimplex) (hd : σ.d = 0) (k n : Nat) :
    (gmul (uM 0) (intNet σ (volForm N 0) k n)).1 = oneQ := by
  rw [HB0Net.net0 σ (volForm N 0) k n hd]
  cases σ with
  | mk d map der =>
    cases hd
    show (gmul (uM 0) (gadd gzero (gmul gone (pullForm ⟨0, map, der⟩ (volForm N 0) [] n)))).1 = oneQ
    rw [vol_pt N map der n, DetScale.gone_mul, CornerSum.zero_gadd, uM_zero, DetScale.gone_mul]
    rfl

theorem orient0_le (N : Nat) (σ : SSimplex) (hd : σ.d = 0) (k n : Nat) :
    leQ oneQ (gmul (uM 0) (intNet σ (volForm N 0) k n)).1 := by
  rw [orient0 N σ hd k n]
  exact TriangWLPO.leq_refl oneQ

end PointOrient

#print axioms PointOrient.subsets_zero
#print axioms PointOrient.gdet_zero
#print axioms PointOrient.uM_zero
#print axioms PointOrient.vt0_coef
#print axioms PointOrient.vol0
#print axioms PointOrient.pf_single
#print axioms PointOrient.pt_d0
#print axioms PointOrient.vol_pt
#print axioms PointOrient.orient0
#print axioms PointOrient.orient0_le
