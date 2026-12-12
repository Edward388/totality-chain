/-
  lib/AFusionCount.lean — T46 shared library (for agent3 (SU(2) fusion multiplicities) / agent1 (Hecke T_{p^a}T_{p^b})):
    wt_sum_succ   Σ_c wt(p; i+1, r, c) g(c) = g(r + 2(i+1)) + p · Σ_c wt(p; i, r, c) g(c)
    wt_sum_geo    Σ_c wt(p; i, r, c) = 1 + p + … + p^i
    fusion_count  SU(2) (p = 1):  the number of irreducible constituents of V_a ⊗ V_(a+r) is a + 1
    mult_free     SU(2) (p = 1):  every multiplicity wt(1; i, r, c) is 0 or 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionDim

namespace LibAFusionCount
open LibInt LibAVPoly LibAWeil LibAHeckeRel LibASU2Exp LibAFusion

def S (p : Int) (g : Nat → Int) (i r : Nat) : Int := sr (fun c => wt p i r c * g c) (r + 2 * i + 1)

theorem wt_sum_succ (p : Int) (g : Nat → Int) (i r : Nat) :
    S p g (i + 1) r = g (r + 2 * (i + 1)) + p * S p g i r := by
  unfold S
  have hz : ∀ c, r + 2 * i + 1 ≤ c → wt p i r c * g c = 0 := fun c hc => by
    rw [wt_zero_above p i r c hc]; generalize g c = G; lib_int
  have ext := sr_ext_zero (fun c => wt p i r c * g c) (r + 2 * i + 1) hz 2
  rw [show r + 2 * i + 1 + 2 = r + 2 * (i + 1) + 1 by lib_nat] at ext
  rw [LibASU2Exp.sr_congr (fun c => wt p (i + 1) r c * g c)
      (fun c => ind c (r + 2 * (i + 1)) * g c + p * (wt p i r c * g c))
      (fun c => by
        show (ind c (r + 2 * (i + 1)) + p * wt p i r c) * g c = _
        generalize ind c (r + 2 * (i + 1)) = A; generalize wt p i r c = B; generalize g c = G; lib_int) _,
    sr_add, sr_ind, ← sr_mul, ext]

def geo (p : Int) : Nat → Int
  | 0 => 1
  | i + 1 => 1 + p * geo p i

theorem wt_sum_geo (p : Int) (r : Nat) : ∀ i, S p (fun _ => 1) i r = geo p i
  | 0 => by
    unfold S
    show sr (fun c => ind c r * (fun _ => (1 : Int)) c) (r + 1) = 1
    exact sr_ind r (fun _ => 1)
  | i + 1 => by rw [wt_sum_succ, wt_sum_geo p r i]; rfl

theorem geo_one : ∀ i, geo 1 i = ((i + 1 : Nat) : Int)
  | 0 => rfl
  | i + 1 => by
    show 1 + 1 * geo 1 i = ((i + 1 : Nat) : Int) + 1
    rw [geo_one i]; generalize ((i + 1 : Nat) : Int) = X; lib_int

/-- **SU(2): V_a ⊗ V_{a+r} has a + 1 constituents.** -/
theorem fusion_count (a r : Nat) : sr (fun c => wt 1 a r c * 1) (r + 2 * a + 1) = ((a + 1 : Nat) : Int) := by
  have h := wt_sum_geo 1 r a
  unfold S at h
  rw [h, geo_one]

/-- **SU(2) tensor products are multiplicity free.** -/
theorem mult_free (r : Nat) : ∀ i c, wt 1 i r c = 0 ∨ wt 1 i r c = 1
  | 0, c => by
    show ind c r = 0 ∨ ind c r = 1
    cases Nat.decEq c r with
    | isTrue h => rw [h, ind_self]; exact Or.inr rfl
    | isFalse h => exact Or.inl (ind_ne h)
  | i + 1, c => by
    show ind c (r + 2 * (i + 1)) + 1 * wt 1 i r c = 0 ∨ ind c (r + 2 * (i + 1)) + 1 * wt 1 i r c = 1
    cases Nat.decEq c (r + 2 * (i + 1)) with
    | isTrue h =>
      have hz : wt 1 i r c = 0 := wt_zero_above 1 i r c (by
        rw [h, show r + 2 * (i + 1) = r + 2 * i + 2 by lib_nat]; exact lt_two _)
      rw [hz, h, ind_self]; exact Or.inr rfl
    | isFalse h =>
      rw [ind_ne h]
      cases mult_free r i c with
      | inl h0 => rw [h0]; exact Or.inl rfl
      | inr h1 => rw [h1]; exact Or.inr rfl

end LibAFusionCount

#print axioms LibAFusionCount.wt_sum_succ
#print axioms LibAFusionCount.wt_sum_geo
#print axioms LibAFusionCount.geo_one
#print axioms LibAFusionCount.fusion_count
#print axioms LibAFusionCount.mult_free
