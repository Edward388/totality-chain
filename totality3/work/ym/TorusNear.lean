/-
  ym/TorusNear — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 3): a configuration with small plaquettes on the
  four-dimensional torus is near a constant configuration of four holonomies, after a change of gauge.
  U is periodic with the period L, g the comb gauge of ym/CombGauge, H μ the holonomy at 0 (ym/TorusComb).
    hol_all   H μ (w) H μ (0)* is a product of 32 L² unit quaternions of defect at most s, for w with coordinates at most L
    near_in   a link which does not wrap is, in the gauge g, a product of 3 L factors
    near_wr   **a link which wraps is, in the gauge g on the torus, a product of 32 L² + 3 L factors times H μ**
    near_df   **so its distance to H μ satisfies |g U g* H μ* − 1|² ≤ (32 L² + 3 L)² s**
  With torus_com of ym/TorusComb the four H μ commute up to (8 L²)² s.  The constants are not optimal; the powers of L are explicit.
  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.TorusComb

namespace TorusNear

open YMChain QBinom UVRec TwistGap SheetSum RectStokes CombGauge TorusComb
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (s : R)

theorem tele (x y z : H4 R) (a b : Nat) (uy : qn K y = K.one) (h1 : Fu K O (qm K x (qc K y)) a s) (h2 : Fu K O (qm K y (qc K z)) b s) : Fu K O (qm K x (qc K z)) (a + b) s := by
  have m := fu_mul K O s _ _ _ _ h1 h2
  rw [qm_assoc, can K y _ uy] at m
  exact m

section
variable (U : Nat → Nat → Nat → Nat → Nat → H4 R)
variable (hU : ∀ i j k l μ, qn K (U i j k l μ) = K.one)

/-- the holonomy of the direction μ seen from z -/
abbrev Hol (L μ : Nat) (z : Pt) : H4 R := hol K (Pc K U) (fun ρ z => sft L z ρ) μ z

/-- the link in the comb gauge -/
abbrev Vl (z : Pt) (μ : Nat) : H4 R := V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) z μ

include hU

theorem run (hs : Sm K O s U) (L : Nat) (per : ∀ z ρ μ, Uc U (sft L z ρ) μ = Uc U z μ) (μ ν : Nat) (z : Pt) (hz : ht z ≤ L + L) (m : Nat) (hm : m ≤ L) :
    Fu K O (qm K (Hol K U L μ (sft m z ν)) (qc K (Hol K U L μ z))) (L * (4 * L + 4 * L)) s := by
  have a := hol_it K O s (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (fun ρ z => sft L z ρ) (fun z => u3 K U hU _ _ _ _) (fun z μ => hU _ _ _ _ _) μ ν z
    (fun z => per z μ ν) (fun z => sft_com L 1 z μ ν) (4 * L) m (fun i hi => by
      rw [it_sft]
      have a1 : ht (sft i z ν) ≤ L + L + L := Nat.le_trans (ht_sft i z ν) (Nat.add_le_add hz (Nat.le_trans (Nat.le_of_lt hi) hm))
      have a2 : L + L + L + L = 4 * L := by lib_nat
      exact ⟨fu_mono K O s _ _ _ (vlk K O s U hU hs _ ν) (by
          rw [← a2]
          exact Nat.le_trans a1 (Nat.le_add_right _ _)),
        fu_mono K O s _ _ _ (vlk K O s U hU hs _ ν) (by
          rw [← a2]
          exact Nat.le_trans (ht_sft L _ μ) (Nat.add_le_add_right a1 L))⟩)
  rw [it_sft] at a
  exact fu_mono K O s _ _ _ a (Nat.mul_le_mul_right _ hm)

/-- **the holonomy is nearly constant** -/
theorem hol_all (hs : Sm K O s U) (L : Nat) (per : ∀ z ρ μ, Uc U (sft L z ρ) μ = Uc U z μ) (μ i j k l : Nat) (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L) (hl : l ≤ L) :
    Fu K O (qm K (Hol K U L μ (i, j, k, l)) (qc K (Hol K U L μ (0, 0, 0, 0)))) (32 * (L * L)) s := by
  have un : ∀ z, qn K (Hol K U L μ z) = K.one := fun z => hol_un K (Pc K U) (fun ρ z => sft L z ρ) (fun z => u3 K U hU _ _ _ _) μ z
  have r0 := run K O s U hU hs L per μ 0 (0, 0, 0, 0) (Nat.zero_le _) i hi
  have r1 := run K O s U hU hs L per μ 1 (i, 0, 0, 0) (Nat.zero_le _) j hj
  have h1 : ht (i, j, 0, 0) ≤ L + L := by
    show 0 + (0 + j) ≤ L + L
    rw [Nat.zero_add, Nat.zero_add]
    exact Nat.le_trans hj (Nat.le_add_right _ _)
  have h2 : ht (i, j, k, 0) ≤ L + L := by
    show 0 + (k + j) ≤ L + L
    rw [Nat.zero_add]
    exact Nat.add_le_add hk hj
  have r2 := run K O s U hU hs L per μ 2 (i, j, 0, 0) h1 k hk
  have r3 := run K O s U hU hs L per μ 3 (i, j, k, 0) h2 l hl
  have e0 : sft i (0, 0, 0, 0) 0 = (i, 0, 0, 0) := congrArg (fun t => (t, 0, 0, 0)) (Nat.zero_add i)
  have e1 : sft j (i, 0, 0, 0) 1 = (i, j, 0, 0) := congrArg (fun t => (i, t, 0, 0)) (Nat.zero_add j)
  have e2 : sft k (i, j, 0, 0) 2 = (i, j, k, 0) := congrArg (fun t => (i, j, t, 0)) (Nat.zero_add k)
  have e3 : sft l (i, j, k, 0) 3 = (i, j, k, l) := congrArg (fun t => (i, j, k, t)) (Nat.zero_add l)
  rw [e0] at r0
  rw [e1] at r1
  rw [e2] at r2
  rw [e3] at r3
  have t := tele K O s _ _ _ _ _ (un _) r3 (tele K O s _ _ _ _ _ (un _) r2 (tele K O s _ _ _ _ _ (un _) r1 r0))
  refine fu_mono K O s _ _ _ t (Nat.le_of_eq ?_)
  lib_nat

/-- **a link inside the box** -/
theorem near_in (hs : Sm K O s U) (L μ : Nat) (z : Pt) (hz : ht z ≤ 3 * L) : Fu K O (Vl K U z μ) (3 * L) s := fu_mono K O s _ _ _ (vlk K O s U hU hs z μ) hz

/-- **a link which wraps**: it ends at w + L e_μ, and the gauge of the torus uses g(w) there -/
theorem near_wr (hs : Sm K O s U) (L : Nat) (per : ∀ z ρ μ, Uc U (sft L z ρ) μ = Uc U z μ) (μ : Nat) (z : Pt) (hz : ht z ≤ 3 * L) (i j k l : Nat) (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L) (hl : l ≤ L)
    (e : sft 1 z μ = sft L (i, j, k, l) μ) :
    Fu K O (qm K (qm K (qm K (Pc K U z) (Uc U z μ)) (qc K (Pc K U (i, j, k, l)))) (qc K (Hol K U L μ (0, 0, 0, 0)))) (3 * L + 32 * (L * L)) s := by
  have m := fu_mul K O s _ _ _ _ (near_in K O s U hU hs L μ z hz) (hol_all K O s U hU hs L per μ i j k l hi hj hk hl)
  have q : qm K (Vl K U z μ) (qm K (Hol K U L μ (i, j, k, l)) (qc K (Hol K U L μ (0, 0, 0, 0)))) =
      qm K (qm K (qm K (Pc K U z) (Uc U z μ)) (qc K (Pc K U (i, j, k, l)))) (qc K (Hol K U L μ (0, 0, 0, 0))) := by
    generalize qc K (Hol K U L μ (0, 0, 0, 0)) = h
    show qm K (qm K (qm K (Pc K U z) (Uc U z μ)) (qc K (Pc K U (sft 1 z μ)))) (qm K (qm K (Pc K U (sft L (i, j, k, l) μ)) (qc K (Pc K U (i, j, k, l)))) h) = _
    rw [e]
    have u : qn K (Pc K U (sft L (i, j, k, l) μ)) = K.one := u3 K U hU _ _ _ _
    generalize Pc K U (sft L (i, j, k, l) μ) = p at u ⊢
    repeat rw [qm_assoc]
    rw [can K p _ u]
  rw [q] at m
  exact m

/-- **the distance to the constant configuration of the holonomies** -/
theorem near_df (h1 : O.le K.zero K.one) (s0 : O.le K.zero s) (hs : Sm K O s U) (L : Nat) (per : ∀ z ρ μ, Uc U (sft L z ρ) μ = Uc U z μ) (μ : Nat) (z : Pt) (hz : ht z ≤ 3 * L) :
    O.le (df K (Vl K U z μ)) (K.mul (cN K (3 * L * (3 * L))) s) ∧
    ∀ i j k l, i ≤ L → j ≤ L → k ≤ L → l ≤ L → sft 1 z μ = sft L (i, j, k, l) μ →
      O.le (df K (qm K (qm K (qm K (Pc K U z) (Uc U z μ)) (qc K (Pc K U (i, j, k, l)))) (qc K (Hol K U L μ (0, 0, 0, 0)))))
        (K.mul (cN K ((3 * L + 32 * (L * L)) * (3 * L + 32 * (L * L)))) s) :=
  ⟨fu_df K O s h1 s0 _ _ (near_in K O s U hU hs L μ z hz), fun i j k l hi hj hk hl e => fu_df K O s h1 s0 _ _ (near_wr K O s U hU hs L per μ z hz i j k l hi hj hk hl e)⟩

end

end TorusNear

#print axioms TorusNear.hol_all
#print axioms TorusNear.near_in
#print axioms TorusNear.near_wr
#print axioms TorusNear.near_df
