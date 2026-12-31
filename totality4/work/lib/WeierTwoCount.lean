/-
  lib/WeierTwoCount.lean — T46 shared library, cycle 792 (G725): number of affine 2-torsion points = number of roots of a quartic (2 invertible).

    sum_eta       Σ_y G(2y + a₁x + a₃) = Σ_η G(η)                (over els, 2 invertible)
    sum_ind_eq    Σ_z [z = c] = 1                                 (Dist, c ∈ els)
    count_two     Σ_y [(x, y) ∈ E ∧ P = −P] = [4x³ + b₂x² + 2b₄x + b₆ = 0]
  Lean 4 core only, no axioms.
-/
import lib.WeierCancel

namespace LibWeierTwoCount
open DetChain LibRing LibSum LibLegSum LibWeierChord LibWeierSquare LibWeierDom

variable {R : Type} [DecidableEq R] (K : CRing R) (a1 a2 a3 a4 a6 : R)

theorem sum_eta {L : Type} (M : CRing L) (i2 : R) (hi2 : K.mul i2 (castN K 2) = K.one) (els : List R) (hd : LibPoly.Dist els)
    (hall : ∀ z, z ∈ els) (x : R) (G : R → L) :
    sum (toSemi M) (fun y => G (eta K a1 a3 x y)) els = sum (toSemi M) G els := by
  have e := LibWeierChangeCount.sum_affine K M (castN K 2) (K.add (K.mul a1 x) a3) i2 hi2 els hd hall G
  refine Eq.trans ?_ e.symm
  apply sum_ext (toSemi M); intro y
  show G (K.add (K.add (K.mul (castN K 2) y) (K.mul a1 x)) a3) = G (K.add (K.mul (castN K 2) y) (K.add (K.mul a1 x) a3))
  rw [K.add_assoc]

theorem sum_ind_eq (c : R) : ∀ (els : List R), LibPoly.Dist els → c ∈ els →
    sum (toSemi K) (fun z => indK (toSemi K) (decide (z = c))) els = K.one
  | a :: l, ⟨hn, hd⟩, hc => by
    show K.add (indK (toSemi K) (decide (a = c))) (sum (toSemi K) _ l) = K.one
    by_cases hac : a = c
    · subst hac
      rw [decide_eq_true rfl]
      have h0 : sum (toSemi K) (fun z => indK (toSemi K) (decide (z = a))) l = K.zero := by
        rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) l (fun z hz => by rw [decide_eq_false (hn z hz)]; rfl)]
        exact sum_zero (toSemi K) l
      rw [h0]; show K.add K.one K.zero = K.one; lib_ring
    · rw [decide_eq_false hac]
      have hcl : c ∈ l := by
        cases hc with
        | head => exact absurd rfl hac
        | tail _ h => exact h
      rw [sum_ind_eq c l hd hcl]; show K.add K.zero K.one = K.one; lib_ring

/-- **Number of affine 2-torsion points.** -/
theorem count_two (i2 : R) (hi2 : K.mul i2 (castN K 2) = K.one) (els : List R) (hd : LibPoly.Dist els)
    (hall : ∀ z, z ∈ els) (x : R) :
    sum (toSemi K) (fun y => indK (toSemi K) (decide (onW K a1 a2 a3 a4 a6 x y ∧ eta K a1 a3 x y = K.zero))) els
      = indK (toSemi K) (decide (quartic K a1 a2 a3 a4 a6 x = K.zero)) := by
  have h4 : ∀ z, K.mul (castN K 4) z = K.zero → z = K.zero := fun z hz => by
    have h2 : K.mul i2 (K.add K.one (K.add K.one K.zero)) = K.one := hi2
    have e : K.mul (K.mul i2 i2) (castN K 4) = K.one := by
      show K.mul (K.mul i2 i2) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) = K.one
      lib_lc K [h2] [K.add (K.mul i2 (K.add K.one K.one)) K.one]
    have : z = K.mul (K.mul i2 i2) (K.mul (castN K 4) z) := by rw [← K.mul_assoc, e, K.one_mul]
    rw [this, hz]; lib_ring
  have step : ∀ y, indK (toSemi K) (decide (onW K a1 a2 a3 a4 a6 x y ∧ eta K a1 a3 x y = K.zero))
      = (fun η => K.mul (indK (toSemi K) (decide (η = K.zero))) (indK (toSemi K) (decide (quartic K a1 a2 a3 a4 a6 x = K.zero))))
          (eta K a1 a3 x y) := fun y => by
    show _ = K.mul (indK (toSemi K) (decide (eta K a1 a3 x y = K.zero))) _
    by_cases he : eta K a1 a3 x y = K.zero
    · rw [decide_eq_true he]
      have hiff : onW K a1 a2 a3 a4 a6 x y ↔ quartic K a1 a2 a3 a4 a6 x = K.zero := ⟨fun h => by
          rw [← sq_complete K a1 a2 a3 a4 a6 x y h, he]; lib_ring,
        fun h => sq_converse K a1 a2 a3 a4 a6 x y h4 (by rw [he, h]; lib_ring)⟩
      by_cases hq : quartic K a1 a2 a3 a4 a6 x = K.zero
      · rw [decide_eq_true ⟨hiff.2 hq, he⟩, decide_eq_true hq]; show K.one = K.mul K.one K.one; lib_ring
      · rw [decide_eq_false (fun h => hq (hiff.1 h.1)), decide_eq_false hq]; show K.zero = K.mul K.one K.zero; lib_ring
    · rw [decide_eq_false (fun h => he h.2), decide_eq_false he]
      show K.zero = K.mul K.zero _; generalize indK (toSemi K) _ = d; lib_ring
  rw [sum_ext (toSemi K) _ _ step]
  refine Eq.trans (sum_eta K a1 a3 K i2 hi2 els hd hall x (fun η => K.mul (indK (toSemi K) (decide (η = K.zero)))
    (indK (toSemi K) (decide (quartic K a1 a2 a3 a4 a6 x = K.zero))))) ?_
  refine Eq.trans (sum_mul (toSemi K) (indK (toSemi K) (decide (quartic K a1 a2 a3 a4 a6 x = K.zero)))
    (fun η => indK (toSemi K) (decide (η = K.zero))) els).symm ?_
  show K.mul (sum (toSemi K) (fun η => indK (toSemi K) (decide (η = K.zero))) els) _ = _
  rw [sum_ind_eq K K.zero els hd (hall _)]
  generalize indK (toSemi K) (decide (quartic K a1 a2 a3 a4 a6 x = K.zero)) = d; lib_ring

end LibWeierTwoCount

#print axioms LibWeierTwoCount.sum_eta
#print axioms LibWeierTwoCount.count_two

#print axioms LibWeierTwoCount.sum_ind_eq
