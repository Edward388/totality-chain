/-
  lib/WeierCount.lean — T46 shared library, cycle 788 (G719): transferring the point count to η² = quartic (2 invertible).

  els is a list containing every element of R exactly once (Dist, every z ∈ els), i2·2 = 1.
    ind_iff       p ↔ q ⇒ [p] = [q]
    mem_map_of    w ∈ l ⇒ f w ∈ l.map f
    count_eta     for each x, #{y : (x, y) ∈ E} = #{η : η² = 4x³ + b₂x² + 2b₄x + b₆}   (as indicator sums)
  Lean 4 core only, no axioms.
-/
import lib.WeierComm
import lib.CharOrth
import lib.Distinct

namespace LibWeierCount
open DetChain LibRing LibSum LibLegSum LibWeierChord LibWeierSquare

variable {R : Type} [DecidableEq R] (K : CRing R) (a1 a2 a3 a4 a6 : R)

instance onW_dec (x y : R) : Decidable (onW K a1 a2 a3 a4 a6 x y) := by
  unfold onW; exact inferInstance

theorem ind_iff (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) :
    indK (toSemi K) (decide p) = indK (toSemi K) (decide q) := by
  by_cases hp : p
  · rw [decide_eq_true hp, decide_eq_true (h.1 hp)]
  · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.2 hq))]

theorem mem_map_of {A B : Type} (f : A → B) {w : A} : ∀ {l : List A}, w ∈ l → f w ∈ l.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_map_of f h)

/-- **Transfer of the point count.** -/
theorem count_eta (i2 : R) (hi2 : K.mul i2 (castN K 2) = K.one) (els : List R) (hd : LibPoly.Dist els)
    (hall : ∀ z, z ∈ els) (x : R) :
    sum (toSemi K) (fun y => indK (toSemi K) (decide (onW K a1 a2 a3 a4 a6 x y))) els
      = sum (toSemi K) (fun η => indK (toSemi K) (decide (K.mul η η = quartic K a1 a2 a3 a4 a6 x))) els := by
  have h4 : ∀ z, K.mul (castN K 4) z = K.zero → z = K.zero := fun z hz => by
    have e : z = K.mul (K.mul i2 i2) (K.mul (castN K 4) z) := by
      have h2 : K.mul i2 (K.add K.one (K.add K.one K.zero)) = K.one := hi2
      have : K.mul (K.mul i2 i2) (castN K 4) = K.one := by
        show K.mul (K.mul i2 i2) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) = K.one
        lib_lc K [h2] [K.add (K.mul i2 (K.add K.one K.one)) K.one]
      rw [← K.mul_assoc, this, K.one_mul]
    rw [e, hz]; lib_ring
  let σ : R → R := fun y => eta K a1 a3 x y
  have hinj : ∀ y y', y ∈ els → y' ∈ els → σ y = σ y' → y = y' := fun y y' _ _ e => by
    have e' : K.mul (castN K 2) (K.add y (K.neg y')) = K.zero := by
      show K.mul (K.add K.one (K.add K.one K.zero)) (K.add y (K.neg y')) = K.zero
      have : K.add (K.add (K.mul (castN K 2) y) (K.mul a1 x)) a3 = K.add (K.add (K.mul (castN K 2) y') (K.mul a1 x)) a3 := e
      show _ = K.zero
      lib_lc K [this] [K.one]
    have : K.add y (K.neg y') = K.zero := by
      have := congrArg (K.mul i2) e'
      rw [← K.mul_assoc, hi2, K.one_mul] at this
      rw [this]; lib_ring
    lib_lc K [this] [K.one]
  have hdm : LibPoly.Dist (els.map σ) := LibDist.dist_map σ els hd hinj
  refine Eq.trans ?_ (LibCharOrth.sum_dist_eq K (fun η => indK (toSemi K) (decide (K.mul η η = quartic K a1 a2 a3 a4 a6 x))) els (els.map σ) hd hdm (fun z _ => by
      have e : z = σ (K.mul i2 (K.add z (K.neg (K.add (K.mul a1 x) a3)))) := by
        show z = K.add (K.add (K.mul (castN K 2) (K.mul i2 (K.add z (K.neg (K.add (K.mul a1 x) a3))))) (K.mul a1 x)) a3
        have h2 : K.mul i2 (castN K 2) = K.one := hi2
        lib_lc K [h2] [K.neg (K.add z (K.neg (K.add (K.mul a1 x) a3)))]
      rw [e]; exact mem_map_of σ (hall _)) (fun z _ => hall z)).symm
  rw [sum_map]
  apply sum_ext (toSemi K); intro y
  exact ind_iff K _ _ ⟨fun h => sq_complete K a1 a2 a3 a4 a6 x y h, fun h => sq_converse K a1 a2 a3 a4 a6 x y h4 h⟩

end LibWeierCount

#print axioms LibWeierCount.count_eta

#print axioms LibWeierCount.ind_iff
#print axioms LibWeierCount.mem_map_of
