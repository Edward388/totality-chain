/-
  lib/WeierChangeCount.lean — T46 shared library, cycle 790 (G724): change of variables preserves the affine point count (u invertible).

    change_back    vu = 1: (u²X + r, u³Y + su²X + t) ∈ E_a ⇒ (X, Y) ∈ E_b      (converse of change_on)
    sum_affine     a invertible (ia·a = 1): Σ_z G(z) = Σ_z G(az + b)   (over els)
    count_change   Σ_x Σ_y [(x, y) ∈ E_a] = Σ_X Σ_Y [(X, Y) ∈ E_b]
  Lean 4 core only, no axioms.
-/
import lib.WeierFF

namespace LibWeierChangeCount
open DetChain LibRing LibSum LibLegSum LibWeierChord

variable {R : Type} [DecidableEq R] (K : CRing R) (u v r s t b1 b2 b3 b4 b6 : R)

/-- **Reverse direction.** -/
theorem change_back (hv : K.mul v u = K.one) (X Y : R) (h : onW K (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s)) (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.neg (K.mul (K.mul (K.add K.one K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) r) r))) (K.mul (K.mul (K.add K.one K.one) s) t)) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) b6) (K.neg (K.mul r (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.neg (K.mul (K.mul (K.add K.one K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) r) r))) (K.mul (K.mul (K.add K.one K.one) s) t))))) (K.neg (K.mul (K.mul r r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.neg (K.mul (K.mul r r) r))) (K.mul t (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.mul t t)) (K.mul (K.mul r t) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.add (K.mul (K.mul u u) X) r) (K.add (K.add (K.mul (K.mul (K.mul u u) u) Y) (K.mul (K.mul s (K.mul u u)) X)) t)) :
    onW K b1 b2 b3 b4 b6 X Y := by
  unfold onW at h ⊢
  lib_lc K [h, hv] [(K.mul (K.mul (K.mul (K.mul (K.mul v v) v) v) v) v), (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add K.one (K.mul v u)) (K.mul (K.mul v u) (K.mul v u))) (K.mul (K.mul (K.mul v u) (K.mul v u)) (K.mul v u))) (K.mul (K.mul (K.mul (K.mul v u) (K.mul v u)) (K.mul v u)) (K.mul v u))) (K.mul (K.mul (K.mul (K.mul (K.mul v u) (K.mul v u)) (K.mul v u)) (K.mul v u)) (K.mul v u))) (K.add (K.add (K.add (K.mul Y Y) (K.mul (K.mul b1 X) Y)) (K.mul b3 Y)) (K.neg (K.add (K.add (K.add (K.mul (K.mul X X) X) (K.mul b2 (K.mul X X))) (K.mul b4 X)) b6)))))]

theorem sum_affine {L : Type} (M : CRing L) (a b ia : R) (hia : K.mul ia a = K.one) (els : List R) (hd : LibPoly.Dist els)
    (hall : ∀ z, z ∈ els) (G : R → L) :
    sum (toSemi M) G els = sum (toSemi M) (fun z => G (K.add (K.mul a z) b)) els := by
  have hinj : ∀ z z', z ∈ els → z' ∈ els → K.add (K.mul a z) b = K.add (K.mul a z') b → z = z' := fun z z' _ _ e => by
    have e2 : K.mul ia (K.add (K.mul a z) b) = K.mul ia (K.add (K.mul a z') b) := by rw [e]
    lib_lc K [e2, hia] [K.one, K.neg (K.add z (K.neg z'))]
  refine Eq.trans (LibCharOrth.sum_dist_eq M G els (els.map (fun z => K.add (K.mul a z) b)) hd
    (LibDist.dist_map _ els hd hinj) (fun z _ => by
      have e : z = K.add (K.mul a (K.mul ia (K.add z (K.neg b)))) b := by lib_lc K [hia] [K.neg (K.add z (K.neg b))]
      rw [e]; exact LibWeierCount.mem_map_of _ (hall _)) (fun z _ => hall z)) ?_
  exact sum_map (toSemi M) G _ els

/-- **Change of variables preserves the affine point count.** -/
theorem count_change (hv : K.mul v u = K.one) (els : List R) (hd : LibPoly.Dist els) (hall : ∀ z, z ∈ els) :
    sum (toSemi K) (fun x => sum (toSemi K) (fun y => indK (toSemi K) (decide (onW K (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s)) (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.neg (K.mul (K.mul (K.add K.one K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) r) r))) (K.mul (K.mul (K.add K.one K.one) s) t)) (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul u u) u) u) u) u) b6) (K.neg (K.mul r (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul u u) u) u) b4) (K.mul s (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.neg (K.mul (K.mul (K.add K.one K.one) r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.mul (K.add t (K.mul r s)) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) r) r))) (K.mul (K.mul (K.add K.one K.one) s) t))))) (K.neg (K.mul (K.mul r r) (K.add (K.add (K.add (K.mul (K.mul u u) b2) (K.mul s (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) r))) (K.mul s s))))) (K.neg (K.mul (K.mul r r) r))) (K.mul t (K.add (K.add (K.mul (K.mul (K.mul u u) u) b3) (K.neg (K.mul r (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s)))))) (K.neg (K.mul (K.add K.one K.one) t))))) (K.mul t t)) (K.mul (K.mul r t) (K.add (K.mul u b1) (K.neg (K.mul (K.add K.one K.one) s))))) x y))) els) els
      = sum (toSemi K) (fun X => sum (toSemi K) (fun Y => indK (toSemi K) (decide (onW K b1 b2 b3 b4 b6 X Y))) els) els := by
  have hu2 : K.mul (K.mul v v) (K.mul u u) = K.one := by lib_lc K [hv] [K.add (K.mul v u) K.one]
  have hu3 : K.mul (K.mul (K.mul v v) v) (K.mul (K.mul u u) u) = K.one := by
    lib_lc K [hv] [K.add (K.add (K.mul (K.mul v u) (K.mul v u)) (K.mul v u)) K.one]
  rw [sum_affine K K _ r _ hu2 els hd hall]
  apply sum_ext (toSemi K); intro X
  rw [sum_affine K K _ (K.add (K.mul s (K.mul (K.mul u u) X)) t) _ hu3 els hd hall]
  apply sum_ext (toSemi K); intro Y
  refine LibWeierCount.ind_iff K _ _ ⟨fun h => change_back K u v r s t b1 b2 b3 b4 b6 hv X Y ?_, fun h => ?_⟩
  · have e : K.add (K.mul (K.mul (K.mul u u) u) Y) (K.add (K.mul s (K.mul (K.mul u u) X)) t) = (K.add (K.add (K.mul (K.mul (K.mul u u) u) Y) (K.mul (K.mul s (K.mul u u)) X)) t) := by lib_ring
    have e' : K.add (K.mul (K.mul u u) X) r = (K.add (K.mul (K.mul u u) X) r) := rfl
    rw [e', e] at h; exact h
  · have e : K.add (K.mul (K.mul (K.mul u u) u) Y) (K.add (K.mul s (K.mul (K.mul u u) X)) t) = (K.add (K.add (K.mul (K.mul (K.mul u u) u) Y) (K.mul (K.mul s (K.mul u u)) X)) t) := by lib_ring
    rw [e]; exact LibWeierChange.change_on K u r s t b1 b2 b3 b4 b6 X Y h

end LibWeierChangeCount

#print axioms LibWeierChangeCount.change_back
#print axioms LibWeierChangeCount.count_change

#print axioms LibWeierChangeCount.sum_affine
