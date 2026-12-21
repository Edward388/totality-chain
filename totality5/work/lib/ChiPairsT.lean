/-
  lib/ChiPairsT.lean — T46 shared library, cycle 396 (G67): number of character pairs with shift t.

  Finite field data, q − 1 = n + 1 = 2h, integer-valued χ, 2 invertible, tw = 1, ε, δ = ±1, τ = χ(t):
    dec_scale   τ = ±1 ⇒ [τa = ε] = [a = ετ]
    rescale     #{χ(x) = ε, χ(x+t) = δ} = #{χ(y) = ετ, χ(y+1) = δτ}      (x = ty)
    count_t     4·#{x : χ(x) = ε, χ(x+t) = δ} = q − 2 − δτ − εδ − ετχ(−1)
  (ChiPairs.count4 with ετ, δτ.)
  Lean 4 core only, no axioms.
-/
import lib.TridiagEig

namespace LibChiPairsT
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

theorem dec_scale (τ a e : Int) (hτ : τ = 1 ∨ τ = -1) : decide (τ * a = e) = decide (a = e * τ) := by
  rcases hτ with rfl | rfl
  · exact LibGS.decide_congr (fun h => by rw [← h]; lib_int) (fun h => by rw [h]; lib_int)
  · exact LibGS.decide_congr (fun h => by rw [← h]; lib_int) (fun h => by rw [h]; lib_int)

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hn in
theorem rescale (t w : R) (htw : K.mul t w = K.one) (e d : Int) :
    Int.ofNat (filt (fun x => decide (chi K h x = e) && decide (chi K h (K.add x t) = d)) els).length
      = Int.ofNat (filt (fun y => decide (chi K h y = e * chi K h t) && decide (chi K h (K.add y K.one) = d * chi K h t)) els).length := by
  have ht : t ≠ K.zero := fun e0 => h10 (by rw [← htw, e0]; lib_ring)
  have hτ : chi K h t = 1 ∨ chi K h t = -1 := by
    rcases chi_val K hK h10 els hd hall n hlen hfer h hn t ht with ⟨_, c⟩ | ⟨_, c⟩
    · exact Or.inl c
    · exact Or.inr c
  rw [← sum_indI, ← sum_indI]
  rw [← reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
    (fun y => K.mul t y) (fun x => K.mul w x)
    (fun x => by rw [show K.mul t (K.mul w x) = K.mul (K.mul t w) x by lib_ring, htw]; lib_ring)
    (fun x => by rw [show K.mul w (K.mul t x) = K.mul (K.mul t w) x by lib_ring, htw]; lib_ring)
    (fun x => indI (decide (chi K h x = e) && decide (chi K h (K.add x t) = d)))]
  apply sum_ext (toSemi LibInt.intR); intro y
  show indI (decide (chi K h (K.mul t y) = e) && decide (chi K h (K.add (K.mul t y) t) = d)) = _
  rw [show K.add (K.mul t y) t = K.mul t (K.add y K.one) by lib_ring,
    chi_mul K hK h10 els hd hall n hlen hfer h hn, chi_mul K hK h10 els hd hall n hlen hfer h hn,
    dec_scale _ _ _ hτ, dec_scale _ _ _ hτ]

include hK h10 hd hall hlen hfer hq hn in
/-- **4·#{χ(x) = ε, χ(x+t) = δ} = q − 2 − δχ(t) − εδ − εχ(t)χ(−1).** -/
theorem count_t (u t w : R) (hu : K.mul (K.add K.one K.one) u = K.one) (htw : K.mul t w = K.one)
    (e d : Int) (he : e = 1 ∨ e = -1) (hdd : d = 1 ∨ d = -1) :
    4 * Int.ofNat (filt (fun x => decide (chi K h x = e) && decide (chi K h (K.add x t) = d)) els).length
      = Int.ofNat (n + 2) - 2 - d * chi K h t - e * d - e * chi K h t * chi K h (K.neg K.one) := by
  have ht : t ≠ K.zero := fun e0 => h10 (by rw [← htw, e0]; lib_ring)
  have hτ : chi K h t = 1 ∨ chi K h t = -1 := by
    rcases chi_val K hK h10 els hd hall n hlen hfer h hn t ht with ⟨_, c⟩ | ⟨_, c⟩
    · exact Or.inl c
    · exact Or.inr c
  rw [rescale K hK h10 els hd hall n hlen hfer h hn t w htw e d]
  have pm : ∀ a b : Int, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (a * b = 1 ∨ a * b = -1) := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  rw [LibChiPairs.count4 K hK h10 els hd hall n hlen hfer hq h hn u hu (e * chi K h t) (d * chi K h t)
    (pm _ _ he hτ) (pm _ _ hdd hτ)]
  generalize chi K h (K.neg K.one) = z
  rcases hτ with hτ | hτ <;> rw [hτ] <;> lib_int

end LibChiPairsT

#print axioms LibChiPairsT.dec_scale
#print axioms LibChiPairsT.rescale
#print axioms LibChiPairsT.count_t
