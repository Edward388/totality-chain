/-
  lib/QuadRoots.lean — T46 shared library, cycle 369 (G45): number of roots of a quadratic equation.

  Finite field data, q − 1 = n + 1 = 2h, integer χ, (2a)u = 1:
    root_count   #{x : ax² + bx + c = 0} = 1 + χ(b² − 4ac)
  (a((x+bu)² + e) via QuadPolyChi.complete_sq; the shift x ↦ x + bu is a reindexing, −e = (b² − 4ac)u².)
  Lean 4 core only, no axioms.
-/
import lib.QuadPolyChi

namespace LibQuadRoots
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **(2a)u = 1 ⇒ #{x : ax² + bx + c = 0} = 1 + χ(b² − 4ac).** -/
theorem root_count (a b c u : R) (hu : K.mul (K.add a a) u = K.one) :
    Int.ofNat (filt (fun x => decide (K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c = K.zero)) els).length
      = 1 + chi K h (K.add (K.mul b b) (K.neg (K.mul (K.add (K.add a a) (K.add a a)) c))) := by
  have ha : a ≠ K.zero := fun e => h10 (by rw [← hu, e]; lib_ring)
  have hu0 : u ≠ K.zero := fun e => h10 (by rw [← hu, e]; lib_ring)
  let s := K.mul b u
  let t := K.add (K.mul s s) (K.neg (K.mul (K.add c c) u))
  have pt : ∀ x, indI (decide (K.add (K.add (K.mul a (K.mul x x)) (K.mul b x)) c = K.zero))
      = indI (decide (K.mul (K.add x s) (K.add x s) = t)) := by
    intro x
    rw [LibQuadPolyChi.complete_sq K a b c u hu x]
    apply congrArg indI
    apply LibGS.decide_congr
    · intro e
      cases hK _ _ e with
      | inl e1 => exact absurd e1 ha
      | inr e2 =>
        have : K.mul (K.add x s) (K.add x s)
            = K.add (K.add (K.mul (K.add x s) (K.add x s))
                (K.add (K.mul (K.add c c) u) (K.neg (K.mul (K.mul b u) (K.mul b u))))) t := by
          show _ = K.add (K.add (K.mul (K.add x s) (K.add x s))
                (K.add (K.mul (K.add c c) u) (K.neg (K.mul (K.mul b u) (K.mul b u)))))
                (K.add (K.mul (K.mul b u) (K.mul b u)) (K.neg (K.mul (K.add c c) u)))
          lib_ring
        rw [this, e2]; lib_ring
    · intro e
      show K.mul a (K.add (K.mul (K.add x s) (K.add x s))
          (K.add (K.mul (K.add c c) u) (K.neg (K.mul (K.mul b u) (K.mul b u))))) = K.zero
      rw [e]
      show K.mul a (K.add (K.add (K.mul (K.mul b u) (K.mul b u)) (K.neg (K.mul (K.add c c) u)))
          (K.add (K.mul (K.add c c) u) (K.neg (K.mul (K.mul b u) (K.mul b u))))) = K.zero
      lib_ring
  rw [← sum_indI, sum_ext (toSemi LibInt.intR) _ _ pt]
  have e2 := reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
    (fun x => K.add x s) (fun x => K.add x (K.neg s)) (fun x => by lib_ring) (fun x => by lib_ring)
    (fun y => indI (decide (K.mul y y = t)))
  rw [e2, sum_indI]
  have hc := sqrt_count_Z K hK h10 els hd hall n hlen hfer hq h hn t
  unfold cntSq at hc
  rw [hc]
  have ht : t = K.mul (K.add (K.mul b b) (K.neg (K.mul (K.add (K.add a a) (K.add a a)) c))) (K.mul u u) := by
    have e3 : K.mul (K.add (K.mul b b) (K.neg (K.mul (K.add (K.add a a) (K.add a a)) c))) (K.mul u u)
        = K.add (K.mul (K.mul b u) (K.mul b u)) (K.neg (K.mul (K.mul (K.add c c) u) (K.mul (K.add a a) u))) := by
      lib_ring
    rw [e3, hu]
    show K.add (K.mul (K.mul b u) (K.mul b u)) (K.neg (K.mul (K.add c c) u)) = _
    lib_ring
  rw [ht, chi_mul K hK h10 els hd hall n hlen hfer h hn, chi_sq K n hfer h hn u hu0 hK]
  generalize chi K h _ = z
  show 1 + z * 1 = 1 + z; lib_int

end LibQuadRoots

#print axioms LibQuadRoots.root_count
