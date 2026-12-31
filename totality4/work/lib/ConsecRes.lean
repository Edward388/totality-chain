/-
  lib/ConsecRes.lean — T46 shared library, cycle 383 (G57): number of consecutive quadratic residues.

  Finite field data, q − 1 = n + 1 = 2h, integer-valued χ, 2 invertible:
    total       Σ_x (1 + χ(x))(1 + χ(x + 1)) = q − 1
    pt          (1 + χ(x))(1 + χ(x+1)) = 4[χ(x) = χ(x+1) = 1] + 2[x = 0] + (1 + χ(−1))[x = −1]
    consec      4·#{x : χ(x) = χ(x + 1) = 1} = q − 4 − χ(−1)
  (ChiShift.corr, QuadCharMul.chi_sum, reindexing by a shift.)
  Lean 4 core only, no axioms.
-/
import lib.HSGeom

namespace LibConsecRes
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)

omit [DecidableEq R] in
theorem smul (l : List R) (c : Int) (f : R → Int) :
    sum (toSemi LibInt.intR) (fun x => Int.mul c (f x)) l = Int.mul c (sum (toSemi LibInt.intR) f l) :=
  (mul_sum (toSemi LibInt.intR) c f l).symm

theorem chi_zero (h : Nat) : chi K h K.zero = 0 := by
  unfold chi; rw [decide_eq_true rfl]; rfl

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
theorem total (u : R) (hu : K.mul (K.add K.one K.one) u = K.one) :
    sum (toSemi LibInt.intR) (fun x => Int.mul (Int.add 1 (chi K h x)) (Int.add 1 (chi K h (K.add x K.one)))) els
      = Int.ofNat (n + 1) := by
  rw [sum_ext (toSemi LibInt.intR) _ (fun x => Int.add (Int.add (Int.add 1 (chi K h x)) (chi K h (K.add x K.one)))
      (chi K h x * chi K h (K.add x K.one))) (fun x => by
    generalize chi K h x = a; generalize chi K h (K.add x K.one) = b
    show (1 + a) * (1 + b) = 1 + a + b + a * b; lib_int)]
  rw [LibConicZ.sadd, LibConicZ.sadd, LibConicZ.sadd, LibQuadPolyChi.sum_one_int, hlen,
    chi_sum K hK h10 els hd hall n hlen hfer h hn,
    LibChiShift.corr K hK h10 els hd hall n hlen hfer hq h hn u K.one hu h10]
  have hs : sum (toSemi LibInt.intR) (fun x => chi K h (K.add x K.one)) els = 0 := by
    rw [reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
      (fun t => K.add t K.one) (fun t => K.add t (K.neg K.one)) (fun x => by lib_ring) (fun x => by lib_ring)
      (fun y => chi K h y)]
    exact chi_sum K hK h10 els hd hall n hlen hfer h hn
  rw [hs]
  show Int.ofNat (n + 2) + 0 + 0 + -1 = Int.ofNat (n + 1); lib_int

include hK h10 hd hall hlen hfer hn in
theorem pt (x : R) :
    Int.mul (Int.add 1 (chi K h x)) (Int.add 1 (chi K h (K.add x K.one)))
      = Int.add (Int.add (Int.mul 4 (indI (decide (chi K h x = 1) && decide (chi K h (K.add x K.one) = 1))))
          (Int.mul 2 (indI (decide (x = K.zero)))))
          (Int.mul (Int.add 1 (chi K h (K.neg K.one))) (indI (decide (x = K.neg K.one)))) := by
  have h01 : K.zero ≠ K.neg K.one := fun e => h10 (by
    rw [show K.one = K.neg (K.neg K.one) by lib_ring, ← e]; lib_ring)
  generalize hz : chi K h (K.neg K.one) = z
  by_cases hx : x = K.zero
  · subst hx
    rw [decide_eq_true (rfl : K.zero = K.zero), decide_eq_false h01]
    rw [chi_zero, show K.add K.zero K.one = K.one by lib_ring, LibChiShift.chi_one K h10 h]
    rw [decide_eq_false (by decide : (0 : Int) ≠ 1)]
    show (1 + 0) * (1 + 1) = 4 * 0 + 2 * 1 + (1 + z) * 0; lib_int
  by_cases hm : x = K.neg K.one
  · subst hm
    rw [decide_eq_false hx, decide_eq_true (rfl : K.neg K.one = K.neg K.one)]
    rw [show K.add (K.neg K.one) K.one = K.zero by lib_ring, chi_zero, hz]
    rw [decide_eq_false (by decide : (0 : Int) ≠ 1), Bool.and_false]
    show (1 + z) * (1 + 0) = 4 * 0 + 2 * 0 + (1 + z) * 1; lib_int
  have hx1 : K.add x K.one ≠ K.zero := fun e => hm (by
    rw [show x = K.add (K.add x K.one) (K.neg K.one) by lib_ring, e]; lib_ring)
  rw [decide_eq_false hx, decide_eq_false hm]
  rcases chi_val K hK h10 els hd hall n hlen hfer h hn x hx with ⟨_, cx⟩ | ⟨_, cx⟩ <;>
  rcases chi_val K hK h10 els hd hall n hlen hfer h hn (K.add x K.one) hx1 with ⟨_, cy⟩ | ⟨_, cy⟩ <;>
  rw [cx, cy]
  · show (1 + 1) * (1 + 1) = 4 * indI (decide ((1 : Int) = 1) && decide ((1 : Int) = 1)) + 2 * 0 + (1 + z) * 0
    rw [decide_eq_true rfl]
    show (1 + 1) * (1 + 1) = 4 * 1 + 2 * 0 + (1 + z) * 0; lib_int
  · show (1 + 1) * (1 + -1) = 4 * indI (decide ((1 : Int) = 1) && decide ((-1 : Int) = 1)) + 2 * 0 + (1 + z) * 0
    rw [decide_eq_false (by decide : (-1 : Int) ≠ 1), Bool.and_false]
    show (1 + 1) * (1 + -1) = 4 * 0 + 2 * 0 + (1 + z) * 0; lib_int
  · show (1 + -1) * (1 + 1) = 4 * indI (decide ((-1 : Int) = 1) && decide ((1 : Int) = 1)) + 2 * 0 + (1 + z) * 0
    rw [decide_eq_false (by decide : (-1 : Int) ≠ 1)]
    show (1 + -1) * (1 + 1) = 4 * 0 + 2 * 0 + (1 + z) * 0; lib_int
  · show (1 + -1) * (1 + -1) = 4 * indI (decide ((-1 : Int) = 1) && decide ((-1 : Int) = 1)) + 2 * 0 + (1 + z) * 0
    rw [decide_eq_false (by decide : (-1 : Int) ≠ 1)]
    show (1 + -1) * (1 + -1) = 4 * 0 + 2 * 0 + (1 + z) * 0; lib_int

include hK h10 hd hall hlen hfer hq hn in
/-- **4·#{x : χ(x) = χ(x+1) = 1} = q − 4 − χ(−1).** -/
theorem consec (u : R) (hu : K.mul (K.add K.one K.one) u = K.one) :
    Int.mul 4 (Int.ofNat (filt (fun x => decide (chi K h x = 1) && decide (chi K h (K.add x K.one) = 1)) els).length)
      = Int.ofNat (n + 2) - 4 - chi K h (K.neg K.one) := by
  have e := total K hK h10 els hd hall n hlen hfer hq h hn u hu
  rw [sum_ext (toSemi LibInt.intR) _ _ (pt K hK h10 els hd hall n hlen hfer h hn), LibConicZ.sadd, LibConicZ.sadd,
    smul, smul, smul, sum_indI] at e
  have o1 : sum (toSemi LibInt.intR) (fun a => indI (decide (a = K.zero))) els = 1 :=
    LibCharOrth.onehot_of_dist LibInt.intR K.zero els hd (hall _)
  have o2 : sum (toSemi LibInt.intR) (fun a => indI (decide (a = K.neg K.one))) els = 1 :=
    LibCharOrth.onehot_of_dist LibInt.intR (K.neg K.one) els hd (hall _)
  rw [o1, o2] at e
  generalize Int.ofNat (filt (fun x => decide (chi K h x = 1) && decide (chi K h (K.add x K.one) = 1)) els).length = N at e ⊢
  generalize chi K h (K.neg K.one) = z at e ⊢
  have e' : 4 * N + 2 * 1 + (1 + z) * 1 = Int.ofNat (n + 1) := e
  show 4 * N = Int.ofNat (n + 2) - 4 - z
  have : Int.ofNat (n + 2) = Int.ofNat (n + 1) + 1 := rfl
  rw [this, ← e']; lib_int

end LibConsecRes

#print axioms LibConsecRes.total
#print axioms LibConsecRes.pt
#print axioms LibConsecRes.consec

#print axioms LibConsecRes.smul
#print axioms LibConsecRes.chi_zero
