/-
  lib/ChiPairs.lean — T46 shared library, cycle 391 (G63): the four counts of quadratic character pairs.

  Finite field data, q − 1 = n + 1 = 2h, integer χ, 2 invertible, ε, δ ∈ {1, −1}:
    core       a, b, ε, δ = ±1 ⇒ (1 + εa)(1 + δb) = 4[a = ε][b = δ]
    total2     Σ_x (1 + εχ(x))(1 + δχ(x+1)) = q − εδ
    count4     4·#{x : χ(x) = ε, χ(x+1) = δ} = q − 2 − δ − εδ − εχ(−1)
  (For ε = δ = 1 this is ConsecRes.consec.)
  Lean 4 core only, no axioms.
-/
import lib.CircDiag

namespace LibChiPairs
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul LibConsecRes

theorem core (a b e d : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = -1) :
    (1 + e * a) * (1 + d * b) = 4 * indI (decide (a = e) && decide (b = d)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

theorem strip (A B C D : Int) (h : A = B) : A = B + C * 0 + D * 0 := by rw [h]; lib_int

theorem strip1 (A B C D : Int) (h : A = B + C) : A = B + C + D * 0 := by rw [h]; lib_int

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
theorem total2 (u : R) (hu : K.mul (K.add K.one K.one) u = K.one) (e d : Int) :
    sum (toSemi LibInt.intR) (fun x => (1 + e * chi K h x) * (1 + d * chi K h (K.add x K.one))) els
      = Int.ofNat (n + 2) - e * d := by
  rw [sum_ext (toSemi LibInt.intR) _ (fun x => Int.add (Int.add (Int.add 1 (Int.mul e (chi K h x)))
      (Int.mul d (chi K h (K.add x K.one)))) (Int.mul (e * d) (chi K h x * chi K h (K.add x K.one)))) (fun x => by
    generalize chi K h x = a; generalize chi K h (K.add x K.one) = b
    show (1 + e * a) * (1 + d * b) = 1 + e * a + d * b + e * d * (a * b); lib_int)]
  rw [LibConicZ.sadd, LibConicZ.sadd, LibConicZ.sadd, LibQuadPolyChi.sum_one_int, hlen, smul, smul, smul,
    chi_sum K hK h10 els hd hall n hlen hfer h hn,
    LibChiShift.corr K hK h10 els hd hall n hlen hfer hq h hn u K.one hu h10]
  have hs : sum (toSemi LibInt.intR) (fun x => chi K h (K.add x K.one)) els = 0 := by
    rw [reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z))
      (fun t => K.add t K.one) (fun t => K.add t (K.neg K.one)) (fun x => by lib_ring) (fun x => by lib_ring)
      (fun y => chi K h y)]
    exact chi_sum K hK h10 els hd hall n hlen hfer h hn
  rw [hs]
  show Int.ofNat (n + 2) + e * 0 + d * 0 + e * d * -1 = Int.ofNat (n + 2) - e * d; lib_int

include hK h10 hd hall hlen hfer hn in
theorem pt2 (e d : Int) (he : e = 1 ∨ e = -1) (hdd : d = 1 ∨ d = -1) (x : R) :
    (1 + e * chi K h x) * (1 + d * chi K h (K.add x K.one))
      = 4 * indI (decide (chi K h x = e) && decide (chi K h (K.add x K.one) = d))
        + (1 + d) * indI (decide (x = K.zero)) + (1 + e * chi K h (K.neg K.one)) * indI (decide (x = K.neg K.one)) := by
  have h01 : K.zero ≠ K.neg K.one := fun e => h10 (by
    rw [show K.one = K.neg (K.neg K.one) by lib_ring, ← e]; lib_ring)
  by_cases hx : x = K.zero
  · subst hx
    rw [decide_eq_true (rfl : K.zero = K.zero), decide_eq_false h01]
    rw [chi_zero, show K.add K.zero K.one = K.one by lib_ring, LibChiShift.chi_one K h10 h]
    refine strip1 _ _ _ _ ?_
    rcases he with rfl | rfl <;> rcases hdd with rfl | rfl <;> decide
  by_cases hm : x = K.neg K.one
  · subst hm
    rw [decide_eq_false hx, decide_eq_true (rfl : K.neg K.one = K.neg K.one)]
    rw [show K.add (K.neg K.one) K.one = K.zero by lib_ring, chi_zero]
    have hd0 : decide ((0 : Int) = d) = false := by rcases hdd with rfl | rfl <;> rfl
    rw [hd0, Bool.and_false]
    generalize chi K h (K.neg K.one) = z
    show (1 + e * z) * (1 + d * 0) = 4 * 0 + (1 + d) * 0 + (1 + e * z) * 1; lib_int
  have hx1 : K.add x K.one ≠ K.zero := fun e => hm (by
    rw [show x = K.add (K.add x K.one) (K.neg K.one) by lib_ring, e]; lib_ring)
  rw [decide_eq_false hx, decide_eq_false hm]
  refine strip _ _ _ _ ?_
  have ca : chi K h x = 1 ∨ chi K h x = -1 := by
    rcases chi_val K hK h10 els hd hall n hlen hfer h hn x hx with ⟨_, c⟩ | ⟨_, c⟩
    · exact Or.inl c
    · exact Or.inr c
  have cb : chi K h (K.add x K.one) = 1 ∨ chi K h (K.add x K.one) = -1 := by
    rcases chi_val K hK h10 els hd hall n hlen hfer h hn (K.add x K.one) hx1 with ⟨_, c⟩ | ⟨_, c⟩
    · exact Or.inl c
    · exact Or.inr c
  exact core _ _ e d ca cb he hdd

include hK h10 hd hall hlen hfer hq hn in
/-- **4·#{x : χ(x) = ε, χ(x+1) = δ} = q − 2 − δ − εδ − εχ(−1).** -/
theorem count4 (u : R) (hu : K.mul (K.add K.one K.one) u = K.one) (e d : Int) (he : e = 1 ∨ e = -1) (hdd : d = 1 ∨ d = -1) :
    4 * Int.ofNat (filt (fun x => decide (chi K h x = e) && decide (chi K h (K.add x K.one) = d)) els).length
      = Int.ofNat (n + 2) - 2 - d - e * d - e * chi K h (K.neg K.one) := by
  have t := total2 K hK h10 els hd hall n hlen hfer hq h hn u hu e d
  rw [sum_ext (toSemi LibInt.intR) _ _ (pt2 K hK h10 els hd hall n hlen hfer h hn e d he hdd)] at t
  let A : R → Int := fun x => 4 * indI (decide (chi K h x = e) && decide (chi K h (K.add x K.one) = d))
  let B : R → Int := fun x => (1 + d) * indI (decide (x = K.zero))
  let C : R → Int := fun x => (1 + e * chi K h (K.neg K.one)) * indI (decide (x = K.neg K.one))
  have s1 : sum (toSemi LibInt.intR) (fun x => A x + B x + C x) els
      = sum (toSemi LibInt.intR) (fun x => A x + B x) els + sum (toSemi LibInt.intR) C els := LibConicZ.sadd els _ _
  have s2 : sum (toSemi LibInt.intR) (fun x => A x + B x) els
      = sum (toSemi LibInt.intR) A els + sum (toSemi LibInt.intR) B els := LibConicZ.sadd els _ _
  have sA : sum (toSemi LibInt.intR) A els
      = 4 * sum (toSemi LibInt.intR) (fun x => indI (decide (chi K h x = e) && decide (chi K h (K.add x K.one) = d))) els :=
    smul els 4 _
  have sB : sum (toSemi LibInt.intR) B els = (1 + d) * sum (toSemi LibInt.intR) (fun x => indI (decide (x = K.zero))) els :=
    smul els _ _
  have sC : sum (toSemi LibInt.intR) C els
      = (1 + e * chi K h (K.neg K.one)) * sum (toSemi LibInt.intR) (fun x => indI (decide (x = K.neg K.one))) els :=
    smul els _ _
  have t2 := t
  rw [s1, s2, sA, sB, sC, sum_indI] at t2
  have o1 : sum (toSemi LibInt.intR) (fun a => indI (decide (a = K.zero))) els = 1 :=
    LibCharOrth.onehot_of_dist LibInt.intR K.zero els hd (hall _)
  have o2 : sum (toSemi LibInt.intR) (fun a => indI (decide (a = K.neg K.one))) els = 1 :=
    LibCharOrth.onehot_of_dist LibInt.intR (K.neg K.one) els hd (hall _)
  rw [o1, o2] at t2
  generalize Int.ofNat (filt (fun x => decide (chi K h x = e) && decide (chi K h (K.add x K.one) = d)) els).length = N at t2 ⊢
  generalize chi K h (K.neg K.one) = z at t2 ⊢
  have t3 : 4 * N + (1 + d) * 1 + (1 + e * z) * 1 = Int.ofNat (n + 2) - e * d := t2
  rw [show Int.ofNat (n + 2) - 2 - d - e * d - e * z = (Int.ofNat (n + 2) - e * d) - (1 + d) * 1 - (1 + e * z) * 1 by lib_int,
    ← t3]
  lib_int

end LibChiPairs

#print axioms LibChiPairs.core
#print axioms LibChiPairs.total2
#print axioms LibChiPairs.pt2
#print axioms LibChiPairs.count4

#print axioms LibChiPairs.strip
#print axioms LibChiPairs.strip1
