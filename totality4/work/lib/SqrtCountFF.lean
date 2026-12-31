/-
  lib/SqrtCountFF.lean — T46 shared library, cycle 252: number of square roots and point counts over a general finite field (in K, i.e. mod p).

  Finite field data (LibFFSum), q − 1 = n + 1 = 2h:
    two_ne        2 ≠ 0                         (q = 2h + 1 and q·1 = 0)
    sqrt_count    Σ_y [y² = c] = 1 + c^h
    point_count   Σ_x Σ_y [y² = f(x)] = q + Σ_x f(x)^h        (= Σ_x f(x)^h, q·1 = 0)
  (lib/SqrtCount handles ℤ/p with integer counts; here all finite field data such as 𝔽_{p²}, via EulerFF. Combined with LegHasse/QuartHasse gives #E mod p.)
  Lean 4 core only, no axioms.
-/
import lib.EulerFF2

namespace LibSqrtFF
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include h10 hq hn in
theorem two_ne : castN K 2 ≠ K.zero := fun e => by
  apply h10
  have : castN K (n + 2) = K.add (K.mul (castN K 2) (castN K h)) K.one := by
    rw [show n + 2 = 2 * h + 1 by rw [← hn], LibBinom.castN_add, LibFrob.castN_mul]; lib_ring
  rw [hq, e] at this; rw [this]; lib_ring

omit [DecidableEq R] in
theorem sum_addK {A : Type} (f g : A → R) (l : List A) :
    sum (toSemi K) (fun a => K.add (f a) (g a)) l = K.add (sum (toSemi K) f l) (sum (toSemi K) g l) :=
  sum_add (toSemi K) f g l

theorem ind_eq {a b : R} (e : a = b) (z : R) : indK (toSemi K) (decide (a = z)) = indK (toSemi K) (decide (b = z)) := by rw [e]

include hK h10 hd hall hlen hfer hq hn in
/-- **Σ_y [y² = c] = 1 + c^h.** -/
theorem sqrt_count (c : R) :
    sum (toSemi K) (fun y => indK (toSemi K) (decide (K.mul y y = c))) els = K.add K.one (pw K c h) := by
  have hh : ∃ d, h = d + 1 := by
    cases h with
    | zero => exact Nat.noConfusion hn
    | succ d => exact ⟨d, rfl⟩
  obtain ⟨d, hd'⟩ := hh
  by_cases hc : c = K.zero
  · -- y² = 0 ⇔ y = 0
    rw [sum_ext (toSemi K) _ (fun y => indK (toSemi K) (decide (y = K.zero))) (fun y => by
      by_cases hy : y = K.zero
      · rw [decide_eq_true hy, hc, decide_eq_true (show K.mul y y = K.zero by rw [hy]; lib_ring)]
      · rw [decide_eq_false hy, hc, decide_eq_false (fun e => by
          cases hK _ _ e with
          | inl e1 => exact hy e1
          | inr e2 => exact hy e2)])]
    rw [onehot_dist_K K K.zero els hd (hall _), hc, hd']
    show K.one = K.add K.one (K.mul (pw K K.zero d) K.zero); lib_ring
  · cases LibEulerFF.euler_pm K hK h10 n hfer h hn c hc with
    | inl e1 =>
      obtain ⟨b, hb⟩ := LibEulerFF.euler_hard K hK h10 els hd hall n hlen hfer h hn c e1
      have hb0 : b ≠ K.zero := fun e => hc (by rw [← hb, e]; lib_ring)
      have hbb : b ≠ K.neg b := fun e => by
        have : K.mul (castN K 2) b = K.zero := by
          have t : K.mul (castN K 2) b = K.add b (K.neg (K.neg b)) := by lib_ring
          rw [t, ← e]; lib_ring
        cases hK _ _ this with
        | inl e2 => exact two_ne K h10 n hq h hn e2
        | inr e2 => exact hb0 e2
      rw [sum_ext (toSemi K) _ (fun y => K.add (indK (toSemi K) (decide (y = b))) (indK (toSemi K) (decide (y = K.neg b))))
        (fun y => by
          by_cases y1 : y = b
          · rw [decide_eq_true (show K.mul y y = c by rw [y1, hb]), decide_eq_true y1,
              decide_eq_false (show y ≠ K.neg b by rw [y1]; exact hbb)]
            show K.one = K.add K.one K.zero; lib_ring
          · by_cases y2 : y = K.neg b
            · rw [decide_eq_true (show K.mul y y = c by rw [y2, ← hb]; lib_ring), decide_eq_false y1, decide_eq_true y2]
              show K.one = K.add K.zero K.one; lib_ring
            · rw [decide_eq_false y1, decide_eq_false y2, decide_eq_false (fun e => by
                cases LibEulerFF.sq_eq K hK y b (show K.mul y y = K.mul b b by rw [e, hb]) with
                | inl e3 => exact y1 e3
                | inr e3 => exact y2 e3)]
              show K.zero = K.add K.zero K.zero; lib_ring),
        sum_addK K, show sum (toSemi K) (fun y => indK (toSemi K) (decide (y = b))) els = K.one from onehot_dist_K K b els hd (hall _),
        show sum (toSemi K) (fun y => indK (toSemi K) (decide (y = K.neg b))) els = K.one from onehot_dist_K K (K.neg b) els hd (hall _), e1]
    | inr e2 =>
      rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun y => by
        rw [decide_eq_false (fun e => by
          have hy0 : y ≠ K.zero := fun e0 => hc (by rw [← e, e0]; lib_ring)
          have := LibEulerFF.euler_sq K n hfer h hn y hy0
          rw [e, e2] at this
          exact LibEulerFF2.neg_ne_one K hK h10 els hd hall n hlen hfer h hn this)]; rfl),
        show sum (toSemi K) (fun _ => K.zero) els = K.zero from sum_zero (toSemi K) _, e2]
      lib_ring

include hK h10 hd hall hlen hfer hq hn in
/-- **Point count:** Σ_x Σ_y [y² = f(x)] = Σ_x f(x)^h  (in K; q·1 = 0). -/
theorem point_count (f : R → R) :
    sum (toSemi K) (fun x => sum (toSemi K) (fun y => indK (toSemi K) (decide (K.mul y y = f x))) els) els
      = sum (toSemi K) (fun x => pw K (f x) h) els := by
  rw [sum_ext (toSemi K) _ _ (fun x => sqrt_count K hK h10 els hd hall n hlen hfer hq h hn (f x)), sum_addK K]
  have h1 : sum (toSemi K) (fun _ => K.one) els = K.zero := by
    have := powsum_zero_k K els n hlen hq
    exact this
  rw [h1]; lib_ring

end LibSqrtFF

#print axioms LibSqrtFF.two_ne
#print axioms LibSqrtFF.sqrt_count
#print axioms LibSqrtFF.point_count

#print axioms LibSqrtFF.sum_addK
#print axioms LibSqrtFF.ind_eq
