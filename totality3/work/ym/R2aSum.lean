/-
  ym/R2aSum — T45, G56e-4b5 [T1] (R2a-2): geometric sums of polynomials in the index with nonnegative coefficients.
  For Cs = [c₀, …, c_L] (Horner value hsum Cs I = c₀ + I·(c₁ + I·(…))), u = 1 − w, 0 ≤ w ≤ 1, all c_j ≥ 0:
      msum   u^{len Cs}·u^{a₀}·Σ_{i<n} w^i·i^{a₀}·hsum Cs i  ≤  bnd Cs a₀ = Σ_j (a₀ + j)!·c_j·u^{len Cs − 1 − j}
  (from MomentI.moment, (1 − w)^{a+1}·Σ w^i i^a ≤ a!).  Lean 4 core only, no axioms.
-/
import ym.MomentI

namespace R2aSum

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- c₀ + I·(c₁ + I·(…)) -/
def hsum : List R → R → R
  | [], _ => K.zero
  | c :: r, I => K.add c (K.mul I (hsum r I))

/-- Σ_j (a₀ + j)!·c_j·u^{len − 1 − j} -/
def bnd (u : R) : List R → Nat → R
  | [], _ => K.zero
  | c :: r, a => K.add (K.mul (cN K (MomentI.fct a)) (K.mul c (pwR K u r.length))) (bnd u r (a + 1))

def allNN : List R → Prop
  | [] => True
  | c :: r => O.le K.zero c ∧ allNN r

theorem allNN_nil : allNN K O [] := trivial

theorem allNN_cons (c : R) (r : List R) (h : O.le K.zero c) (hr : allNN K O r) : allNN K O (c :: r) := And.intro h hr

theorem msum (h1 : O.le K.zero K.one) (w : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (n : Nat) :
    ∀ (Cs : List R) (a : Nat), allNN K O Cs →
    O.le (K.mul (pwR K (K.add K.one (K.neg w)) Cs.length) (K.mul (pwR K (K.add K.one (K.neg w)) a)
      (sumN K (fun i => K.mul (pwR K w i) (K.mul (pwR K (cN K i) a) (hsum K Cs (cN K i)))) n)))
      (bnd K (K.add K.one (K.neg w)) Cs a)
  | [], a, _ => by
    have e : sumN K (fun i => K.mul (pwR K w i) (K.mul (pwR K (cN K i) a) (hsum K [] (cN K i)))) n
        = sumN K (fun _ => K.zero) n := sumN_ext K _ _ (fun i => by show K.mul _ (K.mul _ K.zero) = K.zero; lib_ring) n
    have z : ∀ m, sumN K (fun _ => K.zero) m = K.zero := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => show K.add (sumN K (fun _ => K.zero) m) K.zero = K.zero; rw [ih]; lib_ring
    rw [e, z n]
    exact N0Close.le_eq K O _ _ (by show _ = K.zero; lib_ring)
  | c :: r, a, hc => by
    have hc' : O.le K.zero c ∧ allNN K O r := hc
    have ih := msum h1 w hw0 hw1 n r (a + 1) hc'.2
    have mo := MomentI.moment K O h1 w hw0 hw1 a n
    have hu := NegBin.pw_nn K O _ (BDom.subNN K O _ _ hw1) h1 r.length
    have k0 := O.mul_nonneg _ _ hc'.1 hu
    have t1 := PolyMono.mul_le_left K O _ _ _ k0 mo
    have e : sumN K (fun i => K.mul (pwR K w i) (K.mul (pwR K (cN K i) a) (hsum K (c :: r) (cN K i)))) n
        = K.add (K.mul c (sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) a)) n))
            (sumN K (fun i => K.mul (pwR K w i) (K.mul (pwR K (cN K i) (a + 1)) (hsum K r (cN K i)))) n) := by
      rw [← sumN_mul, ← sumN_add]
      apply sumN_ext
      intro i
      show K.mul (pwR K w i) (K.mul (pwR K (cN K i) a) (K.add c (K.mul (cN K i) (hsum K r (cN K i))))) =
        K.add (K.mul c (K.mul (pwR K w i) (pwR K (cN K i) a)))
          (K.mul (pwR K w i) (K.mul (K.mul (pwR K (cN K i) a) (cN K i)) (hsum K r (cN K i))))
      generalize pwR K w i = p
      generalize pwR K (cN K i) a = s
      generalize hsum K r (cN K i) = h
      generalize cN K i = I
      lib_ring
    rw [e]
    show O.le (K.mul (K.mul (pwR K (K.add K.one (K.neg w)) r.length) (K.add K.one (K.neg w)))
        (K.mul (pwR K (K.add K.one (K.neg w)) a) (K.add (K.mul c (sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) a)) n))
          (sumN K (fun i => K.mul (pwR K w i) (K.mul (pwR K (cN K i) (a + 1)) (hsum K r (cN K i)))) n))))
      (K.add (K.mul (cN K (MomentI.fct a)) (K.mul c (pwR K (K.add K.one (K.neg w)) r.length)))
        (bnd K (K.add K.one (K.neg w)) r (a + 1)))
    have ih' : O.le (K.mul (pwR K (K.add K.one (K.neg w)) r.length)
        (K.mul (K.mul (pwR K (K.add K.one (K.neg w)) a) (K.add K.one (K.neg w)))
          (sumN K (fun i => K.mul (pwR K w i) (K.mul (pwR K (cN K i) (a + 1)) (hsum K r (cN K i)))) n)))
        (bnd K (K.add K.one (K.neg w)) r (a + 1)) := ih
    have s := O.add_le_add _ _ _ _ t1 ih'
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · show _ = K.add (K.mul (K.mul c (pwR K (K.add K.one (K.neg w)) r.length))
          (K.mul (K.mul (pwR K (K.add K.one (K.neg w)) a) (K.add K.one (K.neg w)))
            (sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) a)) n))) _
      generalize sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) a)) n = S
      generalize sumN K (fun i => K.mul (pwR K w i) (K.mul (pwR K (cN K i) (a + 1)) (hsum K r (cN K i)))) n = T
      generalize pwR K (K.add K.one (K.neg w)) r.length = U
      generalize pwR K (K.add K.one (K.neg w)) a = V
      lib_ring
    · generalize bnd K (K.add K.one (K.neg w)) r (a + 1) = B
      generalize pwR K (K.add K.one (K.neg w)) r.length = U
      generalize cN K (MomentI.fct a) = F
      lib_ring

end R2aSum

#print axioms R2aSum.allNN_nil
#print axioms R2aSum.allNN_cons
#print axioms R2aSum.msum
