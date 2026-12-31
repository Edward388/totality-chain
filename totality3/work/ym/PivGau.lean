/-
  ym/PivGau — T45, CL1-b3 (Band0, region of BandP, step 47m-15c): Gaussian weights by pivots, without modes.
  A quadratic form in n variables, by completing the squares, is Σ p_i |x_i − a_i(later variables)|² (ym/RingDet does this for a closed chain).  J is a sum over one
  variable: monotone and homogeneous.  g p x is the weight of one variable with the pivot p.
    JJ, Wt    the sum over n variables one after the other, and the product of the weights
    up, dn    **J J(W) ≤ ∏ G(p_i), and ≥ ∏ H(p_i)**, if G p and H p bound the sum of one shifted weight from above and from below, for every shift
    ratio     **if lo ≤ G(p)² p ≤ hi for all pivots, hi^n ≤ ρ lo^n and ∏ p'_i ≤ C ∏ p_i, then (∏ G(p_i))² ≤ ρ C (∏ G(p'_i))²**
  So the statement Rt of ym/CellTwo follows from the ratio of two products of pivots, that is of two determinants, and one integral over one variable.  No orthogonal
  transformation is needed, so no irrational number enters the forms.  The pivots of the box and the one-variable bounds are not given here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellTwo
import ym.TwGroup

namespace PivGau

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)

/-- a product of n numbers -/
def pr (f : Nat → Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul (f n) (pr f n)

theorem pr_nn (f : Nat → Q) (h : ∀ i, ratO.le ratR.zero (f i)) : ∀ n, ratO.le ratR.zero (pr f n)
  | 0 => GaussPos.one_nn ratR ratO
  | n + 1 => ratO.mul_nonneg _ _ (h n) (pr_nn f h n)

section
variable {X : Type} (J : (X → Q) → Q)

/-- n variables -/
def Vn (X : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => X × Vn X n

/-- the sum over n variables, the first one inside -/
def JJ : (n : Nat) → (Vn X n → Q) → Q
  | 0, f => f ()
  | n + 1, f => JJ n (fun r => J (fun x => f (x, r)))

variable (g : Q → X → Q) (sh : X → X → X) (p : Nat → Q) (a : (n : Nat) → Vn X n → X)

/-- the weight: each variable shifted by a function of the later ones -/
def Wt : (n : Nat) → Vn X n → Q
  | 0, _ => ratR.one
  | n + 1, z => ratR.mul (Wt n z.2) (g (p n) (sh z.1 (a n z.2)))

variable (mo : ∀ f h : X → Q, (∀ x, ratO.le (f x) (h x)) → ratO.le (J f) (J h)) (sc : ∀ (c : Q) (f : X → Q), J (fun x => ratR.mul c (f x)) = ratR.mul c (J f))
  (g0 : ∀ q x, ratO.le ratR.zero (g q x))

include mo in
theorem jj_mo : ∀ (n : Nat) (f h : Vn X n → Q), (∀ z, ratO.le (f z) (h z)) → ratO.le (JJ J n f) (JJ J n h)
  | 0, _, _, k => k ()
  | n + 1, _, _, k => jj_mo n _ _ (fun r => mo _ _ (fun x => k (x, r)))

include mo sc in
theorem jj_sc (c : Q) : ∀ (n : Nat) (f : Vn X n → Q), JJ J n (fun z => ratR.mul c (f z)) = ratR.mul c (JJ J n f)
  | 0, _ => rfl
  | n + 1, f => by
    refine Eq.trans ?_ (jj_sc c n (fun r => J (fun x => f (x, r))))
    refine ratO.le_antisymm _ _ (jj_mo J mo n _ _ (fun r => ?_)) (jj_mo J mo n _ _ (fun r => ?_))
    · exact R2aAbs.leq ratR ratO _ _ (sc c (fun x => f (x, r)))
    · exact R2aAbs.leq ratR ratO _ _ (sc c (fun x => f (x, r))).symm

include g0 in
theorem wt_nn : ∀ (n : Nat) (z : Vn X n), ratO.le ratR.zero (Wt g sh p a n z)
  | 0, _ => GaussPos.one_nn ratR ratO
  | n + 1, z => ratO.mul_nonneg _ _ (wt_nn n z.2) (g0 _ _)

variable (G H : Q → Q) (hG : ∀ q s, ratO.le (J (fun x => g q (sh x s))) (G q)) (hH : ∀ q s, ratO.le (H q) (J (fun x => g q (sh x s))))
  (G0 : ∀ q, ratO.le ratR.zero (G q)) (H0 : ∀ q, ratO.le ratR.zero (H q))

include mo sc g0 hG G0 in
/-- **the Gaussian sum from above** -/
theorem up : ∀ n, ratO.le (JJ J n (Wt g sh p a n)) (pr (fun i => G (p i)) n)
  | 0 => ratO.le_refl _
  | n + 1 => by
    have h1 : ratO.le (JJ J (n + 1) (Wt g sh p a (n + 1))) (JJ J n (fun r => ratR.mul (G (p n)) (Wt g sh p a n r))) := jj_mo J mo n _ _ (fun r => by
      show ratO.le (J (fun x => ratR.mul (Wt g sh p a n r) (g (p n) (sh x (a n r))))) _
      rw [sc]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (wt_nn g sh p a g0 n r) (to_sub ratR ratO _ _ (hG (p n) (a n r)))) ?_
      generalize J (fun x => g (p n) (sh x (a n r))) = u
      lib_ring)
    rw [jj_sc J mo sc] at h1
    refine ratO.le_trans _ _ _ h1 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (G0 (p n)) (to_sub ratR ratO _ _ (up n))) ?_)
    show ratR.add (ratR.mul (G (p n)) (pr (fun i => G (p i)) n)) _ = _
    lib_ring

include mo sc g0 hH H0 in
/-- **the Gaussian sum from below** -/
theorem dn : ∀ n, ratO.le (pr (fun i => H (p i)) n) (JJ J n (Wt g sh p a n))
  | 0 => ratO.le_refl _
  | n + 1 => by
    have h1 : ratO.le (JJ J n (fun r => ratR.mul (H (p n)) (Wt g sh p a n r))) (JJ J (n + 1) (Wt g sh p a (n + 1))) := jj_mo J mo n _ _ (fun r => by
      show ratO.le _ (J (fun x => ratR.mul (Wt g sh p a n r) (g (p n) (sh x (a n r)))))
      rw [sc]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (wt_nn g sh p a g0 n r) (to_sub ratR ratO _ _ (hH (p n) (a n r)))) ?_
      generalize J (fun x => g (p n) (sh x (a n r))) = u
      lib_ring)
    rw [jj_sc J mo sc] at h1
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (H0 (p n)) (to_sub ratR ratO _ _ (dn n))) ?_) h1
    show ratR.add _ (ratR.neg (ratR.mul (H (p n)) (pr (fun i => H (p i)) n))) = _
    lib_ring
end

/-! ## the ratio of two products -/

/-- a power -/
def pc (c : Q) (n : Nat) : Q := pr (fun _ => c) n

/-- the square of the product times the product of the pivots -/
def sp (G : Q → Q) (p : Nat → Q) (n : Nat) : Q := ratR.mul (ratR.mul (pr (fun i => G (p i)) n) (pr (fun i => G (p i)) n)) (pr p n)

theorem sp_s (G : Q → Q) (p : Nat → Q) (n : Nat) : sp G p (n + 1) = ratR.mul (ratR.mul (ratR.mul (G (p n)) (G (p n))) (p n)) (sp G p n) := by
  show ratR.mul (ratR.mul (ratR.mul (G (p n)) (pr (fun i => G (p i)) n)) (ratR.mul (G (p n)) (pr (fun i => G (p i)) n))) (ratR.mul (p n) (pr p n)) = ratR.mul _ (ratR.mul (ratR.mul (pr (fun i => G (p i)) n) (pr (fun i => G (p i)) n)) (pr p n))
  generalize pr (fun i => G (p i)) n = u
  generalize pr p n = v
  lib_ring

theorem sp_up (G : Q → Q) (p : Nat → Q) (p0 : ∀ i, ratO.le ratR.zero (p i)) (hi : Q) (h : ∀ i, ratO.le (ratR.mul (ratR.mul (G (p i)) (G (p i))) (p i)) hi) : ∀ n, ratO.le ratR.zero (sp G p n) ∧ ratO.le (sp G p n) (pc hi n)
  | 0 => by
    have e : sp G p 0 = ratR.one := by
      show ratR.mul (ratR.mul ratR.one ratR.one) ratR.one = ratR.one
      lib_ring
    rw [e]
    exact ⟨GaussPos.one_nn ratR ratO, ratO.le_refl _⟩
  | n + 1 => by
    have a := sp_up G p p0 hi h n
    have b := ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO (G (p n))) (p0 n)
    rw [sp_s]
    exact ⟨ratO.mul_nonneg _ _ b a.1, TwGroup.mul2 ratR ratO _ _ _ _ b a.1 (h n) a.2⟩

theorem sp_dn (G : Q → Q) (p : Nat → Q) (lo : Q) (l0 : ratO.le ratR.zero lo) (h : ∀ i, ratO.le lo (ratR.mul (ratR.mul (G (p i)) (G (p i))) (p i))) : ∀ n, ratO.le (pc lo n) (sp G p n)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.one = ratR.mul (ratR.mul ratR.one ratR.one) ratR.one
    lib_ring)
  | n + 1 => by
    rw [sp_s]
    exact TwGroup.mul2 ratR ratO _ _ _ _ l0 (pr_nn _ (fun _ => l0) n) (h n) (sp_dn G p lo l0 h n)

/-- **the ratio of two Gaussian products from the ratio of the determinants** -/
theorem ratio (G : Q → Q) (p p' : Nat → Q) (p0 : ∀ i, ratO.le ratR.zero (p i)) (n : Nat) (hp : YMChain.Pos ratR ratO (pr p n)) (hi lo ρ C : Q) (l0 : ratO.le ratR.zero lo) (ρ0 : ratO.le ratR.zero ρ)
    (h1 : ∀ i, ratO.le (ratR.mul (ratR.mul (G (p i)) (G (p i))) (p i)) hi) (h2 : ∀ i, ratO.le lo (ratR.mul (ratR.mul (G (p' i)) (G (p' i))) (p' i)))
    (hr : ratO.le (pc hi n) (ratR.mul ρ (pc lo n))) (hC : ratO.le (pr p' n) (ratR.mul C (pr p n))) :
    ratO.le (ratR.mul (pr (fun i => G (p i)) n) (pr (fun i => G (p i)) n)) (ratR.mul (ratR.mul ρ C) (ratR.mul (pr (fun i => G (p' i)) n) (pr (fun i => G (p' i)) n))) := by
  refine B3Box.cancelN ratR ratO (pr p n) _ _ hp ?_
  have a := (sp_up G p p0 hi h1 n).2
  have b := ratO.mul_nonneg _ _ ρ0 (to_sub ratR ratO _ _ (sp_dn G p' lo l0 h2 n))
  have c := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ρ0 (TwistGap.sq0 ratR ratO (pr (fun i => G (p' i)) n))) (to_sub ratR ratO _ _ hC)
  unfold sp at a b
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ hr)) b) c) ?_
  generalize pr (fun i => G (p i)) n = x1
  generalize pr (fun i => G (p' i)) n = x2
  generalize pr p n = x3
  generalize pr p' n = x4
  generalize pc hi n = x5
  generalize pc lo n = x6
  lib_ring

end PivGau
#print axioms PivGau.pr_nn
#print axioms PivGau.jj_mo
#print axioms PivGau.jj_sc
#print axioms PivGau.wt_nn
#print axioms PivGau.up
#print axioms PivGau.dn
#print axioms PivGau.sp_s
#print axioms PivGau.sp_up
#print axioms PivGau.sp_dn
#print axioms PivGau.ratio
