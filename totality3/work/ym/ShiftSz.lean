/-
  ym/ShiftSz — T45, CL1-b3 (Band0, region of BandP, step 47m-15dl): **the size of the shifts of a Gaussian weight on the grid**.
  In ym/CellFit, ym/CellThree and ym/GauUni the grid has to cover the support of every variable of the doubled box, for all values of the inner ones with a positive weight.
  The shift of the variable k is σ_k and a linear function of the inner variables.  Let the form be at least μ |x|².
    size     **the weight of the inner variables is 0 or the shift of k is σ_k + v with i μ v² ≤ k**
    cover    **a grid which covers [−(X + s + D), X + s + D] covers [−X, X] for every shift**, if |σ_k| ≤ s and i μ v² ≤ n gives |v| ≤ D
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivRan
import ym.ActLow
import ym.CellThree
import ym.CellRep
import ym.PolyLoss

namespace ShiftSz

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open PivAdd (Vc PD ev S ok)
open CellDbl (pvs pvs_pos)
open PivGau (Vn)
open PivGrid (Wi)
open ExpWei (fo)
open ActLow (as xs as_t as_f fo_s si)

/-- the last step: μ (v² + N) ≤ P and i P ≤ k -/
theorem fin (i μ v N P k : Q) (i0 : ratO.le ratR.zero i) (μ0 : ratO.le ratR.zero μ) (N0 : ratO.le ratR.zero N)
    (h1 : ratO.le (ratR.mul μ (ratR.add (ratR.mul (ratR.neg v) (ratR.neg v)) N)) P) (h3 : ratO.le (ratR.mul i P) k) : ratO.le (ratR.mul i (ratR.mul μ (ratR.mul v v))) k := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ h1)) (ratO.mul_nonneg _ _ i0 (ratO.mul_nonneg _ _ μ0 N0))) (to_sub ratR ratO _ _ h3)) ?_
  lib_ring

section
variable (i : Q) (i0 : ratO.le ratR.zero i) (M : Nat) (h c : Q) (σ : Nat → Q) (μ : Q) (μ0 : ratO.le ratR.zero μ)

include i0 μ0 in
/-- **the size of the shifts** -/
theorem size : ∀ (n : Nat) (D : PD n), ok n D → (∀ x, ratO.le (ratR.mul μ (PivMove.nr n x)) (S n D x)) → ∀ k, k < n → ∀ r : Vn Nat k,
    Wi i M h c (pvs n D) (as h c σ n D) k r = ratR.zero ∨ ∃ v, as h c σ n D k r = ratR.add (σ k) v ∧ ratO.le (ratR.mul i (ratR.mul μ (ratR.mul v v))) (cN ratR k)
  | 0, _, _, _, k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | n + 1, D, o, H1, k, hk, r => by
    have L1 : ∀ y, ratO.le (ratR.mul μ (PivMove.nr n y)) (S n D.2 y) := fun y => by
      have h := H1 (ratR.neg (ev n D.1.2 y), y)
      have e1 : S (n + 1) D (ratR.neg (ev n D.1.2 y), y) = S n D.2 y := by
        show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.neg (ev n D.1.2 y)) (ev n D.1.2 y)) (ratR.add (ratR.neg (ev n D.1.2 y)) (ev n D.1.2 y)))) (S n D.2 y) = _
        generalize ev n D.1.2 y = u
        generalize S n D.2 y = v
        generalize D.1.1 = t
        lib_ring
      rw [e1] at h
      refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ μ0 ?_) h
      show ratO.le (PivMove.nr n y) (ratR.add (ratR.mul (ratR.neg (ev n D.1.2 y)) (ratR.neg (ev n D.1.2 y))) (PivMove.nr n y))
      refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (ratR.neg (ev n D.1.2 y))) ?_
      generalize ratR.neg (ev n D.1.2 y) = u
      generalize PivMove.nr n y = v
      lib_ring
    have wi : ∀ k, k ≤ n → ∀ r : Vn Nat k, Wi i M h c (pvs (n + 1) D) (as h c σ (n + 1) D) k r = Wi i M h c (pvs n D.2) (as h c σ n D.2) k r := fun k hk r =>
      CellThree.wi_cg i M h c _ _ _ _ k (fun l hl => PivRan.pv_f n D l (Nat.lt_of_lt_of_le hl hk)) (fun l hl r => as_f h c σ n D l (Nat.lt_of_lt_of_le hl hk) r) r
    cases Nat.lt_or_ge k n with
    | inl l =>
      rw [wi k (Nat.le_of_lt l) r, as_f h c σ n D k l r]
      exact size n D.2 o.2 L1 k l r
    | inr l =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      subst e
      rw [wi k (Nat.le_refl k) r, as_t]
      cases si i i0 M h c (pvs k D.2) (fun l => (pvs_pos k D.2 o.2 l).1) (as h c σ k D.2) k r with
      | inl z => exact Or.inl z
      | inr z =>
        refine Or.inr ⟨_, rfl, ?_⟩
        rw [fo_s] at z
        have a := H1 (ratR.neg (ev k D.1.2 (xs h c σ k r)), xs h c σ k r)
        have e1 : S (k + 1) D (ratR.neg (ev k D.1.2 (xs h c σ k r)), xs h c σ k r) = S k D.2 (xs h c σ k r) := by
          show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.neg (ev k D.1.2 (xs h c σ k r))) (ev k D.1.2 (xs h c σ k r))) (ratR.add (ratR.neg (ev k D.1.2 (xs h c σ k r))) (ev k D.1.2 (xs h c σ k r))))) (S k D.2 (xs h c σ k r)) = _
          generalize ev k D.1.2 (xs h c σ k r) = u
          generalize S k D.2 (xs h c σ k r) = v
          generalize D.1.1 = t
          lib_ring
        rw [e1] at a
        exact fin i μ (ev k D.1.2 (xs h c σ k r)) (PivMove.nr k (xs h c σ k r)) _ _ i0 μ0 (PivMove.nr_nn k _) a z
end

/-- both signs from the squares -/
theorem ab (x y : Q) (y0 : ratO.le ratR.zero y) (h : ratO.le (ratR.mul x x) (ratR.mul y y)) : ratO.le x y ∧ ratO.le (ratR.neg y) x := by
  refine ⟨PolyLoss.rtQ x y y0 h, ?_⟩
  have a := PolyLoss.rtQ (ratR.neg x) y y0 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h)
  exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by lib_ring)

/-- **the grid covers the support for all shifts** -/
theorem cover (i : Q) (i0 : ratO.le ratR.zero i) (M : Nat) (h e : Q) (σ : Nat → Q) (μ : Q) (μ0 : ratO.le ratR.zero μ) (n : Nat) (D : PD n) (o : ok n D)
    (H1 : ∀ x, ratO.le (ratR.mul μ (PivMove.nr n x)) (S n D x))
    (s d X : Q) (s0 : ratO.le ratR.zero s) (d0 : ratO.le ratR.zero d) (hσ : ∀ l, ratO.le (ratR.mul (σ l) (σ l)) (ratR.mul s s))
    (hd : ∀ v : Q, ratO.le (ratR.mul i (ratR.mul μ v)) (cN ratR n) → ratO.le v (ratR.mul d d)) (N : Nat)
    (c1 : ratO.le e (ratR.neg (ratR.add X (ratR.add s d)))) (c2 : ratO.le (ratR.add X (ratR.add s d)) (ratR.add e (ratR.mul (cN ratR N) h))) :
    ∀ k, k < n → ∀ r : Vn Nat k, Wi i M h e (pvs n D) (as h e σ n D) k r = ratR.zero ∨
      (ratO.le (ratR.add (as h e σ n D k r) e) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (as h e σ n D k r) e) (ratR.mul (cN ratR N) h))) := fun k hk r => by
  cases size i i0 M h e σ μ μ0 n D o H1 k hk r with
  | inl z => exact Or.inl z
  | inr z =>
    obtain ⟨v, ev, hv⟩ := z
    have v1 := ab v d d0 (hd _ (ratO.le_trans _ _ _ hv (CellRep.cn_mo k n (Nat.le_of_lt hk))))
    have s1 := ab (σ k) s s0 (hσ k)
    rw [ev]
    refine Or.inr ⟨?_, ?_⟩
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c1) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ v1.1) (to_sub ratR ratO _ _ s1.1))) ?_
      generalize σ k = u
      lib_ring
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c2) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ v1.2) (to_sub ratR ratO _ _ s1.2))) ?_
      generalize σ k = u
      generalize ratR.mul (cN ratR N) h = w
      lib_ring

end ShiftSz
#print axioms ShiftSz.fin
#print axioms ShiftSz.size
#print axioms ShiftSz.ab
#print axioms ShiftSz.cover
