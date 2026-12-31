/-
  ym/BadPts — T45, CL1-b3 (Band0, region of BandP, step 47m-10v): the probability of the bad points with the gauge fixed along a tree.
  A point is bad if a link of the tree is bad or if it is large, big(z) = true.  G(z) is the weight of the closed paths through z, T = Σ G.
    big_pow   if V(z, u) ≤ η K₀ for large z and V ≤ K₀, the closed paths through a large z have at most the weight η K₀^(n+1)
    bad_le    **c Σ_(z bad) d s(z) G(z) ≤ (c ζ + m ρ) T** if G ≤ ζ T at the large points and ψ ≤ ρ at the bad links, m the number of links of the tree
    small     **so M (c ζ + m ρ) ≤ c gives M Σ_(z bad) d s G ≤ T**: with M = 4 (a + 2) the condition on the bad points in ym/CrossTwo
  ζ = η C if K₀^(n+1) ≤ C T: for a slice ym/SliceCut gives η = 2^(-d) for an energy above (d + 1)/b, ym/PsiNum.top gives C, a power of the coupling to a
  number which grows with the box and the time.  These are not put in here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeTail
import ym.SliceCut

namespace BadPts

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss GaugeAct
open TreeWt (Lf tw cs1)
open SU2Char (cN)
open HolMove (kk)

/-! ## large points -/

section
variable {A : Type} (w : A → Q) (l : List A) (V : A → A → Q) (w0 : ∀ z, ratO.le ratR.zero (w z)) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (W1 : sm ratR w l = ratR.one)
  (K0 η : Q) (nK : ratO.le ratR.zero K0) (VK : ∀ x y, ratO.le (V x y) K0) (big : A → Bool) (hb : ∀ z u, big z = true → ratO.le (V z u) (ratR.mul η K0))

include w0 V0 W1 nK VK hb in
/-- **the paths from a large point** -/
theorem big_pow (z : A) (hz : big z = true) : ∀ n u, ratO.le (pow ratR w V l n z u) (ratR.mul η (kk ratR K0 n))
  | 0, u => hb z u hz
  | n + 1, u => by
    have k0 := HolMove.kk_nn ratR ratO K0 nK n
    rw [PowSym.pow_s]
    refine ratO.le_trans _ _ _ (I_mo ratR ratO w l w0 _ (fun _ => ratR.mul (ratR.mul η K0) (kk ratR K0 n)) (fun y => ?_)) (R2aAbs.leq ratR ratO _ _ ((cs1 w l W1 _).trans (ratR.mul_assoc _ _ _)))
    have a := hb z y hz
    have b := LargeCut.pow_le ratR ratO w l V w0 V0 W1 K0 nK VK n y u
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (V0 z y) (to_sub ratR ratO _ _ b)) (ratO.mul_nonneg _ _ k0 (to_sub ratR ratO _ _ a))) ?_
    generalize V z y = x1
    generalize pow ratR w V l n y u = x2
    generalize kk ratR K0 n = x3
    lib_ring
end

/-! ## the union -/

/-- one of the first m -/
def anyb : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m + 1, f => cond (f 0) true (anyb m (fun i => f (i + 1)))

/-- the sum of the first m -/
def su : Nat → (Nat → Q) → Q
  | 0, _ => ratR.zero
  | m + 1, f => ratR.add (f 0) (su m (fun i => f (i + 1)))

theorem su_nn : ∀ (m : Nat) (f : Nat → Q), (∀ i, ratO.le ratR.zero (f i)) → ratO.le ratR.zero (su m f)
  | 0, _, _ => ratO.le_refl _
  | m + 1, f, h => nn_add ratR ratO _ _ (h 0) (su_nn m (fun i => f (i + 1)) (fun i => h (i + 1)))

theorem cd0 (b : Bool) (x : Q) (h : ratO.le ratR.zero x) : ratO.le ratR.zero (cond b x ratR.zero) := by
  cases b with
  | true => exact h
  | false => exact ratO.le_refl _

/-- **the bound of the union** -/
theorem union (x : Q) (h : ratO.le ratR.zero x) : ∀ (m : Nat) (f : Nat → Bool), ratO.le (cond (anyb m f) x ratR.zero) (su m (fun i => cond (f i) x ratR.zero))
  | 0, _ => ratO.le_refl _
  | m + 1, f => by
    have i := union x h m (fun i => f (i + 1))
    have s := su_nn m (fun i => cond (f (i + 1)) x ratR.zero) (fun i => cd0 _ x h)
    show ratO.le (cond (cond (f 0) true (anyb m (fun i => f (i + 1)))) x ratR.zero) (ratR.add (cond (f 0) x ratR.zero) (su m (fun i => cond (f (i + 1)) x ratR.zero)))
    cases f 0 with
    | true =>
      refine of_cert ratR ratO _ _ _ s ?_
      show ratR.add (ratR.add x (su m (fun i => cond (f (i + 1)) x ratR.zero))) (ratR.neg x) = _
      generalize su m (fun i => cond (f (i + 1)) x ratR.zero) = y
      lib_ring
    | false =>
      refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ i) ?_
      show ratR.add (ratR.add ratR.zero (su m (fun i => cond (f (i + 1)) x ratR.zero))) (ratR.neg (cond (anyb m (fun i => f (i + 1))) x ratR.zero)) = _
      generalize su m (fun i => cond (f (i + 1)) x ratR.zero) = y
      generalize cond (anyb m (fun i => f (i + 1))) x ratR.zero = y'
      lib_ring

theorem su_I {A : Type} (w : A → Q) (l : List A) : ∀ (m : Nat) (F : Nat → A → Q), I ratR w l (fun z => su m (fun i => F i z)) = su m (fun i => I ratR w l (F i))
  | 0, _ => by
    show I ratR w l (fun _ => ratR.zero) = ratR.zero
    refine (I_cg ratR w l _ (fun _ => ratR.mul ratR.zero ratR.zero) (fun _ => by lib_ring)).trans ((I_c ratR w l ratR.zero (fun _ => ratR.zero)).trans ?_)
    generalize I ratR w l (fun _ => ratR.zero) = x
    lib_ring
  | m + 1, F => by
    show I ratR w l (fun z => ratR.add (F 0 z) (su m (fun i => F (i + 1) z))) = ratR.add (I ratR w l (F 0)) (su m (fun i => I ratR w l (F (i + 1))))
    rw [I_ad, su_I w l m (fun i => F (i + 1))]

theorem su_le (c X : Q) : ∀ (m : Nat) (f : Nat → Q), (∀ i, i < m → ratO.le (ratR.mul c (f i)) X) → ratO.le (ratR.mul c (su m f)) (ratR.mul (cN ratR m) X)
  | 0, _, _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul c ratR.zero = ratR.mul ratR.zero X
    lib_ring)
  | m + 1, f, h => by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h 0 (Nat.succ_pos m))) (to_sub ratR ratO _ _ (su_le c X m (fun i => f (i + 1)) (fun i q => h (i + 1) (Nat.succ_lt_succ q))))) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR m)) X) (ratR.neg (ratR.mul c (ratR.add (f 0) (su m (fun i => f (i + 1)))))) = _
    generalize su m (fun i => f (i + 1)) = y1
    generalize f 0 = y2
    generalize cN ratR m = y3
    lib_ring

/-! ## the bad points -/

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one) (w0 : ∀ u, ratO.le ratR.zero (w u)) (E : Nat)
  (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)
  (n v : Nat) (s t : Nat → Nat) (c m : Nat) (e : Nat → Nat) (hm : m ≤ v) (he : ∀ i, i < m → e i < n) (H : ∀ i, i < m → Lf (s (e i)) (t (e i)) i) (hc : c ≤ E)
  (D : Nat) (G : Cf ratR n → Q) (hG : PN D n G) (iG : ∀ h x, G (ga v n s t h x) = G x) (hE : m * c + D ≤ E) (G0 : ∀ z, ratO.le ratR.zero (G z))
  (ψ : Un ratR → Q) (hψ : Pd c ψ) (ψ0 : ∀ x, ratO.le ratR.zero (ψ x)) (hs : ∀ x, ψ ((unG ratR).iv x) = ψ x)
  (d : Q) (d0 : ratO.le ratR.zero d) (hd : ratR.mul (MomSize.pw ratR (I ratR w l ψ) m) d = ratR.one) (bad : Un ratR → Bool) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ)
  (hb : ∀ u, bad u = true → ratO.le (ψ u) ρ) (big : Cf ratR n → Bool) (ζ : Q)

/-- a large point or a bad link of the tree -/
def isB (z : Cf ratR n) : Bool := cond (big z) true (anyb m (fun i => bad (ul n z (e i))))

/-- the weight of the bad points, with the gauge fixed -/
def Pb : Q := I ratR (wn w n) (ln l n) (fun z => cond (isB n m e bad big z) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero)

include w1 hq hm he H hc hψ hs hd hE in
/-- the weight has the sum 1 -/
theorem one_s : I ratR (wn w n) (ln l n) (fun z => ratR.mul (tw ψ n m e z) d) = ratR.one := by
  have o := TreeTail.orbs w l w1 E hq n v s t c m e hm he H hc D (fun _ => d) (pn_c D d n) (fun _ _ => rfl) hE (fun _ => ψ) (fun _ => hψ) (fun _ => hs)
  refine o.trans ?_
  rw [TreeTail.pr_c, cs1 (wn w n) (ln l n) (wn_one w l w1 n)]
  exact hd

include w0 w1 hq hm he H hc hG iG hE G0 hψ ψ0 hs d0 hd ρ0 hb in
/-- **the weight of the bad points** -/
theorem bad_le (hz : ∀ z, big z = true → ratO.le (G z) (ratR.mul ζ (I ratR (wn w n) (ln l n) G))) (ζ0 : ratO.le ratR.zero ζ) :
    ratO.le (ratR.mul (I ratR w l ψ) (Pb w l n m e G ψ d bad big)) (ratR.mul (ratR.add (ratR.mul (I ratR w l ψ) ζ) (ratR.mul (cN ratR m) ρ)) (I ratR (wn w n) (ln l n) G)) := by
  have T0 : ratO.le ratR.zero (I ratR (wn w n) (ln l n) G) := I_nn ratR ratO _ _ (wn_nn w w0 n) _ G0
  have c0 : ratO.le ratR.zero (I ratR w l ψ) := I_nn ratR ratO w l w0 _ ψ0
  have tl := su_le (I ratR w l ψ) (ratR.mul ρ (I ratR (wn w n) (ln l n) G)) m (fun i => I ratR (wn w n) (ln l n) (fun z => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero))
    (fun i hi => TreeTail.tail w l w1 w0 E hq n v s t c m e hm he H hc D G hG iG hE G0 ψ hψ ψ0 hs d d0 hd bad ρ ρ0 hb i hi)
  have o := one_s w l w1 E hq n v s t c m e hm he H hc D hE ψ hψ hs d hd
  have a : ratO.le (Pb w l n m e G ψ d bad big) (ratR.add (ratR.mul ζ (I ratR (wn w n) (ln l n) G))
      (su m (fun i => I ratR (wn w n) (ln l n) (fun z => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero)))) := by
    have sI : I ratR (wn w n) (ln l n) (fun z => su m (fun i => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero)) =
        su m (fun i => I ratR (wn w n) (ln l n) (fun z => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero)) :=
      su_I (wn w n) (ln l n) m (fun i z => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero)
    rw [← sI]
    have Z1 := ratO.mul_nonneg _ _ ζ0 T0
    have q : I ratR (wn w n) (ln l n) (fun z => ratR.mul (ratR.mul ζ (I ratR (wn w n) (ln l n) G)) (ratR.mul (tw ψ n m e z) d)) = ratR.mul ζ (I ratR (wn w n) (ln l n) G) := by
      rw [I_c, o, ratR.mul_comm]
      exact ratR.one_mul _
    generalize ratR.mul ζ (I ratR (wn w n) (ln l n) G) = Z at hz q Z1 ⊢
    refine ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w w0 n) _ (fun z => ratR.add (cond (big z) (ratR.mul Z (ratR.mul (tw ψ n m e z) d)) ratR.zero)
      (su m (fun i => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero))) (fun z => ?_)) ?_
    · have g0 : ratO.le ratR.zero (ratR.mul (tw ψ n m e z) d) := ratO.mul_nonneg _ _ (TreeBox.pr_nn m _ (fun i => ψ0 _)) d0
      have x0 := ratO.mul_nonneg _ _ g0 (G0 z)
      have un := union _ x0 m (fun i => bad (ul n z (e i)))
      have s0 := su_nn m (fun i => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero) (fun i => cd0 _ _ x0)
      unfold isB
      cases hB : big z with
      | true =>
        refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ g0 (to_sub ratR ratO _ _ (hz z hB))) s0) ?_
        show ratR.add (ratR.add (ratR.mul Z (ratR.mul (tw ψ n m e z) d)) (su m _)) (ratR.neg (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z))) = _
        generalize su m (fun i => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero) = y1
        generalize ratR.mul (tw ψ n m e z) d = y2
        generalize G z = y3
        lib_ring
      | false =>
        refine ratO.le_trans _ _ _ un (R2aAbs.leq ratR ratO _ _ ?_)
        show su m _ = ratR.add ratR.zero (su m _)
        generalize su m (fun i => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero) = y1
        lib_ring
    · rw [I_ad]
      have b : ratO.le (I ratR (wn w n) (ln l n) (fun z => cond (big z) (ratR.mul Z (ratR.mul (tw ψ n m e z) d)) ratR.zero)) Z := by
        refine ratO.le_trans _ _ _ (I_mo ratR ratO _ _ (wn_nn w w0 n) _ (fun z => ratR.mul Z (ratR.mul (tw ψ n m e z) d)) (fun z => ?_)) (R2aAbs.leq ratR ratO _ _ q)
        have y0 : ratO.le ratR.zero (ratR.mul Z (ratR.mul (tw ψ n m e z) d)) := ratO.mul_nonneg _ _ Z1 (ratO.mul_nonneg _ _ (TreeBox.pr_nn m _ (fun i => ψ0 _)) d0)
        cases big z with
        | true => exact ratO.le_refl _
        | false => exact y0
      refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b) ?_
      generalize I ratR (wn w n) (ln l n) (fun z => cond (big z) (ratR.mul Z (ratR.mul (tw ψ n m e z) d)) ratR.zero) = y1
      generalize I ratR (wn w n) (ln l n) (fun z => su m (fun i => cond (bad (ul n z (e i))) (ratR.mul (ratR.mul (tw ψ n m e z) d) (G z)) ratR.zero)) = y2
      lib_ring
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ a)) (to_sub ratR ratO _ _ tl)) ?_
  generalize su m _ = y1
  generalize I ratR (wn w n) (ln l n) G = y2
  generalize I ratR w l ψ = y3
  generalize cN ratR m = y4
  generalize Pb w l n m e G ψ d bad big = y5
  lib_ring

include w0 w1 hq hm he H hc hG iG hE G0 hψ ψ0 hs d0 hd ρ0 hb in
/-- **the condition on the bad points** -/
theorem small (hz : ∀ z, big z = true → ratO.le (G z) (ratR.mul ζ (I ratR (wn w n) (ln l n) G))) (ζ0 : ratO.le ratR.zero ζ) (cp : YMChain.Pos ratR ratO (I ratR w l ψ)) (M : Nat)
    (hn : ratO.le (ratR.mul (cN ratR M) (ratR.add (ratR.mul (I ratR w l ψ) ζ) (ratR.mul (cN ratR m) ρ))) (I ratR w l ψ)) :
    ratO.le (ratR.mul (cN ratR M) (Pb w l n m e G ψ d bad big)) (I ratR (wn w n) (ln l n) G) := by
  have T0 : ratO.le ratR.zero (I ratR (wn w n) (ln l n) G) := I_nn ratR ratO _ _ (wn_nn w w0 n) _ G0
  have a := bad_le w l w1 w0 E hq n v s t c m e hm he H hc D G hG iG hE G0 ψ hψ ψ0 hs d d0 hd bad ρ ρ0 hb big ζ hz ζ0
  refine R2a7Skip.cancel ratR ratO _ _ _ cp (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO IntBox.one_nn' M) (to_sub ratR ratO _ _ a))
    (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hn) T0)) ?_)
  generalize I ratR (wn w n) (ln l n) G = y2
  generalize I ratR w l ψ = y3
  generalize cN ratR m = y4
  generalize cN ratR M = y6
  generalize Pb w l n m e G ψ d bad big = y5
  lib_ring
end

end BadPts
#print axioms BadPts.big_pow
#print axioms BadPts.su_nn
#print axioms BadPts.cd0
#print axioms BadPts.union
#print axioms BadPts.su_I
#print axioms BadPts.su_le
#print axioms BadPts.one_s
#print axioms BadPts.bad_le
#print axioms BadPts.small
