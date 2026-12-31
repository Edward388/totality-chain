/-
  ym/BandDer — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17j): Band0 from the means of the action on two boxes.
    bern      (1 + y)^(s+1) + (s + 1) h (1 + y)^s ≤ (1 + y + h)^(s+1)
    MeanB s K **the condition (OPEN)**: on every box k ≥ K, for β' ≤ β ≤ β' + a with some a > 0 which may depend on the box and on the bound of β: if the loss
              at β' is at most u = 1.017 (1 + β')^(s+1) then the comparison BetaTan.Md of the means of the action on the half and on the full box holds with this u
              and with D = 1.017 (s + 1) (1 + β')^s
    band      **MeanB s K gives BandZero.Band0 with C = 1.017 and the power s + 1**
  Md with D says that the volume times the difference of the plaquette means of the two boxes is at most D, so by hand the condition is that the derivative of the
  logarithm of the loss in β is at most (s + 1)/(1 + β).  It is asked only on the barrier u.  For free fields the derivative is of the order of the number of flat
  directions over β, by hand.  MeanB is not proved here; Band0, OneCell and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BetaTan
import ym.BandZero
import ym.StartMean
import ym.PlaqGap
import ym.GridAll

namespace BandDer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open SU2Char (cN)
open YMChain (Pos)
open LossFall (Ls ls_mono)
open LinkIntegral (pwR)
open BandFall (ak ak_suc)
open BetaTan (Md ls_tan)
open BandZero (Band0)

theorem pw_nn (y : Q) (h : ratO.le ratR.zero y) : ∀ s, ratO.le ratR.zero (pwR ratR y s)
  | 0 => one_pos.1
  | s + 1 => ratO.mul_nonneg _ _ (pw_nn y h s) h

theorem pw_mono (x y : Q) (h0 : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ s, ratO.le (pwR ratR x s) (pwR ratR y s)
  | 0 => ratO.le_refl _
  | s + 1 => by
    have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (pw_mono x y h0 h s)) (ratO.le_trans _ _ _ h0 h)
    have b := ratO.mul_nonneg _ _ (pw_nn x h0 s) (UVRec.to_sub ratR ratO _ _ h)
    show ratO.le (ratR.mul (pwR ratR x s) x) (ratR.mul (pwR ratR y s) y)
    refine UVRec.of_cert ratR ratO _ _ _ (add_nn _ _ a b) ?_
    generalize pwR ratR x s = p
    generalize pwR ratR y s = q
    lib_ring

/-- **the power grows at least like its tangent** -/
theorem bern (y h : Q) (y0 : ratO.le ratR.zero y) (h0 : ratO.le ratR.zero h) : ∀ s,
    ratO.le (ratR.add (pwR ratR y (s + 1)) (ratR.mul (ratR.mul (cN ratR (s + 1)) (pwR ratR y s)) h)) (pwR ratR (ratR.add y h) (s + 1))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add (ratR.mul ratR.one y) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.zero) ratR.one) h) = ratR.mul ratR.one (ratR.add y h)
    lib_ring)
  | s + 1 => by
    have i := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (bern y h y0 h0 s)) (add_nn _ _ y0 h0)
    have c := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_pos.1 (s + 1)) (pw_nn y y0 s)) (ratO.mul_nonneg _ _ h0 h0)
    show ratO.le (ratR.add (ratR.mul (ratR.mul (pwR ratR y s) y) y) (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR (s + 1))) (ratR.mul (pwR ratR y s) y)) h))
      (ratR.mul (pwR ratR (ratR.add y h) (s + 1)) (ratR.add y h))
    refine UVRec.of_cert ratR ratO _ _ _ (add_nn _ _ i c) ?_
    show ratR.add (ratR.mul (pwR ratR (ratR.add y h) (s + 1)) (ratR.add y h)) _ = ratR.add (ratR.mul (ratR.add (pwR ratR (ratR.add y h) (s + 1))
      (ratR.neg (ratR.add (ratR.mul (pwR ratR y s) y) (ratR.mul (ratR.mul (cN ratR (s + 1)) (pwR ratR y s)) h)))) (ratR.add y h)) _
    generalize pwR ratR (ratR.add y h) (s + 1) = p
    generalize pwR ratR y s = q
    generalize cN ratR (s + 1) = c
    lib_ring

/-- the barrier -/
def bar (s : Nat) (g : Q) : Q := ratR.mul (l 10170) (pwR ratR (ratR.add ratR.one (b2 g)) (s + 1))
/-- its slope -/
def slo (s : Nat) (g : Q) : Q := ratR.mul (l 10170) (ratR.mul (cN ratR (s + 1)) (pwR ratR (ratR.add ratR.one (b2 g)) s))

/-- **the means of the action on the barrier (open)** -/
def MeanB (s K : Nat) : Prop := ∀ G : Q, ratO.le ratR.zero G → ∀ k, K ≤ k → ∃ a, Pos ratR ratO a ∧
  ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) →
    Ls g' k (bar s g') → Md k g g' (bar s g') (slo s g')

theorem c0 : ratO.le ratR.zero (l 10170) := le_dec .z (.l 10170) (by decide +kernel)

theorem one_nn (g : Q) (hg : ratO.le ratR.zero g) : ratO.le ratR.zero (ratR.add ratR.one (b2 g)) := add_nn _ _ one_pos.1 (b2_nn g hg)

theorem bar_nn (s : Nat) (g : Q) (hg : ratO.le ratR.zero g) : ratO.le ratR.zero (bar s g) := ratO.mul_nonneg _ _ c0 (pw_nn _ (one_nn g hg) _)

/-- the start β = 0 -/
theorem zero (s : Nat) (g : Q) (hg : ratO.le ratR.zero g) (h : b2 g = ratR.zero) (k : Nat) : Ls g k (bar s g) := by
  obtain ⟨n, e, e'⟩ := LossSplit.hq_eq k
  have o : One g n := StartMean.one_mean g hg n (by
    rw [h]
    have z0 : ∀ z : Q, ratR.mul ratR.zero z = ratR.zero := fun z => by lib_ring
    rw [z0]
    exact le_dec .z (.l 850) (by decide +kernel))
  have f : Ls g k (l 10170) := by
    have ef : LossFall.fq k = (sd n, sd n, sd n, sd n) := by
      unfold LossFall.fq
      rw [← e]
    unfold LossFall.Ls
    rw [e', ef]
    exact o
  refine ls_mono g hg k _ _ ?_ f
  have p := pw_mono ratR.one (ratR.add ratR.one (b2 g)) one_pos.1 (StartSmall.le_l _ _ (b2_nn g hg)) (s + 1)
  have q : ∀ i, pwR ratR ratR.one i = ratR.one := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      show ratR.mul (pwR ratR ratR.one i) ratR.one = ratR.one
      rw [ih]
      exact ratR.one_mul _
  rw [q] at p
  refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 (UVRec.to_sub ratR ratO _ _ p)) ?_
  unfold bar
  generalize pwR ratR (ratR.add ratR.one (b2 g)) (s + 1) = x
  lib_ring

theorem climb (s k : Nat) (a G : Q) (ha : Pos ratR ratO a)
    (S : ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) →
      Ls g' k (bar s g') → Md k g g' (bar s g') (slo s g')) :
    ∀ n g, ratO.le ratR.zero g → ratO.le (b2 g) G → ratO.le (b2 g) (ak a n) → Ls g k (bar s g)
  | 0, g, hg, _, h => zero s g hg (ratO.le_antisymm _ _ (ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.zero a = ratR.zero
      lib_ring))) (b2_nn g hg)) k
  | n + 1, g, hg, hG, h => by
    -- one step from g'
    have step : ∀ g', ratO.le ratR.zero g' → ratO.le (b2 g') G → ratO.le (b2 g') (b2 g) → ratO.le (b2 g) (ratR.add (b2 g') a) → Ls g' k (bar s g') → Ls g k (bar s g) :=
      fun g' hg' h1 h2 h3 f => by
        have t := ls_tan k g g' (bar s g') (slo s g') hg (bar_nn s g' hg') h2 f (S g g' hg hg' h1 h2 h3 f)
        refine ls_mono g hg k _ _ ?_ t
        have d0 := UVRec.to_sub ratR ratO _ _ h2
        have b := bern (ratR.add ratR.one (b2 g')) (ratR.add (b2 g) (ratR.neg (b2 g'))) (one_nn g' hg') d0 s
        have e : ratR.add (ratR.add ratR.one (b2 g')) (ratR.add (b2 g) (ratR.neg (b2 g'))) = ratR.add ratR.one (b2 g) := by
          generalize b2 g = x
          generalize b2 g' = y
          lib_ring
        rw [e] at b
        refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 (UVRec.to_sub ratR ratO _ _ b)) ?_
        unfold bar slo
        generalize pwR ratR (ratR.add ratR.one (b2 g)) (s + 1) = p
        generalize pwR ratR (ratR.add ratR.one (b2 g')) (s + 1) = q
        generalize pwR ratR (ratR.add ratR.one (b2 g')) s = r
        generalize cN ratR (s + 1) = c
        generalize ratR.add (b2 g) (ratR.neg (b2 g')) = d
        generalize l 10170 = z
        lib_ring
    cases ratO.le_total (b2 g) a with
    | inl x =>
      have z0 : b2 ratR.zero = ratR.zero := by
        show ratR.mul ratR.zero (ratR.add ratR.one ratR.one) = ratR.zero
        lib_ring
      have G0 : ratO.le ratR.zero G := ratO.le_trans _ _ _ (b2_nn g hg) hG
      refine step ratR.zero (ratO.le_refl _) ?_ ?_ ?_ (zero s ratR.zero (ratO.le_refl _) z0 k)
      · rw [z0]
        exact G0
      · rw [z0]
        exact b2_nn g hg
      · rw [z0]
        exact ratO.le_trans _ _ _ x (R2aAbs.leq ratR ratO _ _ (by lib_ring))
    | inr x =>
      obtain ⟨g', hg', _, e⟩ := ScaleStep.sub_g g a ratR.zero (ratO.le_refl _) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) x)
      have h2 : ratO.le (b2 g') (b2 g) := by
        rw [e]
        exact StartSmall.le_l _ _ ha.1
      have h1 := ratO.le_trans _ _ _ h2 hG
      have h4 : ratO.le (b2 g') (ak a n) := by
        rw [ak_suc, e] at h
        refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h) ?_
        generalize ak a n = q
        generalize b2 g' = y
        lib_ring
      exact step g' hg' h1 h2 (R2aAbs.leq ratR ratO _ _ e) (climb s k a G ha S n g' hg' h1 h4)

/-- **Band0 from the means of the action** -/
theorem band (s K : Nat) (H : MeanB s K) : Band0 (l 10170) (s + 1) K := fun g hg k hk => by
  obtain ⟨a, ha, S⟩ := H (b2 g) (b2_nn g hg) k hk
  obtain ⟨n, _, hn⟩ := GridAll.ar (b2 g) a ha
  exact climb s k a (b2 g) ha S n g hg (ratO.le_refl _) hn

end BandDer
#print axioms BandDer.pw_nn
#print axioms BandDer.pw_mono
#print axioms BandDer.bern
#print axioms BandDer.c0
#print axioms BandDer.one_nn
#print axioms BandDer.bar_nn
#print axioms BandDer.zero
#print axioms BandDer.climb
#print axioms BandDer.band
