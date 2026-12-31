/-
  ym/BandStep — T45, CL1-b3 (Band0 and Band, large boxes, step 47m-16b): **the bound of the loss with a running coupling from one step between scales**.
    Step w a B M p   for β' ≥ B, β = β' + a and boxes k + 1 with 1 + β ≤ (2^(k+1))^p: a loss at most c w(k, β') on the box k at β', c ≥ M,
                     gives a loss at most c w(k + 1, β) on the box k + 1 at β (open)
    kbd              in the region (2^k)^p ≤ 1 + b + a k, p ≥ 2, the coupling 1 + b + a k is at most 2 (1 + a)^2 b
    band_step        **BandP and Step with 1 ≤ w ≤ W give Band: the loss on the box k at β = b + a k is at most C b^s, b ≥ B ≥ 1**
    band_all         the same with the constants of ym/BandAll, so that Step (p = 11522) is the only hypothesis
    one_step         Step, the fall below one constant (Low) and bounded coupling (Mid) give OneCell
  The weight w is chosen freely; its quotient w(k + 1, β' + a) / w(k, β') is the error allowed in one step.  It depends on the box as well,
  since the effects of the lattice spacing are expected to be of the order 4^(-k) (an estimate), which no function of β alone covers.  Since w is bounded the errors of all steps
  have a bounded product (for instance w = 2 - B/β, an error of the order 1/β^2).  Only losses above M are compared, and only on boxes
  not covered by BandP.
  Status: Step, Low and Mid are not proved here; Band0, OneCell and T45 stay open.  Lean 4 core only, no axioms.
-/
import ym.BandAll
import ym.ScaleStep

namespace BandStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing LimLe
open UVRec (to_sub of_cert)
open SU2Char (cN)
open YMChain (Pos)
open BoxDbl (b2 b2_nn)
open LossFall (Ls ls_mono)
open LinkIntegral (pwR)
open BandPoly (BandP)
open BandFall (Band Low Mid ak ak_suc one_band)
open ClosedOne (OneCell)

/-- **one step between scales, for large losses and large boxes (open)** -/
def Step (w : Nat → Q → Q) (a B M : Q) (p : Nat) : Prop := ∀ g g' : Q, ratO.le ratR.zero g → ratO.le ratR.zero g' → ratO.le B (b2 g') → b2 g = ratR.add (b2 g') a →
  ∀ k, ratO.le (ratR.add ratR.one (b2 g)) (pwR ratR (cN ratR (2 ^ (k + 1))) p) → ∀ c : Q, ratO.le M c → Ls g' k (ratR.mul c (w k (b2 g'))) → Ls g (k + 1) (ratR.mul c (w (k + 1) (b2 g)))

theorem two_k : ∀ k : Nat, ∃ d, 2 ^ k = k + d + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨d, h⟩ := two_k k
    refine ⟨k + d + d, ?_⟩
    show 2 ^ k * 2 = _
    rw [h]
    lib_nat

theorem pw_ml (x y : Q) : ∀ s, pwR ratR (ratR.mul x y) s = ratR.mul (pwR ratR x s) (pwR ratR y s)
  | 0 => by
    show ratR.one = ratR.mul ratR.one ratR.one
    lib_ring
  | s + 1 => by
    show ratR.mul (pwR ratR (ratR.mul x y) s) (ratR.mul x y) = ratR.mul (ratR.mul (pwR ratR x s) x) (ratR.mul (pwR ratR y s) y)
    rw [pw_ml x y s]
    generalize pwR ratR x s = u
    generalize pwR ratR y s = v
    lib_ring

/-- the factor of the coupling -/
def E (a : Q) : Q := ratR.mul (ratR.mul (ratR.add ratR.one a) (ratR.add ratR.one a)) (ratR.add ratR.one ratR.one)

/-- the inequality between numbers -/
theorem alg (a b x : Q) (a0 : ratO.le ratR.zero a) (b1 : ratO.le ratR.one b) (x0 : ratO.le ratR.zero x)
    (h : ratO.le (ratR.mul x x) (ratR.add (ratR.add ratR.one b) (ratR.mul x a))) :
    ratO.le (ratR.add (ratR.add ratR.one b) (ratR.mul x a)) (ratR.mul (E a) b) := by
  have o0 : ratO.le ratR.zero ratR.one := one_nn
  have b0 := ratO.le_trans _ _ _ o0 b1
  have db := to_sub ratR ratO _ _ b1
  have aa := ratO.mul_nonneg _ _ a0 a0
  have ab := ratO.mul_nonneg _ _ a0 b0
  have aab := ratO.mul_nonneg _ _ a0 ab
  have q0 := ratO.mul_nonneg _ _ (add_nn _ _ o0 (add_nn _ _ (add_nn _ _ a0 a0) aa)) db
  have mid : ratO.le (ratR.add (ratR.add ratR.one b) (ratR.mul x a)) (ratR.mul (ratR.mul (ratR.add ratR.one a) (ratR.add ratR.one a)) (ratR.add ratR.one b)) := by
    cases ratO.le_total x (ratR.add (ratR.add ratR.one a) b) with
    | inl l =>
      have z := add_nn _ _ (ratO.mul_nonneg _ _ a0 (to_sub ratR ratO _ _ l)) (add_nn _ _ a0 (add_nn _ _ ab aab))
      refine of_cert ratR ratO _ _ _ z ?_
      lib_ring
    | inr l =>
      have t := ratO.mul_nonneg _ _ x0 (to_sub ratR ratO _ _ l)
      have t2 : ratO.le ratR.zero (ratR.add (ratR.add ratR.one b) (ratR.neg (ratR.mul (ratR.add ratR.one b) x))) := by
        have v := add_nn _ _ (to_sub ratR ratO _ _ h) t
        have e : ratR.add (ratR.add (ratR.add (ratR.add ratR.one b) (ratR.mul x a)) (ratR.neg (ratR.mul x x))) (ratR.mul x (ratR.add x (ratR.neg (ratR.add (ratR.add ratR.one a) b)))) = ratR.add (ratR.add ratR.one b) (ratR.neg (ratR.mul (ratR.add ratR.one b) x)) := by lib_ring
        rw [e] at v
        exact v
      have z := add_nn _ _ (ratO.mul_nonneg _ _ a0 t2) (add_nn _ _ (ratO.mul_nonneg _ _ ab x0) (ratO.mul_nonneg _ _ (add_nn _ _ a0 aa) (add_nn _ _ o0 b0)))
      refine of_cert ratR ratO _ _ _ z ?_
      lib_ring
  refine ratO.le_trans _ _ _ mid (of_cert ratR ratO _ _ _ q0 ?_)
  unfold E
  lib_ring

/-- **the coupling in the region of BandP** -/
theorem kbd (a b : Q) (p k : Nat) (a0 : ratO.le ratR.zero a) (b1 : ratO.le ratR.one b)
    (h : ratO.le (pwR ratR (cN ratR (2 ^ k)) (2 + p)) (ratR.add ratR.one (ratR.add b (ak a k)))) :
    ratO.le (ratR.add ratR.one (ratR.add b (ak a k))) (ratR.mul (E a) b) := by
  obtain ⟨d, e⟩ := two_k k
  have x0 : ratO.le ratR.zero (cN ratR k) := B2Box.cN_nn ratR ratO one_nn k
  have xn : ratO.le (cN ratR k) (cN ratR (2 ^ k)) := by
    rw [e]
    exact B2Box.cN_le ratR ratO one_nn k (d + 1)
  have n1 : ratO.le ratR.one (cN ratR (2 ^ k)) := by
    rw [e]
    refine of_cert ratR ratO _ _ _ (B2Box.cN_nn ratR ratO one_nn (k + d)) ?_
    show ratR.add (ratR.add ratR.one (cN ratR (k + d))) (ratR.neg ratR.one) = _
    generalize cN ratR (k + d) = z
    lib_ring
  have p2 := Count.pw_mono ratR ratO one_nn _ n1 2 p
  have q2 := TwistGrow.pw_up _ _ x0 xn 2
  have s : ratO.le (ratR.mul (cN ratR k) (cN ratR k)) (ratR.add (ratR.add ratR.one b) (ratR.mul (cN ratR k) a)) := by
    have t := ratO.le_trans _ _ _ q2 (ratO.le_trans _ _ _ p2 h)
    have e1 : pwR ratR (cN ratR k) 2 = ratR.mul (cN ratR k) (cN ratR k) := by
      show ratR.mul (ratR.mul ratR.one (cN ratR k)) (cN ratR k) = _
      generalize cN ratR k = z
      lib_ring
    have e2 : ratR.add ratR.one (ratR.add b (ak a k)) = ratR.add (ratR.add ratR.one b) (ratR.mul (cN ratR k) a) := by
      show ratR.add ratR.one (ratR.add b (ratR.mul (cN ratR k) a)) = _
      generalize cN ratR k = z
      lib_ring
    rw [e1, e2] at t
    exact t
  have r := alg a b (cN ratR k) a0 b1 x0 s
  have e2 : ratR.add ratR.one (ratR.add b (ak a k)) = ratR.add (ratR.add ratR.one b) (ratR.mul (cN ratR k) a) := by
    show ratR.add ratR.one (ratR.add b (ratR.mul (cN ratR k) a)) = _
    generalize cN ratR k = z
    lib_ring
  rw [e2]
  exact r

theorem ri (u v : Q) (h : ratO.le ratR.zero v) : ratO.le u (ratR.add u v) := of_cert ratR ratO _ _ _ h (by lib_ring)

/-- the constant before the weight -/
def D (a C M : Q) (s : Nat) : Q := ratR.add (ratR.mul C (pwR ratR (E a) s)) M

theorem ml (x u v : Q) (x0 : ratO.le ratR.zero x) (h : ratO.le u v) : ratO.le (ratR.mul x u) (ratR.mul x v) :=
  of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ x0 (to_sub ratR ratO _ _ h)) (by lib_ring)

theorem E0 (a : Q) (a0 : ratO.le ratR.zero a) : ratO.le ratR.zero (E a) := by
  have t := add_nn _ _ one_nn a0
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t t) (add_nn _ _ one_nn one_nn)

/-- **the loss along the running coupling, with the weight** -/
theorem run (w : Nat → Q → Q) (a B M C : Q) (s p : Nat) (a0 : ratO.le ratR.zero a) (hB : ratO.le ratR.one B) (M0 : ratO.le ratR.zero M) (C0 : ratO.le ratR.zero C)
    (w1 : ∀ k x, ratO.le B x → ratO.le ratR.one (w k x)) (P : BandP C s (2 + p) 0) (S : Step w a B M (2 + p)) (b : Q) (hb : ratO.le B b) :
    ∀ k g, ratO.le ratR.zero g → b2 g = ratR.add b (ak a k) → Ls g k (ratR.mul (ratR.mul (D a C M s) (pwR ratR b s)) (w k (b2 g))) := by
  have b1 := ratO.le_trans _ _ _ hB hb
  have b0 := ratO.le_trans _ _ _ one_nn b1
  have ps : ratO.le ratR.one (pwR ratR b s) := by
    have t := Count.pw_mono ratR ratO one_nn b b1 0 s
    rw [show 0 + s = s by lib_nat] at t
    exact t
  have p0 := ratO.le_trans _ _ _ one_nn ps
  have es : ratO.le ratR.zero (pwR ratR (E a) s) := by
    have t := TwistGrow.pw_nn (E a) (E0 a a0) s
    exact t
  have c0 := ratO.mul_nonneg _ _ C0 es
  have D0 : ratO.le ratR.zero (D a C M s) := add_nn _ _ c0 M0
  have cM : ratO.le M (ratR.mul (D a C M s) (pwR ratR b s)) := by
    have t := ml _ _ _ D0 ps
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ c0 ?_) t
    unfold D
    generalize ratR.mul C (pwR ratR (E a) s) = z
    lib_ring
  have kn : ∀ k, ratO.le ratR.zero (ak a k) := fun k => ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn k) a0
  have reg : ∀ k g, ratO.le ratR.zero g → b2 g = ratR.add b (ak a k) → ratO.le (pwR ratR (cN ratR (2 ^ k)) (2 + p)) (ratR.add ratR.one (b2 g)) →
      Ls g k (ratR.mul (ratR.mul (D a C M s) (pwR ratR b s)) (w k (b2 g))) := fun k g hg e h => by
    have f := P g hg k (Nat.zero_le k) h
    have wb : ratO.le ratR.one (w k (b2 g)) := w1 k _ (by
      rw [e]
      exact ratO.le_trans _ _ _ hb (ri _ _ (kn k)))
    rw [e] at h
    have q := kbd a b p k a0 b1 h
    have q' := TwistGrow.pw_up _ _ (add_nn _ _ one_nn (add_nn _ _ b0 (kn k))) q s
    rw [pw_ml] at q'
    have r := ml C _ _ C0 q'
    have dw := ratO.le_trans _ _ _ M0 cM
    refine ls_mono g hg k _ _ ?_ f
    show ratO.le (ratR.mul C (pwR ratR (ratR.add ratR.one (b2 g)) s)) _
    have v := ml _ _ _ dw wb
    refine ratO.le_trans _ _ _ ?_ v
    rw [e]
    refine ratO.le_trans _ _ _ r (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ M0 p0) ?_)
    unfold D
    generalize pwR ratR (E a) s = z
    generalize pwR ratR b s = t
    lib_ring
  intro k
  induction k with
  | zero =>
    intro g hg e
    refine reg 0 g hg e ?_
    have o : pwR ratR (cN ratR (2 ^ 0)) (2 + p) = ratR.one := by
      have c1 : cN ratR (2 ^ 0) = ratR.one := by
        show ratR.add ratR.one ratR.zero = ratR.one
        lib_ring
      rw [c1]
      generalize 2 + p = n
      induction n with
      | zero => rfl
      | succ n ih =>
        show ratR.mul (pwR ratR ratR.one n) ratR.one = ratR.one
        rw [ih]
        lib_ring
    rw [o]
    refine of_cert ratR ratO _ _ _ (b2_nn g hg) ?_
    generalize b2 g = z
    lib_ring
  | succ k ih =>
    intro g hg e
    cases ratO.le_total (pwR ratR (cN ratR (2 ^ (k + 1))) (2 + p)) (ratR.add ratR.one (b2 g)) with
    | inl h => exact reg (k + 1) g hg e h
    | inr h =>
      have l : ratO.le (ratR.add B a) (b2 g) := by
        rw [e, ak_suc]
        refine of_cert ratR ratO _ _ _ (add_nn _ _ (to_sub ratR ratO _ _ hb) (kn k)) ?_
        generalize ak a k = z
        lib_ring
      obtain ⟨g', hg', l1, l2⟩ := ScaleStep.sub_g g a B (ratO.le_trans _ _ _ one_nn hB) l
      have e' : b2 g' = ratR.add b (ak a k) := by
        have t : ratR.add (b2 g') (ratR.neg (ratR.neg (ratR.add a (ratR.neg a)))) = ratR.add (ratR.add (b2 g') a) (ratR.neg a) := by
          generalize b2 g' = z
          lib_ring
        have u : ratR.add (b2 g') (ratR.neg (ratR.neg (ratR.add a (ratR.neg a)))) = b2 g' := by
          generalize b2 g' = z
          lib_ring
        rw [← u, t, ← l2, e, ak_suc]
        generalize ak a k = z
        lib_ring
      exact S g g' hg hg' l1 l2 k h _ cM (ih g' hg' e')

/-- **Band from BandP and Step** -/
theorem band_step (w : Nat → Q → Q) (a B M C W : Q) (s p : Nat) (a0 : ratO.le ratR.zero a) (hB : ratO.le ratR.one B) (M0 : ratO.le ratR.zero M) (C0 : ratO.le ratR.zero C)
    (w1 : ∀ k x, ratO.le B x → ratO.le ratR.one (w k x)) (w2 : ∀ k x, ratO.le B x → ratO.le (w k x) W) (P : BandP C s (2 + p) 0) (S : Step w a B M (2 + p)) :
    Band a (ratR.mul (D a C M s) W) s B 0 := fun g hg k _ b hb e => by
  have b0 := ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ hB hb)
  have f := run w a B M C s p a0 hB M0 C0 w1 P S b hb k g hg e
  have D0 : ratO.le ratR.zero (D a C M s) := add_nn _ _ (ratO.mul_nonneg _ _ C0 (TwistGrow.pw_nn (E a) (E0 a a0) s)) M0
  have t := ml _ _ _ (ratO.mul_nonneg _ _ D0 (TwistGrow.pw_nn b b0 s)) (w2 k (b2 g) (by
    rw [e]
    exact ratO.le_trans _ _ _ hb (ri _ _ (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn k) a0))))
  refine ls_mono g hg k _ _ (ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_)) f
  generalize D a C M s = z
  generalize pwR ratR b s = v
  lib_ring

/-- **Band from Step alone** -/
theorem band_all : ∃ (C : Q) (s : Nat), ratO.le ratR.zero C ∧ ∀ (w : Nat → Q → Q) (a B M W : Q), ratO.le ratR.zero a → ratO.le ratR.one B → ratO.le ratR.zero M →
    (∀ k x, ratO.le B x → ratO.le ratR.one (w k x)) → (∀ k x, ratO.le B x → ratO.le (w k x) W) → Step w a B M 11522 → Band a (ratR.mul (D a C M s) W) s B 0 := by
  obtain ⟨C, s, C0, P⟩ := BandAll.all
  exact ⟨C, s, C0, fun w a B M W a0 hB M0 w1 w2 S => band_step w a B M C W s 11520 a0 hB M0 C0 w1 w2 P S⟩

/-- **OneCell from Step, Low and Mid** -/
theorem one_step : ∃ (C : Q) (s : Nat), ratO.le ratR.zero C ∧ ∀ (w : Nat → Q → Q) (a B M W U δ : Q), Pos ratR ratO a → ratO.le ratR.one B → ratO.le ratR.zero M →
    (∀ k x, ratO.le B x → ratO.le ratR.one (w k x)) → (∀ k x, ratO.le B x → ratO.le (w k x) W) → Step w a B M 11522 → Pos ratR ratO δ →
    ratO.le (ratR.mul (ratR.mul (D a C M s) W) (pwR ratR (ratR.add B a) s)) U → Low U δ 0 → Mid (ratR.add B (ak a 0)) → OneCell := by
  obtain ⟨C, s, C0, F⟩ := band_all
  refine ⟨C, s, C0, fun w a B M W U δ ha hB M0 w1 w2 S hδ hU I Z => ?_⟩
  have W0 := ratO.le_trans _ _ _ one_nn (ratO.le_trans _ _ _ (w1 0 B (ratO.le_refl B)) (w2 0 B (ratO.le_refl B)))
  have D0 : ratO.le ratR.zero (D a C M s) := add_nn _ _ (ratO.mul_nonneg _ _ C0 (TwistGrow.pw_nn (E a) (E0 a ha.1) s)) M0
  exact one_band a (ratR.mul (D a C M s) W) B U δ s 0 ha (ratO.mul_nonneg _ _ D0 W0) (ratO.le_trans _ _ _ one_nn hB) hδ hU (F w a B M W ha.1 hB M0 w1 w2 S) I Z

end BandStep
#print axioms BandStep.two_k
#print axioms BandStep.pw_ml
#print axioms BandStep.alg
#print axioms BandStep.kbd
#print axioms BandStep.ml
#print axioms BandStep.E0
#print axioms BandStep.run
#print axioms BandStep.band_step
#print axioms BandStep.band_all
#print axioms BandStep.one_step
#print axioms BandStep.ri
