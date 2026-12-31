/-
  ym/CovGap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route e, part 2): the covariant difference has a gap when
  the holonomies in two directions do not commute.
  On a finite list S of sites with two shifts σ, σ' (sums over S do not change under them, and m shifts return to the site), unit quaternions
  U(z), U'(z) on the links and a field A of colour vectors, D A(z) = U(z) A(σ z) U(z)* − A(z):
    walk     along a walk the transported field changes by |D A|, for every background
    site     |u × v|² |A(z)|² ≤ m (Σ_i |D A(σ^i z)|² + Σ_i |D' A(σ'^i z)|²), u and v the vector parts of the two holonomies at z
    gap      **if θ ≤ |u × v|² at every site then θ Σ_z |A(z)|² ≤ m² Σ_z (|D A(z)|² + |D' A(z)|²)**
  The background need not be flat.  This is the gap for functions with values in the colour vectors, that is for the gauge directions; for the links
  (the curl and the time part of ym/BoxAff) it is not derived here.  θ goes to 0 at the commuting holonomies.  Rational numbers.
  Lean 4 core only, no axioms.
-/
import ym.AdGap
import ym.TimeQuad

namespace CovGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr cr)
open SheetSum (qo h4_ext)
open RectStokes
open ExpProdE (sumR)
open SU2Char (cN)
open GaussSum (sm)
open CellLoss (sm_sc sm_ad)
open AdGap (rot df3)

theorem cj0 (h : H4 Q) (a : V3 Q) : cj ratR h ⟨ratR.zero, a⟩ = ⟨ratR.zero, rot ratR h a⟩ := by
  apply h4_ext
  · cases h with | mk w v =>
    cases v
    cases a
    dsimp only [RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring
  · rfl
  · rfl
  · rfl

/-- rotations compose -/
theorem rot_mu (g h : H4 Q) (a : V3 Q) : rot ratR (qm ratR g h) a = rot ratR g (rot ratR h a) := by
  have e : cj ratR (qm ratR g h) ⟨ratR.zero, a⟩ = cj ratR g (cj ratR h ⟨ratR.zero, a⟩) := by
    unfold RectStokes.cj
    rw [qc_qm]
    repeat rw [qm_assoc]
  rw [cj0 h a] at e
  exact congrArg H4.v e

theorem v3_ext (a b : V3 Q) (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.z = b.z) : a = b := by
  cases a
  cases b
  cases h1
  cases h2
  cases h3
  rfl

theorem rot_one (a : V3 Q) : rot ratR (qo ratR) a = a := by
  apply v3_ext <;>
  · cases a
    dsimp only [AdGap.rot, SheetSum.qo, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring

theorem rot_df (g : H4 Q) (a b : V3 Q) : rot ratR g (df3 ratR a b) = df3 ratR (rot ratR g a) (rot ratR g b) := by
  apply v3_ext <;>
  · cases g with | mk w v =>
    cases v
    cases a
    cases b
    dsimp only [AdGap.rot, AdGap.df3, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring

/-- the length does not change -/
theorem rot_nr (g : H4 Q) (a : V3 Q) (u : qn ratR g = ratR.one) : nr ratR (rot ratR g a) = nr ratR a := by
  have e : nr ratR (rot ratR g a) = ratR.mul (ratR.mul (qn ratR g) (qn ratR g)) (nr ratR a) := by
    cases g with | mk w v =>
    cases v
    cases a
    dsimp only [AdGap.rot, RectStokes.cj, TwistGap.qn, TwistGap.nr, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring
  rw [e, u, ratR.one_mul, ratR.one_mul]

section
variable {A : Type} (σ : A → A) (U : A → H4 Q)

/-- the site after i steps -/
def it : Nat → A → A
  | 0, z => z
  | i + 1, z => σ (it i z)
/-- the parallel transport over i steps -/
def tr (z : A) : Nat → H4 Q
  | 0 => qo ratR
  | i + 1 => qm ratR (tr z i) (U (it σ i z))
/-- the length of the covariant difference -/
def dd (F : A → V3 Q) (z : A) : Q := nr ratR (df3 ratR (rot ratR (U z) (F (σ z))) (F z))

variable (uU : ∀ z, qn ratR (U z) = ratR.one)

include uU in
theorem tr_un (z : A) : ∀ i, qn ratR (tr σ U z i) = ratR.one
  | 0 => qo_un ratR
  | i + 1 => un_mul ratR _ _ (tr_un z i) (uU _)

include uU in
/-- **the transported field along a walk** -/
theorem walk (F : A → V3 Q) (z : A) (i : Nat) :
    nr ratR (df3 ratR (rot ratR (tr σ U z (i + 1)) (F (it σ (i + 1) z))) (rot ratR (tr σ U z i) (F (it σ i z)))) = dd σ U F (it σ i z) := by
  show nr ratR (df3 ratR (rot ratR (qm ratR (tr σ U z i) (U (it σ i z))) (F (σ (it σ i z)))) _) = _
  rw [rot_mu, ← rot_df, rot_nr _ _ (tr_un σ U uU z i)]
  rfl

theorem sum_cg (f g : Nat → Q) (h : ∀ i, f i = g i) : ∀ m, sumR ratR f m = sumR ratR g m
  | 0 => rfl
  | m + 1 => by
    show ratR.add (sumR ratR f m) (f m) = ratR.add (sumR ratR g m) (g m)
    rw [sum_cg f g h m, h m]

/-- sums along the walks -/
theorem inv_it (S : List A) (hσ : ∀ G : A → Q, sm ratR (fun z => G (σ z)) S = sm ratR G S) : ∀ (i : Nat) (G : A → Q), sm ratR (fun z => G (it σ i z)) S = sm ratR G S
  | 0, _ => rfl
  | i + 1, G => (inv_it S hσ i (fun z => G (σ z))).trans (hσ G)

theorem walks (S : List A) (hσ : ∀ G : A → Q, sm ratR (fun z => G (σ z)) S = sm ratR G S) (G : A → Q) : ∀ m,
    sm ratR (fun z => sumR ratR (fun i => G (it σ i z)) m) S = ratR.mul (cN ratR m) (sm ratR G S)
  | 0 => by
    have h := sm_sc ratR ratR.zero G S
    refine Eq.trans (CellLoss.sm_cg ratR _ _ (fun z => ?_) S) h
    show ratR.zero = ratR.mul ratR.zero (G z)
    generalize G z = x
    lib_ring
  | m + 1 => by
    refine (sm_ad ratR (fun z => sumR ratR (fun i => G (it σ i z)) m) (fun z => G (it σ m z)) S).trans ?_
    rw [walks S hσ G m, inv_it σ S hσ m G]
    show _ = ratR.mul (ratR.add ratR.one (cN ratR m)) (sm ratR G S)
    generalize sm ratR G S = x
    generalize cN ratR m = y
    lib_ring
end

section
variable {A : Type} (σ σ' : A → A) (U U' : A → H4 Q) (uU : ∀ z, qn ratR (U z) = ratR.one) (uU' : ∀ z, qn ratR (U' z) = ratR.one) (F : A → V3 Q) (m : Nat)

/-- how far the two holonomies at a site are from commuting -/
def hc (z : A) : Q := nr ratR (cr ratR (tr σ U z m).v (tr σ' U' z m).v)

include uU uU' in
/-- **the field at a site** -/
theorem site (z : A) (p : it σ m z = z) (p' : it σ' m z = z) : ratO.le (ratR.mul (hc σ σ' U U' m z) (nr ratR (F z)))
    (ratR.mul (cN ratR m) (ratR.add (sumR ratR (fun i => dd σ U F (it σ i z)) m) (sumR ratR (fun i => dd σ' U' F (it σ' i z)) m))) := by
  have h := AdGap.loops (tr σ U z m) (tr σ' U' z m) (tr_un σ U uU z m) (tr_un σ' U' uU' z m) (F z) m (fun i => rot ratR (tr σ U z i) (F (it σ i z)))
    (fun i => rot ratR (tr σ' U' z i) (F (it σ' i z))) (rot_one _) (rot_one _) (by
      show rot ratR (tr σ U z m) (F (it σ m z)) = _
      rw [p]) (by
      show rot ratR (tr σ' U' z m) (F (it σ' m z)) = _
      rw [p'])
  rw [sum_cg _ _ (walk σ U uU F z) m, sum_cg _ _ (walk σ' U' uU' F z) m] at h
  exact h

include uU uU' in
/-- **the gap of the covariant difference** -/
theorem gap (S : List A) (hσ : ∀ G : A → Q, sm ratR (fun z => G (σ z)) S = sm ratR G S) (hσ' : ∀ G : A → Q, sm ratR (fun z => G (σ' z)) S = sm ratR G S)
    (p : ∀ z, z ∈ S → it σ m z = z) (p' : ∀ z, z ∈ S → it σ' m z = z) (θ : Q) (hθ : ∀ z, z ∈ S → ratO.le θ (hc σ σ' U U' m z)) :
    ratO.le (ratR.mul θ (sm ratR (fun z => nr ratR (F z)) S)) (ratR.mul (ratR.mul (cN ratR m) (cN ratR m)) (sm ratR (fun z => ratR.add (dd σ U F z) (dd σ' U' F z)) S)) := by
  have h := TimeQuad.sums ratR ratO (fun z => nr ratR (F z))
    (fun z => ratR.add (sumR ratR (fun i => dd σ U F (it σ i z)) m) (sumR ratR (fun i => dd σ' U' F (it σ' i z)) m)) θ (cN ratR m) ratR.zero S (fun z hz => by
      refine ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ (site σ σ' U U' uU uU' F m z (p z hz) (p' z hz)) (R2aAbs.leq ratR ratO _ _ (by
        generalize sumR ratR (fun i => dd σ U F (it σ i z)) m = x
        generalize sumR ratR (fun i => dd σ' U' F (it σ' i z)) m = y
        generalize cN ratR m = c
        lib_ring)))
      exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (TwistGap.nr0 ratR ratO (F z)) (to_sub ratR ratO _ _ (hθ z hz))) (by
        generalize nr ratR (F z) = x
        lib_ring))
  rw [sm_ad, walks σ S hσ _ m, walks σ' S hσ' _ m] at h
  refine ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)
  rw [sm_ad]
  generalize sm ratR (fun z => dd σ U F z) S = x
  generalize sm ratR (fun z => dd σ' U' F z) S = y
  generalize cN ratR m = c
  generalize cN ratR S.length = c'
  lib_ring
end

end CovGap
#print axioms CovGap.cj0
#print axioms CovGap.rot_mu
#print axioms CovGap.v3_ext
#print axioms CovGap.rot_one
#print axioms CovGap.rot_df
#print axioms CovGap.rot_nr
#print axioms CovGap.tr_un
#print axioms CovGap.walk
#print axioms CovGap.sum_cg
#print axioms CovGap.inv_it
#print axioms CovGap.walks
#print axioms CovGap.site
#print axioms CovGap.gap
