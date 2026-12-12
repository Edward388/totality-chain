/-
  stmt/clay/UnitRep — T45C-b5c: every point c I + s X of the unit circle of X (dl X = 1, c² + s² = 1) is a finite
  product of exponentials exp(θ X) with real θ (rep_unit).
  Route: a lower bound c ≥ L (GeR) passes to the half-angle point as c' ≥ (1 + L)/2 (ge_aff, ge_sqrt: x ≥ x² − ε
  for 0 ≤ x with x² ≤ 1 + ε), and s'² ≤ (1 − L)/2 (hstep).  From c ≥ −1/8 six halvings reach s² ≤ 9/512 ≤ 1/36,
  hence |s| ≤ 1/6 (abs_of_sq) and c ≥ 0, where CosEq.angle_point gives the angle (rep_angle); squaring back
  (rep_half: (c' I + s' X)² = c I + s X) gives a list of 64 exponentials (rep_ge).  A point with c ≤ 1/8 is
  (−1)·(−c, −s), and −1 = (0 I + 1 X)² (rep_unit; the sign of c is decided at a rational approximation).
  Lean 4 core only, no axioms.
-/
import stmt.clay.ProdList
import stmt.clay.CosEq

namespace Open.YangMillsC.UnitRep

open LibRat Open.YangMills Open.YangMillsC DetChain LibRing LibCS LibGron LibCauchy Open.YangMillsC.CSBound
  Open.YangMillsC.TanSU2 Open.YangMillsC.PowSU2 Open.YangMillsC.Bisect Open.YangMillsC.AngleR Open.YangMillsC.CosEq
  Open.YangMillsC.Normalize Open.YangMillsC.RMAlg Open.YangMillsC.HalfPt Open.YangMillsC.ExpPt Open.YangMillsC.ProdList

local notation "Cl" => LibCauchy.Close LibRat.ratR LibRat.ratPos
local notation "Le" => LibGron.le LibRat.ratR LibRat.ratPos
local notation "hlf" => LibCauchy.half LibRat.ratR LibRat.ratPos LibRat.ratOF

/-! ## rational lemmas -/

theorem hh (x : Q) : x = ratR.add (ratR.mul hf x) (ratR.mul hf x) := by
  have k := hf_two
  calc x = ratR.mul x (ratR.mul hf (LibCauchy.two ratR)) := by rw [k]; lib_ring
    _ = _ := by unfold LibCauchy.two; lib_ring

/-- the next lower bound (1 + L)/2 -/
def nx (L : Q) : Q := ratR.mul hf (ratR.add ratR.one L)

/-- the bound (1 − L)/2 for s'² -/
def lx (L : Q) : Q := ratR.mul hf (sub ratR ratR.one L)

theorem nx_two (L : Q) : ratR.add (nx L) (nx L) = ratR.add ratR.one L := (hh _).symm

/-- t² ≤ B² + B e ⇒ t ≤ B + e -/
theorem side {B e t : Q} (hB : PosE ratR ratPos B) (he : PosE ratR ratPos e)
    (ht : Le (ratR.mul t t) (ratR.add (ratR.mul B B) (ratR.mul B e))) : ratPos.nn (sub ratR (ratR.add B e) t) := by
  cases hs : sgnB (sub ratR (ratR.add B e) t) with
  | true => exact sgnB_t _ hs
  | false =>
    have q := sgnB_f _ hs
    have ht' : ratPos.nn (sub ratR (ratR.add (ratR.mul B B) (ratR.mul B e)) (ratR.mul t t)) := ht
    have D : ratPos.nn (sub ratR t (ratR.add B e)) := by
      rw [show sub ratR t (ratR.add B e) = ratR.neg (sub ratR (ratR.add B e) t) by unfold sub; lib_ring]; exact q
    have Be := ratPos.nn_add _ _ hB.1 he.1
    have hw : ratPos.nn (ratR.neg (ratR.add (ratR.mul B e) (ratR.mul e e))) := by
      rw [show ratR.neg (ratR.add (ratR.mul B e) (ratR.mul e e)) =
        ratR.add (sub ratR (ratR.add (ratR.mul B B) (ratR.mul B e)) (ratR.mul t t))
          (ratR.mul (sub ratR t (ratR.add B e)) (ratR.add (sub ratR t (ratR.add B e)) (ratR.add (ratR.add B e) (ratR.add B e))))
        by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ ht' (ratPos.nn_mul _ _ D (ratPos.nn_add _ _ D (ratPos.nn_add _ _ Be Be)))
    have hle : Le (ratR.mul B e) (ratR.add (ratR.mul B e) (ratR.mul e e)) := by
      show ratPos.nn (sub ratR (ratR.add (ratR.mul B e) (ratR.mul e e)) (ratR.mul B e))
      rw [show sub ratR (ratR.add (ratR.mul B e) (ratR.mul e e)) (ratR.mul B e) = ratR.mul e e by unfold sub; lib_ring]
      exact ratPos.nn_sq e
    have hw0 := ratOF.antisymm _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hB.1 he.1) (ratPos.nn_sq e)) hw
    exact absurd hw0 (LibCRealInv.ne_ge ratR ratPos ratOF (pos_mul hB he) hle)

/-! ## bounds of real sequences -/

/-- eventually x ≥ L − e, for every e > 0 -/
def GeR (L : Q) (x : RS) : Prop := ∀ e, PosE ratR ratPos e → ∃ N, ∀ n, N ≤ n → Le (sub ratR L e) (x n)

/-- eventually y ≤ U + e, for every e > 0 -/
def Ub (U : Q) (y : RS) : Prop := ∀ e, PosE ratR ratPos e → ∃ N, ∀ n, N ≤ n → Le (y n) (ratR.add U e)

def UnitP (c s : RS) : Prop := REq (fun n => ratR.add (ratR.mul (c n) (c n)) (ratR.mul (s n) (s n))) (fun _ => ratR.one)

theorem ge_eqv {L : Q} {x y : RS} (h : GeR L x) (hxy : REq x y) : GeR L y := by
  intro e he
  have k := half_add ratR ratPos ratOF he
  obtain ⟨N1, h1⟩ := h _ (half_pos ratR ratPos ratOF he)
  obtain ⟨N2, h2⟩ := hxy _ (half_pos ratR ratPos ratOF he)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have a : ratPos.nn (sub ratR (x n) (sub ratR L (hlf e))) := h1 n (le_l hn)
  have b : ratPos.nn (sub ratR (hlf e) (sub ratR (x n) (y n))) := (h2 n (le_r hn)).1
  show ratPos.nn (sub ratR (y n) (sub ratR L e))
  have eq : sub ratR (y n) (sub ratR L e) =
      ratR.add (sub ratR (x n) (sub ratR L (hlf e))) (sub ratR (hlf e) (sub ratR (x n) (y n))) := by
    calc sub ratR (y n) (sub ratR L e) = sub ratR (y n) (sub ratR L (ratR.add (hlf e) (hlf e))) := by rw [k]
      _ = _ := by unfold sub; lib_ring
  rw [eq]; exact ratPos.nn_add _ _ a b

theorem ub_eqv {U : Q} {y z : RS} (h : Ub U y) (hzy : REq z y) : Ub U z := by
  intro e he
  have k := half_add ratR ratPos ratOF he
  obtain ⟨N1, h1⟩ := h _ (half_pos ratR ratPos ratOF he)
  obtain ⟨N2, h2⟩ := hzy _ (half_pos ratR ratPos ratOF he)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have a : ratPos.nn (sub ratR (ratR.add U (hlf e)) (y n)) := h1 n (le_l hn)
  have b : ratPos.nn (sub ratR (hlf e) (sub ratR (z n) (y n))) := (h2 n (le_r hn)).1
  show ratPos.nn (sub ratR (ratR.add U e) (z n))
  have eq : sub ratR (ratR.add U e) (z n) =
      ratR.add (sub ratR (ratR.add U (hlf e)) (y n)) (sub ratR (hlf e) (sub ratR (z n) (y n))) := by
    calc sub ratR (ratR.add U e) (z n) = sub ratR (ratR.add U (ratR.add (hlf e) (hlf e))) (z n) := by rw [k]
      _ = _ := by unfold sub; lib_ring
  rw [eq]; exact ratPos.nn_add _ _ a b

theorem ub_mono {U V : Q} {y : RS} (h : Ub U y) (hUV : Le U V) : Ub V y := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn => ?_⟩
  have a : ratPos.nn (sub ratR (ratR.add U e) (y n)) := hN n hn
  have b : ratPos.nn (sub ratR V U) := hUV
  show ratPos.nn (sub ratR (ratR.add V e) (y n))
  rw [show sub ratR (ratR.add V e) (y n) = ratR.add (sub ratR (ratR.add U e) (y n)) (sub ratR V U) by unfold sub; lib_ring]
  exact ratPos.nn_add _ _ a b

/-- x ≥ L ⇒ (1 + x)/2 ≥ (1 + L)/2 -/
theorem ge_aff {L : Q} {x : RS} (h : GeR L x) : GeR (nx L) (fun n => ratR.mul hf (ratR.add ratR.one (x n))) := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn => ?_⟩
  have a : ratPos.nn (sub ratR (x n) (sub ratR L e)) := hN n hn
  show ratPos.nn (sub ratR (ratR.mul hf (ratR.add ratR.one (x n))) (sub ratR (nx L) e))
  rw [hh e]
  rw [show sub ratR (ratR.mul hf (ratR.add ratR.one (x n))) (sub ratR (nx L) (ratR.add (ratR.mul hf e) (ratR.mul hf e))) =
    ratR.add (ratR.mul hf (sub ratR (x n) (sub ratR L e))) (ratR.mul hf e) by unfold nx sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ nn_hf a) (ratPos.nn_mul _ _ nn_hf he.1)

/-- x ≥ L ⇒ (1 − x)/2 ≤ (1 − L)/2 -/
theorem ub_aff {L : Q} {x : RS} (h : GeR L x) : Ub (lx L) (fun n => ratR.mul hf (sub ratR ratR.one (x n))) := by
  intro e he
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn => ?_⟩
  have a : ratPos.nn (sub ratR (x n) (sub ratR L e)) := hN n hn
  show ratPos.nn (sub ratR (ratR.add (lx L) e) (ratR.mul hf (sub ratR ratR.one (x n))))
  rw [hh e]
  rw [show sub ratR (ratR.add (lx L) (ratR.add (ratR.mul hf e) (ratR.mul hf e))) (ratR.mul hf (sub ratR ratR.one (x n))) =
    ratR.add (ratR.mul hf (sub ratR (x n) (sub ratR L e))) (ratR.mul hf e) by unfold lx sub; lib_ring]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ nn_hf a) (ratPos.nn_mul _ _ nn_hf he.1)

/-- 0 ≤ x, x² + y² = 1, x² ≥ L ⇒ x ≥ L (as x ≥ x² up to ε) -/
theorem ge_sqrt {L : Q} {x y : RS} (hx : ∃ N, ∀ n, N ≤ n → ratPos.nn (x n)) (hu : UnitP x y)
    (h : GeR L (fun n => ratR.mul (x n) (x n))) : GeR L x := by
  intro e he
  have k := half_add ratR ratPos ratOF he
  have hp := half_pos ratR ratPos ratOF he
  obtain ⟨N0, h0⟩ := hx
  obtain ⟨N1, h1⟩ := h _ hp
  obtain ⟨N2, h2⟩ := hu _ hp
  refine ⟨N0 + N1 + N2, fun n hn => ?_⟩
  have x0 : ratPos.nn (x n) := h0 n (le_l (le_l hn))
  have a : ratPos.nn (sub ratR (ratR.mul (x n) (x n)) (sub ratR L (hlf e))) := h1 n (le_r (le_l hn))
  have b : ratPos.nn (sub ratR (hlf e)
      (sub ratR (ratR.add (ratR.mul (x n) (x n)) (ratR.mul (y n) (y n))) ratR.one)) := (h2 n (le_r hn)).1
  have c : ratPos.nn (sub ratR (x n) (sub ratR (ratR.mul (x n) (x n)) (hlf e))) := by
    cases hs : sgnB (sub ratR ratR.one (x n)) with
    | true =>
      have q := sgnB_t _ hs
      rw [show sub ratR (x n) (sub ratR (ratR.mul (x n) (x n)) (hlf e)) =
        ratR.add (ratR.mul (x n) (sub ratR ratR.one (x n))) (hlf e) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ x0 q) hp.1
    | false =>
      have q := sgnB_f _ hs
      rw [show sub ratR (x n) (sub ratR (ratR.mul (x n) (x n)) (hlf e)) =
        ratR.add (ratR.add (sub ratR (hlf e) (sub ratR (ratR.add (ratR.mul (x n) (x n)) (ratR.mul (y n) (y n))) ratR.one))
          (ratR.mul (y n) (y n))) (ratR.neg (sub ratR ratR.one (x n))) by unfold sub; lib_ring]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ b (ratPos.nn_sq _)) q
  show ratPos.nn (sub ratR (x n) (sub ratR L e))
  have eq : sub ratR (x n) (sub ratR L e) =
      ratR.add (sub ratR (x n) (sub ratR (ratR.mul (x n) (x n)) (hlf e)))
        (sub ratR (ratR.mul (x n) (x n)) (sub ratR L (hlf e))) := by
    calc sub ratR (x n) (sub ratR L e) = sub ratR (x n) (sub ratR L (ratR.add (hlf e) (hlf e))) := by rw [k]
      _ = _ := by unfold sub; lib_ring
  rw [eq]; exact ratPos.nn_add _ _ c a

/-- s² ≤ B² (up to ε) ⇒ |s| ≤ B -/
theorem abs_of_sq {B : Q} (hB : PosE ratR ratPos B) {s : RS} (h : Ub (ratR.mul B B) (fun n => ratR.mul (s n) (s n))) :
    AbsLe B s := by
  intro e he
  obtain ⟨N, hN⟩ := h _ (pos_mul hB he)
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · have := side hB he (hN n hn)
    show ratPos.nn (sub ratR (ratR.add B e) (sub ratR (s n) ratR.zero))
    rw [show sub ratR (s n) ratR.zero = s n by unfold sub; lib_ring]; exact this
  · have h2 : Le (ratR.mul (ratR.neg (s n)) (ratR.neg (s n))) (ratR.add (ratR.mul B B) (ratR.mul B e)) := by
      have := hN n hn
      show ratPos.nn (sub ratR (ratR.add (ratR.mul B B) (ratR.mul B e)) (ratR.mul (ratR.neg (s n)) (ratR.neg (s n))))
      rw [show ratR.mul (ratR.neg (s n)) (ratR.neg (s n)) = ratR.mul (s n) (s n) by lib_ring]; exact this
    have := side hB he h2
    show ratPos.nn (sub ratR (ratR.add B e) (sub ratR ratR.zero (s n)))
    rw [show sub ratR ratR.zero (s n) = ratR.neg (s n) by unfold sub; lib_ring]; exact this

theorem nonneg_of_ge {L : Q} (hL : ratPos.nn L) {x : RS} (h : GeR L x) : NonNegR x := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  refine ⟨N, fun n hn => ?_⟩
  have a : ratPos.nn (sub ratR (x n) (sub ratR L e)) := hN n hn
  show ratPos.nn (sub ratR (x n) (ratR.neg e))
  rw [show sub ratR (x n) (ratR.neg e) = ratR.add (sub ratR (x n) (sub ratR L e)) L by unfold sub; lib_ring]
  exact ratPos.nn_add _ _ a hL

/-! ## one halving step -/

theorem hstep (L : Q) (hp : PosE ratR ratPos (nx L)) (c s : RS) (hc : RCauchy c) (hs : RCauchy s) (hu : UnitP c s)
    (hg : GeR L c) :
    ∃ c' s' : RS, RCauchy c' ∧ RCauchy s' ∧ UnitP c' s' ∧
      REq (fun n => sub ratR (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))) c ∧
      REq (fun n => ratR.mul (LibCauchy.two ratR) (ratR.mul (c' n) (s' n))) s ∧
      GeR (nx L) c' ∧ Ub (lx L) (fun n => ratR.mul (s' n) (s' n)) := by
  have hlow : ∃ N, ∀ n, N ≤ n → Le (nx L) (ratR.add ratR.one (c n)) := by
    obtain ⟨N, hN⟩ := hg _ hp
    refine ⟨N, fun n hn => ?_⟩
    have a : ratPos.nn (sub ratR (c n) (sub ratR L (nx L))) := hN n hn
    show ratPos.nn (sub ratR (ratR.add ratR.one (c n)) (nx L))
    rw [show sub ratR (ratR.add ratR.one (c n)) (nx L) =
      ratR.add (sub ratR (c n) (sub ratR L (nx L))) (sub ratR (ratR.add ratR.one L) (ratR.add (nx L) (nx L))) by
        unfold sub; lib_ring, nx_two]
    rw [show sub ratR (ratR.add ratR.one L) (ratR.add ratR.one L) = ratR.zero by unfold sub; lib_ring]
    rw [show ratR.add (sub ratR (c n) (sub ratR L (nx L))) ratR.zero = sub ratR (c n) (sub ratR L (nx L)) by lib_ring]
    exact a
  obtain ⟨r, c', s', _, hc', hs', hu', hpos, hcc, hss, _, _, _⟩ := half_pt c s hc hs hu hp hlow
  have kf : RCauchy (fun _ => hf) := cK hf
  have ec : REq (fun n => ratR.mul (c' n) (c' n)) (fun n => ratR.mul hf (ratR.add ratR.one (c n))) := by
    refine eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => ?_⟩) (eM kf (cA c1 hc) (eqv_refl ratR ratPos _) (eA hu' hcc))
    show ratR.mul (c' n) (c' n) = ratR.mul hf (ratR.add (ratR.add (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n)))
      (sub ratR (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))))
    calc ratR.mul (c' n) (c' n) = ratR.add (ratR.mul hf (ratR.mul (c' n) (c' n))) (ratR.mul hf (ratR.mul (c' n) (c' n))) :=
          hh _
      _ = _ := by unfold sub; lib_ring
  have es : REq (fun n => ratR.mul (s' n) (s' n)) (fun n => ratR.mul hf (sub ratR ratR.one (c n))) := by
    refine eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => ?_⟩) (eM kf (cS' c1 hc) (eqv_refl ratR ratPos _) (eS hu' hcc))
    show ratR.mul (s' n) (s' n) = ratR.mul hf (sub ratR (ratR.add (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n)))
      (sub ratR (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))))
    calc ratR.mul (s' n) (s' n) = ratR.add (ratR.mul hf (ratR.mul (s' n) (s' n))) (ratR.mul hf (ratR.mul (s' n) (s' n))) :=
          hh _
      _ = _ := by unfold sub; lib_ring
  have g2 : GeR (nx L) (fun n => ratR.mul (c' n) (c' n)) := ge_eqv (ge_aff hg) (eqv_symm ratR ratPos ec)
  exact ⟨c', s', hc', hs', hu', hcc, hss, ge_sqrt hpos hu' g2, ub_eqv (ub_aff hg) es⟩

/-! ## products of exponentials -/

/-- every factor is exp(θ X) with a real (Cauchy) θ -/
def AllX (X : LM) (l : List (RS × LM)) : Prop := ∀ rX, rX ∈ l → RCauchy rX.1 ∧ rX.2 = X

/-- c I + s X is a finite product of exponentials exp(θ X) -/
def Rep (X : LM) (c s : RS) : Prop :=
  ∃ l : List (RS × LM), FacC l ∧ AllX X l ∧ rmEq 2 (rmProdExp 2 l) (rmPt X c s)

theorem rcm_of_eq {A B : RM} (h : rmEq 2 A B) (hB : RCm B) : RCm A := fun i j hi hj =>
  ⟨cauchy_of_eqv (hB i j hi hj).1 (h i j hi hj).1, cauchy_of_eqv (hB i j hi hj).2 (h i j hi hj).2⟩

theorem rep_congr {X : LM} {c s c' s' : RS} (hc' : RCauchy c') (hs' : RCauchy s') (h : Rep X c s)
    (ec : REq c c') (es : REq s s') : Rep X c' s' := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1, h2, rmEq_trans h3 (pt_congr X hc' hs' ec es)⟩

theorem rep_angle (X : LM) (e : Ent X) {θ c s : RS} (hθ : RCauchy θ) (hc : RCauchy c) (hs : RCauchy s)
    (hcθ : REq (RExpE.cS X θ) c) (hsθ : REq (RExpE.sS X θ) s) : Rep X c s := by
  have hE : RCm (rmExp 2 θ X) :=
    rcm_of_eq (exp_pt X e θ) (pt_cauchy X (cauchy_of_eqv hc hcθ) (cauchy_of_eqv hs hsθ))
  refine ⟨[(θ, X)], fun rX hm => ?_, fun rX hm => ?_, ?_⟩
  · cases hm with
    | head => exact hE
    | tail _ h => cases h
  · cases hm with
    | head => exact ⟨hθ, rfl⟩
    | tail _ h => cases h
  · show rmEq 2 (rmMul 2 (rmExp 2 θ X) rmOne) (rmPt X c s)
    exact rmEq_trans (ProdList.mul_one _) (rmEq_trans (exp_pt X e θ) (pt_congr X hc hs hcθ hsθ))

theorem allx_app {X : LM} {l1 l2 : List (RS × LM)} (h1 : AllX X l1) (h2 : AllX X l2) : AllX X (l1 ++ l2) :=
  fun rX hm => by
    cases mem_app hm with
    | inl h => exact h1 rX h
    | inr h => exact h2 rX h

/-- **products of points** -/
theorem rep_mul (X : LM) (e : Ent X) (h1 : dl X = ratR.one) {c1 s1 c2 s2 : RS}
    (hc1 : RCauchy c1) (hs1 : RCauchy s1) (hc2 : RCauchy c2) (hs2 : RCauchy s2)
    (r1 : Rep X c1 s1) (r2 : Rep X c2 s2) :
    Rep X (fun n => sub ratR (ratR.mul (c1 n) (c2 n)) (ratR.mul (s1 n) (s2 n)))
      (fun n => ratR.add (ratR.mul (c1 n) (s2 n)) (ratR.mul (s1 n) (c2 n))) := by
  obtain ⟨l1, f1, a1, q1⟩ := r1
  obtain ⟨l2, f2, a2, q2⟩ := r2
  refine ⟨l1 ++ l2, fac_app f1 f2, allx_app a1 a2, ?_⟩
  refine rmEq_trans (prod_app l2 f2 l1 f1) (rmEq_trans
    (rmMul_congr (prod_cauchy l1 f1) (pt_cauchy X hc2 hs2) q1 q2) (rmEq_trans (pt_mul X e c1 s1 c2 s2) ?_))
  refine pt_congr X (cS' (cM hc1 hc2) (cM hs1 hs2)) (cA (cM hc1 hs2) (cM hs1 hc2)) (eqv_ev ⟨0, fun n _ => ?_⟩)
    (eqv_refl ratR ratPos _)
  show sub ratR (ratR.mul (c1 n) (c2 n)) (ratR.mul (dl X) (ratR.mul (s1 n) (s2 n))) =
    sub ratR (ratR.mul (c1 n) (c2 n)) (ratR.mul (s1 n) (s2 n))
  rw [h1]; unfold sub; lib_ring

/-- **squaring back the half-angle point** -/
theorem rep_half (X : LM) (e : Ent X) (h1 : dl X = ratR.one) {c s c' s' : RS} (hc : RCauchy c) (hs : RCauchy s)
    (hc' : RCauchy c') (hs' : RCauchy s') (r : Rep X c' s')
    (ec : REq (fun n => sub ratR (ratR.mul (c' n) (c' n)) (ratR.mul (s' n) (s' n))) c)
    (es : REq (fun n => ratR.mul (LibCauchy.two ratR) (ratR.mul (c' n) (s' n))) s) : Rep X c s :=
  rep_congr hc hs (rep_mul X e h1 hc' hs' hc' hs' r r) ec
    (eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
      show ratR.add (ratR.mul (c' n) (s' n)) (ratR.mul (s' n) (c' n)) =
        ratR.mul (LibCauchy.two ratR) (ratR.mul (c' n) (s' n))
      unfold LibCauchy.two; lib_ring⟩) es)

/-! ## the halving chain -/

theorem rep_last (X : LM) (e : Ent X) (h1 : dl X = ratR.one) (hd : Cl ratR.one (dl X) ratR.zero) (L : Q) (hp : PosE ratR ratPos (nx L)) (hb : Le (lx L) (ratR.mul c6 c6)) (c s : RS)
    (hc : RCauchy c) (hs : RCauchy s) (hu : UnitP c s) (hg : GeR L c) : Rep X c s := by
  obtain ⟨c', s', hc', hs', hu', hcc, hss, hg', hub⟩ := hstep L hp c s hc hs hu hg
  obtain ⟨θ, hθ, _, hcθ, hsθ⟩ :=
    angle_point X hd h1 c' s' hs' hu' (nonneg_of_ge hp.1 hg') (abs_of_sq c6_pos (ub_mono hub hb))
  exact rep_half X e h1 hc hs hc' hs' (rep_angle X e hθ hc' hs' hcθ hsθ) hcc hss

theorem rep_prev (X : LM) (e : Ent X) (h1 : dl X = ratR.one) (L : Q) (hp : PosE ratR ratPos (nx L))
    (H : ∀ c s : RS, RCauchy c → RCauchy s → UnitP c s → GeR (nx L) c → Rep X c s) (c s : RS)
    (hc : RCauchy c) (hs : RCauchy s) (hu : UnitP c s) (hg : GeR L c) : Rep X c s := by
  obtain ⟨c', s', hc', hs', hu', hcc, hss, hg', _⟩ := hstep L hp c s hc hs hu hg
  exact rep_half X e h1 hc hs hc' hs' (H c' s' hc' hs' hu' hg') hcc hss

/-- −1/8 -/
def m8 : Q := ratR.neg (ratR.mul hf (ratR.mul hf hf))

set_option maxRecDepth 100000 in
theorem p0 : PosE ratR ratPos (nx m8) := ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
set_option maxRecDepth 100000 in
theorem p1 : PosE ratR ratPos (nx (nx m8)) := ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
set_option maxRecDepth 100000 in
theorem p2 : PosE ratR ratPos (nx (nx (nx m8))) := ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
set_option maxRecDepth 100000 in
theorem p3 : PosE ratR ratPos (nx (nx (nx (nx m8)))) :=
  ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
set_option maxRecDepth 100000 in
theorem p4 : PosE ratR ratPos (nx (nx (nx (nx (nx m8))))) :=
  ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
set_option maxRecDepth 100000 in
theorem p5 : PosE ratR ratPos (nx (nx (nx (nx (nx (nx m8)))))) :=
  ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩
set_option maxRecDepth 100000 in
theorem b5 : Le (lx (nx (nx (nx (nx (nx m8)))))) (ratR.mul c6 c6) := sgnB_t _ rfl

/-- **every unit point with c ≥ −1/8 is a product of 64 exponentials** -/
theorem rep_ge (X : LM) (e : Ent X) (h1 : dl X = ratR.one) (hd : Cl ratR.one (dl X) ratR.zero) (c s : RS) (hc : RCauchy c) (hs : RCauchy s) (hu : UnitP c s) (hg : GeR m8 c) : Rep X c s :=
  rep_prev X e h1 m8 p0 (rep_prev X e h1 _ p1 (rep_prev X e h1 _ p2 (rep_prev X e h1 _ p3 (rep_prev X e h1 _ p4
    (rep_last X e h1 hd _ p5 b5))))) c s hc hs hu hg

/-- 1/8 -/
theorem p8 : PosE ratR ratPos (ratR.mul hf (ratR.mul hf hf)) :=
  ⟨sgnB_t _ rfl, fun h => absurd (congrArg Q.num h) (by decide)⟩

/-- **every point of the unit circle of X is a finite product of exponentials exp(θ X)** -/
theorem rep_unit (X : LM) (e : Ent X) (h1 : dl X = ratR.one) (hd : Cl ratR.one (dl X) ratR.zero) (c s : RS) (hc : RCauchy c) (hs : RCauchy s) (hu : UnitP c s) : Rep X c s := by
  obtain ⟨N, hN⟩ := hc _ p8
  cases hsg : sgnB (c N) with
  | true =>
    have q := sgnB_t _ hsg
    refine rep_ge X e h1 hd c s hc hs hu (fun ε hε => ⟨N, fun n hn => ?_⟩)
    have a : ratPos.nn (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (c N) (c n))) :=
      (hN N n (Nat.le_refl N) hn).1
    show ratPos.nn (sub ratR (c n) (sub ratR m8 ε))
    rw [show sub ratR (c n) (sub ratR m8 ε) =
      ratR.add (ratR.add (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (c N) (c n))) (c N)) ε by
        unfold m8 sub; lib_ring]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ a q) hε.1
  | false =>
    have q := sgnB_f _ hsg
    have hnc : RCauchy (fun n => ratR.neg (c n)) := cN hc
    have hns : RCauchy (fun n => ratR.neg (s n)) := cN hs
    -- the point (−c, −s)
    have r2 : Rep X (fun n => ratR.neg (c n)) (fun n => ratR.neg (s n)) := by
      refine rep_ge X e h1 hd _ _ hnc hns ?_ (fun ε hε => ⟨N, fun n hn => ?_⟩)
      · exact eqv_trans ratR ratPos ratOF (eqv_ev ⟨0, fun n _ => by
          show ratR.add (ratR.mul (ratR.neg (c n)) (ratR.neg (c n))) (ratR.mul (ratR.neg (s n)) (ratR.neg (s n))) =
            ratR.add (ratR.mul (c n) (c n)) (ratR.mul (s n) (s n))
          lib_ring⟩) hu
      · have a : ratPos.nn (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (c n) (c N))) :=
          (hN N n (Nat.le_refl N) hn).2
        show ratPos.nn (sub ratR (ratR.neg (c n)) (sub ratR m8 ε))
        rw [show sub ratR (ratR.neg (c n)) (sub ratR m8 ε) =
          ratR.add (ratR.add (sub ratR (ratR.mul hf (ratR.mul hf hf)) (sub ratR (c n) (c N))) (ratR.neg (c N))) ε by
            unfold m8 sub; lib_ring]
        exact ratPos.nn_add _ _ (ratPos.nn_add _ _ a q) hε.1
    -- the point (0, 1), and (−1, 0) = (0, 1)²
    have r01 : Rep X z0 one1 := by
      refine rep_ge X e h1 hd _ _ cz c1 ?_ (fun ε hε => ⟨0, fun n _ => ?_⟩)
      · exact eqv_ev ⟨0, fun n _ => by
          show ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.one ratR.one) = ratR.one; lib_ring⟩
      · show ratPos.nn (sub ratR ratR.zero (sub ratR m8 ε))
        rw [show sub ratR ratR.zero (sub ratR m8 ε) = ratR.add (ratR.mul hf (ratR.mul hf hf)) ε by unfold m8 sub; lib_ring]
        exact ratPos.nn_add _ _ p8.1 hε.1
    have hm1 : RCauchy (fun _ => ratR.neg ratR.one) := cK _
    have r10 : Rep X (fun _ => ratR.neg ratR.one) z0 :=
      rep_half X e h1 hm1 cz cz c1 r01
        (eqv_ev ⟨0, fun n _ => by
          show sub ratR (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.one ratR.one) = ratR.neg ratR.one
          unfold sub; lib_ring⟩)
        (eqv_ev ⟨0, fun n _ => by
          show ratR.mul (LibCauchy.two ratR) (ratR.mul ratR.zero ratR.one) = ratR.zero
          lib_ring⟩)
    exact rep_congr hc hs (rep_mul X e h1 hm1 cz hnc hns r10 r2)
      (eqv_ev ⟨0, fun n _ => by
        show sub ratR (ratR.mul (ratR.neg ratR.one) (ratR.neg (c n))) (ratR.mul ratR.zero (ratR.neg (s n))) = c n
        unfold sub; lib_ring⟩)
      (eqv_ev ⟨0, fun n _ => by
        show ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.neg (s n))) (ratR.mul ratR.zero (ratR.neg (c n))) = s n
        lib_ring⟩)


end Open.YangMillsC.UnitRep

#print axioms Open.YangMillsC.UnitRep.hh
#print axioms Open.YangMillsC.UnitRep.nx_two
#print axioms Open.YangMillsC.UnitRep.side
#print axioms Open.YangMillsC.UnitRep.ge_eqv
#print axioms Open.YangMillsC.UnitRep.ub_eqv
#print axioms Open.YangMillsC.UnitRep.ub_mono
#print axioms Open.YangMillsC.UnitRep.ge_aff
#print axioms Open.YangMillsC.UnitRep.ub_aff
#print axioms Open.YangMillsC.UnitRep.ge_sqrt
#print axioms Open.YangMillsC.UnitRep.abs_of_sq
#print axioms Open.YangMillsC.UnitRep.nonneg_of_ge
#print axioms Open.YangMillsC.UnitRep.hstep
#print axioms Open.YangMillsC.UnitRep.rcm_of_eq
#print axioms Open.YangMillsC.UnitRep.rep_congr
#print axioms Open.YangMillsC.UnitRep.rep_angle
#print axioms Open.YangMillsC.UnitRep.allx_app
#print axioms Open.YangMillsC.UnitRep.rep_mul
#print axioms Open.YangMillsC.UnitRep.rep_half
#print axioms Open.YangMillsC.UnitRep.rep_last
#print axioms Open.YangMillsC.UnitRep.rep_prev
#print axioms Open.YangMillsC.UnitRep.p0
#print axioms Open.YangMillsC.UnitRep.p5
#print axioms Open.YangMillsC.UnitRep.b5
#print axioms Open.YangMillsC.UnitRep.rep_ge
#print axioms Open.YangMillsC.UnitRep.p8
#print axioms Open.YangMillsC.UnitRep.rep_unit
