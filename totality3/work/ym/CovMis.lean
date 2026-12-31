/-
  ym/CovMis — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e7): the mismatch of ym/CovDuh on the lattice, bounded by the curvature.
    com_d    **the commutator [d_i, d_k] f at x is at most e |f| at one site, 4 |Im P|² ≤ e² for the plaquette P at x in the directions i, k** (the companion of CurvLap.com_b for two forward differences)
    kB       the bound of [d_i, S] g at x from a bound s of |g| and bounds E of the curvature: h Σ_k (E |∂_k g| + |∂_k' (E g)|), written with the values of s at the neighbours
    one      |[d_i, S] g| ≤ kB s for every field g with |g| ≤ s
    mis      **|d_i Sⁿ f − Sⁿ d_i f| is at most the sum over m < n of free averages of kB (Sᵐ s)**, for every configuration whose curvature is bounded by E
  The differences of g are bounded here by the values of g, so the gain of ym/DiffKer is not used, and E is any bound at every site.  DefClos.FamB, Band0, OneCell and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CovDuh

namespace CovMis

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum CurlVar DiaMag CurvLap CurvTel CovDuh
open CurlOp (rv)
open OpHodge (t2)
open CubeBian (pq)
open RectStokes (qm_assoc qc_qm qm_one qn_qc)
open SU2Char (cN)

theorem nr_ng (v : V3 Q) : nr ratR (ng ratR v) = nr ratR v := by
  cases v with | mk a b c =>
  dsimp only [nr, dot, ng]
  lib_ring

/-- b* a is a conjugate of a b* -/
theorem cj (a b : H4 Q) (hb : qn ratR b = ratR.one) : qm ratR (qc ratR b) a = qm ratR (qm ratR (qc ratR b) (qm ratR a (qc ratR b))) (qc ratR (qc ratR b)) := by
  rw [TwoBg.qcc, qm_assoc, qm_assoc, lq b hb, qm_one]

/-- a product of two bounds -/
theorem pb (v w : V3 Q) (e s : Q) (h : ratO.le (nr ratR v) (ratR.mul (ratR.mul e e) (nr ratR w))) (hw : ratO.le (nr ratR w) (ratR.mul s s)) : ratO.le (nr ratR v) (ratR.mul (ratR.mul e s) (ratR.mul e s)) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (ratO.mul_nonneg _ _ (SphPos.sq0 e) (to_sub ratR ratO _ _ hw))) ?_
  generalize nr ratR v = x
  generalize nr ratR w = y
  lib_ring

section
variable {S D : Type} (u : D → S → H4 Q) (σ τ : D → S → S) (hu : ∀ i x, qn ratR (u i x) = ratR.one)
  (st : ∀ i x, σ i (τ i x) = x) (ts : ∀ i x, τ i (σ i x) = x) (sc' : ∀ i j x, σ i (σ j x) = σ j (σ i x))

include hu sc' in
/-- **two forward differences** -/
theorem com_d (i k : D) (f : S → V3 Q) (x : S) (e : Q) (he : ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR (cw u σ i k x))) (ratR.mul e e)) :
    ratO.le (nr ratR (cm (Us u σ k) (Us u σ i) f x)) (ratR.mul (ratR.mul e e) (nr ratR (f (σ k (σ i x))))) := by
  rw [cm_e _ _ (us_l u σ k) (us_l u σ i)]
  show ratO.le (nr ratR (ad ratR (rv (u i x) (rv (u k (σ i x)) (f (σ k (σ i x))))) (ng ratR (rv (u k x) (rv (u i (σ k x)) (f (σ i (σ k x)))))))) _
  rw [sc' i k, ← rv_mul, ← rv_mul]
  have ub : qn ratR (qm ratR (u k x) (u i (σ k x))) = ratR.one := by
    rw [SheetSum.qn_mul, hu, hu]
    exact ratR.one_mul _
  refine DiaDif.rot _ _ ?_ ub e ?_ _
  · rw [SheetSum.qn_mul, hu, hu]
    exact ratR.one_mul _
  · have p : cw u σ i k x = (qm ratR (qm ratR (u i x) (u k (σ i x))) (qc ratR (qm ratR (u k x) (u i (σ k x))))).v := by
      unfold cw pl pq
      rw [qc_qm]
    rw [cj _ _ ub, im_c _ _ ((qn_qc ratR _).trans ub), ← p]
    exact he

theorem mj_a (f g : S → V3 Q) (s r : S → Q) (hf : Mj f s) (hg : Mj g r) : Mj (fa f g) (fun x => ratR.add (s x) (r x)) := fun x =>
  ⟨nn_add ratR ratO _ _ (hf x).1 (hg x).1, tri _ _ _ _ (hf x).1 (hg x).1 (hf x).2 (hg x).2⟩

include hu in
theorem mj_us (k : D) (f : S → V3 Q) (s : S → Q) (hf : Mj f s) : Mj (dd (Us u σ k) f) (fun x => ratR.add (s (σ k x)) (s x)) := fun x => by
  refine ⟨nn_add ratR ratO _ _ (hf _).1 (hf x).1, tri _ _ _ _ (hf _).1 (hf x).1 ?_ ?_⟩
  · show ratO.le (nr ratR (rv (u k x) (f (σ k x)))) _
    rw [CurlOp.rv_n, hu]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (hf (σ k x)).2
    generalize nr ratR (f (σ k x)) = y
    lib_ring
  · rw [nr_ng]
    exact (hf x).2

include hu in
theorem mj_ur (k : D) (f : S → V3 Q) (s : S → Q) (hf : Mj f s) : Mj (dd (Ur u τ k) f) (fun x => ratR.add (s (τ k x)) (s x)) := fun x => by
  refine ⟨nn_add ratR ratO _ _ (hf _).1 (hf x).1, tri _ _ _ _ (hf _).1 (hf x).1 ?_ ?_⟩
  · show ratO.le (nr ratR (rv (qc ratR (u k (τ k x))) (f (τ k x)))) _
    rw [CurlOp.rv_n, qn_qc, hu]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (hf (τ k x)).2
    generalize nr ratR (f (τ k x)) = y
    lib_ring
  · rw [nr_ng]
    exact (hf x).2

/-- one direction of the bound -/
def k1 (i : D) (E : D → D → S → Q) (s : S → Q) (k : D) (x : S) : Q :=
  ratR.add (ratR.mul (E k i (τ k x)) (ratR.add (s (σ k (σ i (τ k x)))) (s (σ i (τ k x)))))
    (ratR.add (ratR.mul (E i k (τ k x)) (s (σ k (σ i (τ k x))))) (ratR.mul (E i k x) (s (σ k (σ i x)))))
/-- the sum over the directions -/
def k2 (i : D) (E : D → D → S → Q) (s : S → Q) : List D → S → Q
  | [], _ => ratR.zero
  | k :: l, x => ratR.add (k1 σ τ i E s k x) (k2 i E s l x)
/-- **the bound of the mismatch** -/
def kB (h : Q) (l : List D) (i : D) (E : D → D → S → Q) (s : S → Q) (x : S) : Q := ratR.mul h (k2 σ τ i E s l x)

variable (E : D → D → S → Q) (E0 : ∀ i j x, ratO.le ratR.zero (E i j x)) (hE : ∀ i j x, ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR (cw u σ i j x))) (ratR.mul (E i j x) (E i j x)))

include hu st ts sc' E0 hE in
theorem dir (i k : D) (g : S → V3 Q) (s : S → Q) (hg : Mj g s) :
    Mj (fa (cd (dd (Us u σ i)) (dd (Ur u τ k)) (dd (Us u σ k) g)) (dd (Ur u τ k) (cd (dd (Us u σ i)) (dd (Us u σ k)) g))) (k1 σ τ i E s k) := by
  refine mj_a _ _ _ _ (fun x => ?_) (mj_ur u τ hu k _ (fun x => ratR.mul (E i k x) (s (σ k (σ i x)))) (fun x => ?_))
  · have m := mj_us u σ hu k g s hg (σ i (τ k x))
    refine ⟨ratO.mul_nonneg _ _ (E0 _ _ _) m.1, pb _ _ _ _ ?_ m.2⟩
    have b := com_b u σ τ hu st ts sc' k i (dd (Us u σ k) g) x (E k i (τ k x)) (hE k i (τ k x))
    have e : cd (dd (Us u σ i)) (dd (Ur u τ k)) (dd (Us u σ k) g) x = ng ratR (cm (Us u σ i) (Ur u τ k) (dd (Us u σ k) g) x) := by
      show ad ratR (dd (Us u σ i) (dd (Ur u τ k) (dd (Us u σ k) g)) x) (ng ratR (dd (Ur u τ k) (dd (Us u σ i) (dd (Us u σ k) g)) x)) =
        ng ratR (ad ratR (dd (Ur u τ k) (dd (Us u σ i) (dd (Us u σ k) g)) x) (ng ratR (dd (Us u σ i) (dd (Ur u τ k) (dd (Us u σ k) g)) x)))
      generalize dd (Us u σ i) (dd (Ur u τ k) (dd (Us u σ k) g)) x = a
      generalize dd (Ur u τ k) (dd (Us u σ i) (dd (Us u σ k) g)) x = b
      apply v3_ext <;>
      · dsimp only [ad, ng]
        lib_ring
    rw [e, nr_ng]
    exact b
  · exact ⟨ratO.mul_nonneg _ _ (E0 _ _ _) (hg _).1, pb _ _ _ _ (com_d u σ hu sc' i k g x (E i k x) (hE i k x)) (hg _).2⟩

include hu st ts sc' E0 hE in
theorem dirs (i : D) (g : S → V3 Q) (s : S → Q) (hg : Mj g s) : ∀ l : List D,
    Mj (fsm (fun k => fa (cd (dd (Us u σ i)) (dd (Ur u τ k)) (dd (Us u σ k) g)) (dd (Ur u τ k) (cd (dd (Us u σ i)) (dd (Us u σ k)) g))) l) (k2 σ τ i E s l)
  | [] => fun x => ⟨ratO.le_refl _, R2aAbs.leq ratR ratO _ _ (by
      show nr ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ = ratR.mul ratR.zero ratR.zero
      dsimp only [nr, dot]
      lib_ring)⟩
  | k :: l => mj_a _ _ _ _ (dir u σ τ hu st ts sc' E E0 hE i k g s hg) (dirs i g s hg l)

include hu st ts sc' E0 hE in
/-- **one step** -/
theorem one (h : Q) (h0 : ratO.le ratR.zero h) (l : List D) (i : D) (g : S → V3 Q) (s : S → Q) (hg : Mj g s) : Mj (cd (dd (Us u σ i)) (Sm h (La u σ τ l)) g) (kB σ τ h l i E s) := fun x => by
  have a := dirs u σ τ hu st ts sc' E E0 hE i g s hg l x
  refine ⟨ratO.mul_nonneg _ _ h0 a.1, ?_⟩
  rw [com u σ τ (dd (Us u σ i)) (dq_c _ (uq u σ i))]
  refine pb _ _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) a.2
  generalize fsm (fun k => fa (cd (dd (Us u σ i)) (dd (Ur u τ k)) (dd (Us u σ k) g)) (dd (Ur u τ k) (cd (dd (Us u σ i)) (dd (Us u σ k)) g))) l x = v
  cases v with | mk a b c =>
  dsimp only [nr, dot, sc]
  lib_ring

include hu st ts sc' E0 hE in
/-- **n steps** -/
theorem mis (h : Q) (h0 : ratO.le ratR.zero h) (l : List D) (h1 : ratO.le (ratR.mul h (cN ratR (l.length + l.length))) ratR.one) (i : D) (f : S → V3 Q) (s : S → Q) (hf : Mj f s) (n : Nat) (x : S) :
    dd (Us u σ i) (CurvTel.it (Sm h (La u σ τ l)) f n) x = fa (CurvTel.it (Sm h (La u σ τ l)) (dd (Us u σ i) f) n) (dh (dd (Us u σ i)) (Sm h (La u σ τ l)) f n) x ∧
    ratO.le (nr ratR (dh (dd (Us u σ i)) (Sm h (La u σ τ l)) f n x))
      (ratR.mul (dz u σ τ h l (fun m => kB σ τ h l i E (H0n (nb u σ τ h l) s m)) n x) (dz u σ τ h l (fun m => kB σ τ h l i E (H0n (nb u σ τ h l) s m)) n x)) := by
  refine ⟨duh (dd (Us u σ i)) (Sm h (La u σ τ l)) (sm_l h _ (la_l u σ τ l)).l f n x, ?_⟩
  refine (dom u σ τ hu st (dd (Us u σ i)) h h0 l h1 f _ (fun m => ?_) n x).2
  refine one u σ τ hu st ts sc' E E0 hE h h0 l i _ _ (fun y => ?_)
  have b := iter (nb u σ τ h l) (nb_ok u σ τ hu h h0 l h1) f s hf m y
  rw [avg_n u σ τ hu st] at b
  exact b
end

end CovMis
#print axioms CovMis.nr_ng
#print axioms CovMis.cj
#print axioms CovMis.pb
#print axioms CovMis.com_d
#print axioms CovMis.mj_a
#print axioms CovMis.mj_us
#print axioms CovMis.mj_ur
#print axioms CovMis.dir
#print axioms CovMis.dirs
#print axioms CovMis.one
#print axioms CovMis.mis
