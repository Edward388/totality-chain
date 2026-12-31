/-
  ym/CurvTel — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14z3): the curvature of a configuration against its covariant averages.
  S = 1 − h Σ_k d_k' d_k over a list l of directions, with the covariant shifts of ym/CurvLap.
    avg      **S is a covariant average of ym/DiaMag: the weights are 1 − 2 h |l| at the site and h at each neighbour**, so they are ≥ 0 for 2 h |l| ≤ 1 and their sum is 1
    tel      f − S^N f = h Σ_(n < N) Sⁿ (Σ_k d_k' d_k f)
    main     **w_ij − S^N w_ij = h Σ_(n < N) Sⁿ (d_i g_j − d_j g_i) + h Σ_(n < N) Sⁿ q_ij**, q_ij the terms of the second order of CurvLap.lap
    q_b      **if |q_ij| ≤ s at every site then the second sum is at most h Σ_(n < N) H₀ⁿ s**, H₀ the free average, for every configuration
  The mean of this sum against a local observable, where the scales add up, is not treated here.  DefClos.FamB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurvLap
import ym.LoopDiag

namespace CurvTel

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum CurlVar DiaMag CurvLap
open CurlOp (rv)
open CovShift (rv_sc)
open RectStokes (qn_qc)
open SU2Char (cN)

section
variable {S : Type}

/-- t f -/
def fc (t : Q) (f : S → V3 Q) (x : S) : V3 Q := sc ratR t (f x)

/-- linear operators -/
structure Lq (T : (S → V3 Q) → S → V3 Q) : Prop where
  l : Ln T
  c : ∀ t f x, T (fc t f) x = sc ratR t (T f x)

/-- 1 − h L -/
def Sm (h : Q) (L : (S → V3 Q) → S → V3 Q) (f : S → V3 Q) (x : S) : V3 Q := ad ratR (f x) (sc ratR (ratR.neg h) (L f x))
/-- the powers -/
def it (T : (S → V3 Q) → S → V3 Q) (f : S → V3 Q) : Nat → S → V3 Q
  | 0 => f
  | n + 1 => T (it T f n)
/-- the sum of the first powers -/
def sp (T : (S → V3 Q) → S → V3 Q) (f : S → V3 Q) : Nat → S → V3 Q
  | 0 => f0
  | n + 1 => fa (sp T f n) (it T f n)

theorem sm_l (h : Q) (L : (S → V3 Q) → S → V3 Q) (H : Lq L) : Lq (Sm h L) where
  l := {
    cg := fun f g e x => by
      unfold Sm
      rw [H.l.cg f g e, e]
    a := fun f g x => by
      show ad ratR (ad ratR (f x) (g x)) (sc ratR (ratR.neg h) (L (fa f g) x)) = ad ratR (ad ratR (f x) (sc ratR (ratR.neg h) (L f x))) (ad ratR (g x) (sc ratR (ratR.neg h) (L g x)))
      rw [H.l.a]
      apply v3_ext <;>
      · dsimp only [ad, sc]
        lib_ring
    n := fun f x => by
      show ad ratR (ng ratR (f x)) (sc ratR (ratR.neg h) (L (fun y => ng ratR (f y)) x)) = ng ratR (ad ratR (f x) (sc ratR (ratR.neg h) (L f x)))
      rw [H.l.n]
      apply v3_ext <;>
      · dsimp only [ad, sc, ng]
        lib_ring }
  c := fun t f x => by
    show ad ratR (sc ratR t (f x)) (sc ratR (ratR.neg h) (L (fc t f) x)) = sc ratR t (ad ratR (f x) (sc ratR (ratR.neg h) (L f x)))
    rw [H.c]
    apply v3_ext <;>
    · dsimp only [ad, sc]
      lib_ring

variable (h : Q) (L : (S → V3 Q) → S → V3 Q) (H : Lq L)

include H in
/-- S L = L S on the powers -/
theorem it_L (f : S → V3 Q) : ∀ n x, it (Sm h L) (L f) n x = L (it (Sm h L) f n) x
  | 0, _ => rfl
  | n + 1, x => by
    show Sm h L (it (Sm h L) (L f) n) x = L (Sm h L (it (Sm h L) f n)) x
    rw [(sm_l h L H).l.cg _ _ (it_L f n)]
    have a := H.l.a (it (Sm h L) f n) (fc (ratR.neg h) (L (it (Sm h L) f n))) x
    rw [H.c] at a
    exact a.symm

include H in
/-- **the telescoping sum** -/
theorem tel (f : S → V3 Q) : ∀ n x, ad ratR (f x) (ng ratR (it (Sm h L) f n x)) = sc ratR h (sp (Sm h L) (L f) n x)
  | 0, x => by
    show ad ratR (f x) (ng ratR (f x)) = sc ratR h ⟨ratR.zero, ratR.zero, ratR.zero⟩
    apply v3_ext <;>
    · dsimp only [ad, sc, ng]
      lib_ring
  | n + 1, x => by
    show ad ratR (f x) (ng ratR (ad ratR (it (Sm h L) f n x) (sc ratR (ratR.neg h) (L (it (Sm h L) f n) x)))) = sc ratR h (ad ratR (sp (Sm h L) (L f) n x) (it (Sm h L) (L f) n x))
    have a : sc ratR h (ad ratR (sp (Sm h L) (L f) n x) (it (Sm h L) (L f) n x)) = ad ratR (sc ratR h (sp (Sm h L) (L f) n x)) (sc ratR h (it (Sm h L) (L f) n x)) := by
      apply v3_ext <;>
      · dsimp only [ad, sc]
        lib_ring
    rw [a, ← tel f n x, it_L h L H f n x]
    apply v3_ext <;>
    · dsimp only [ad, sc, ng]
      lib_ring

theorem it_a (T : (S → V3 Q) → S → V3 Q) (K : Ln T) (f g : S → V3 Q) : ∀ n x, it T (fa f g) n x = ad ratR (it T f n x) (it T g n x)
  | 0, _ => rfl
  | n + 1, x => by
    show T (it T (fa f g) n) x = ad ratR (T (it T f n) x) (T (it T g n) x)
    rw [K.cg _ (fa (it T f n) (it T g n)) (it_a T K f g n), K.a]

theorem it_cg (T : (S → V3 Q) → S → V3 Q) (K : Ln T) (f g : S → V3 Q) (e : ∀ x, f x = g x) : ∀ n x, it T f n x = it T g n x
  | 0, x => e x
  | n + 1, x => K.cg _ _ (it_cg T K f g e n) x

theorem sp_a (T : (S → V3 Q) → S → V3 Q) (K : Ln T) (f g : S → V3 Q) : ∀ n x, sp T (fa f g) n x = ad ratR (sp T f n x) (sp T g n x)
  | 0, x => by
    show f0 x = ad ratR (f0 x) (f0 x)
    apply v3_ext <;>
    · dsimp only [ad, f0]
      lib_ring
  | n + 1, x => by
    show ad ratR (sp T (fa f g) n x) (it T (fa f g) n x) = ad ratR (ad ratR (sp T f n x) (it T f n x)) (ad ratR (sp T g n x) (it T g n x))
    rw [sp_a T K f g n x, it_a T K]
    apply v3_ext <;>
    · dsimp only [ad]
      lib_ring

theorem sp_cg (T : (S → V3 Q) → S → V3 Q) (K : Ln T) (f g : S → V3 Q) (e : ∀ x, f x = g x) : ∀ n x, sp T f n x = sp T g n x
  | 0, _ => rfl
  | n + 1, x => by
    show ad ratR (sp T f n x) (it T f n x) = ad ratR (sp T g n x) (it T g n x)
    rw [sp_cg T K f g e n x, it_cg T K f g e n x]
end

/-! ## the covariant average -/

section
variable {S D : Type} (u : D → S → H4 Q) (σ τ : D → S → S) (hu : ∀ i x, qn ratR (u i x) = ratR.one) (st : ∀ i x, σ i (τ i x) = x)

/-- the covariant Laplacian -/
def La (l : List D) (f : S → V3 Q) : S → V3 Q := fsm (fun k => dd (Ur u τ k) (dd (Us u σ k) f)) l

theorem dq_c (T : (S → V3 Q) → S → V3 Q) (H : Lq T) : Lq (dd T) where
  l := dd_l T H.l
  c := fun t f x => by
    show ad ratR (T (fc t f) x) (ng ratR (sc ratR t (f x))) = sc ratR t (ad ratR (T f x) (ng ratR (f x)))
    rw [H.c]
    apply v3_ext <;>
    · dsimp only [ad, sc, ng]
      lib_ring

theorem uq (k : D) : Lq (Us u σ k) := ⟨us_l u σ k, fun _ _ _ => rv_sc _ _ _⟩
theorem rq (k : D) : Lq (Ur u τ k) := ⟨ur_l u τ k, fun _ _ _ => rv_sc _ _ _⟩

theorem co (T T' : (S → V3 Q) → S → V3 Q) (H : Lq T) (H' : Lq T') : Lq (fun f => T' (T f)) where
  l := ⟨fun f g e x => H'.l.cg _ _ (H.l.cg f g e) x, fun f g x => (H'.l.cg _ (fa (T f) (T g)) (H.l.a f g) x).trans (H'.l.a _ _ x),
    fun f x => (H'.l.cg _ (fun y => ng ratR (T f y)) (H.l.n f) x).trans (H'.l.n _ x)⟩
  c := fun t f x => (H'.l.cg _ (fc t (T f)) (H.c t f) x).trans (H'.c _ _ x)

theorem lz : Lq (fun _ : S → V3 Q => (f0 : S → V3 Q)) where
  l := {
    cg := fun _ _ _ _ => rfl
    a := fun _ _ x => by
      show f0 x = ad ratR (f0 x) (f0 x)
      apply v3_ext <;>
      · dsimp only [ad, f0]
        lib_ring
    n := fun _ x => by
      show f0 x = ng ratR (f0 x)
      apply v3_ext <;>
      · dsimp only [ng, f0]
        lib_ring }
  c := fun t _ x => by
    show f0 x = sc ratR t (f0 x)
    apply v3_ext <;>
    · dsimp only [sc, f0]
      lib_ring

theorem lp (T T' : (S → V3 Q) → S → V3 Q) (H : Lq T) (H' : Lq T') : Lq (fun f => fa (T f) (T' f)) where
  l := {
    cg := fun f g e x => by
      show ad ratR (T f x) (T' f x) = ad ratR (T g x) (T' g x)
      rw [H.l.cg f g e, H'.l.cg f g e]
    a := fun f g x => by
      show ad ratR (T (fa f g) x) (T' (fa f g) x) = ad ratR (ad ratR (T f x) (T' f x)) (ad ratR (T g x) (T' g x))
      rw [H.l.a, H'.l.a]
      apply v3_ext <;>
      · dsimp only [ad]
        lib_ring
    n := fun f x => by
      show ad ratR (T (fun y => ng ratR (f y)) x) (T' (fun y => ng ratR (f y)) x) = ng ratR (ad ratR (T f x) (T' f x))
      rw [H.l.n, H'.l.n]
      apply v3_ext <;>
      · dsimp only [ad, ng]
        lib_ring }
  c := fun t f x => by
    show ad ratR (T (fc t f) x) (T' (fc t f) x) = sc ratR t (ad ratR (T f x) (T' f x))
    rw [H.c, H'.c]
    apply v3_ext <;>
    · dsimp only [ad, sc]
      lib_ring

theorem la_l : ∀ l : List D, Lq (La u σ τ l)
  | [] => lz
  | k :: l => lp _ _ (co _ _ (dq_c _ (uq u σ k)) (dq_c _ (rq u τ k))) (la_l l)

include hu st in
/-- one direction of the Laplacian -/
theorem ddk (k : D) (f : S → V3 Q) (x : S) : dd (Ur u τ k) (dd (Us u σ k) f) x = ad ratR (ad ratR (f x) (f x)) (ng ratR (ad ratR (Us u σ k f x) (Ur u τ k f x))) := by
  show ad ratR (Ur u τ k (fs (Us u σ k f) f) x) (ng ratR (ad ratR (Us u σ k f x) (ng ratR (f x)))) = _
  rw [l_s _ (ur_l u τ k)]
  have e : ∀ x, Ur u τ k (Us u σ k f) x = f (σ k (τ k x)) := fun x => CovShift.rv_j (u k (τ k x)) (hu _ _) _
  rw [e, st]
  apply v3_ext <;>
  · dsimp only [ad, ng]
    lib_ring

/-- the neighbours -/
def nk (h : Q) (x : S) : List D → List (Q × H4 Q × S)
  | [] => []
  | k :: l => (h, u k x, σ k x) :: (h, qc ratR (u k (τ k x)), τ k x) :: nk h x l
/-- the weights of the average -/
def nb (h : Q) (l : List D) (x : S) : List (Q × H4 Q × S) := (ratR.add ratR.one (ratR.neg (ratR.mul h (cN ratR (l.length + l.length)))), qo ratR, x) :: nk u σ τ h x l

theorem cn_a (m : Nat) : ∀ n, cN ratR (n + m) = ratR.add (cN ratR n) (cN ratR m)
  | 0 => by
    rw [Nat.zero_add]
    exact (ratR.zero_add _).symm
  | n + 1 => by
    rw [Nat.succ_add]
    show ratR.add ratR.one (cN ratR (n + m)) = ratR.add (ratR.add ratR.one (cN ratR n)) (cN ratR m)
    rw [cn_a m n]
    lib_ring

include hu st in
theorem nk_v (h : Q) (f : S → V3 Q) (x : S) : ∀ l, Hl f (nk u σ τ h x l) = ad ratR (sc ratR (ratR.mul h (cN ratR (l.length + l.length))) (f x)) (sc ratR (ratR.neg h) (La u σ τ l f x))
  | [] => by
    show (⟨ratR.zero, ratR.zero, ratR.zero⟩ : V3 Q) = ad ratR (sc ratR (ratR.mul h ratR.zero) (f x)) (sc ratR (ratR.neg h) ⟨ratR.zero, ratR.zero, ratR.zero⟩)
    apply v3_ext <;>
    · dsimp only [ad, sc]
      lib_ring
  | k :: l => by
    show ad ratR (sc ratR h (Us u σ k f x)) (ad ratR (sc ratR h (Ur u τ k f x)) (Hl f (nk u σ τ h x l))) =
      ad ratR (sc ratR (ratR.mul h (cN ratR (l.length + 1 + (l.length + 1)))) (f x)) (sc ratR (ratR.neg h) (ad ratR (dd (Ur u τ k) (dd (Us u σ k) f) x) (La u σ τ l f x)))
    rw [nk_v h f x l, ddk u σ τ hu st, cn_a, cn_a]
    show _ = ad ratR (sc ratR (ratR.mul h (ratR.add (ratR.add ratR.one (cN ratR l.length)) (ratR.add ratR.one (cN ratR l.length)))) (f x)) _
    generalize cN ratR l.length = c
    generalize Us u σ k f x = a
    generalize Ur u τ k f x = b
    generalize La u σ τ l f x = d
    apply v3_ext <;>
    · dsimp only [ad, sc, ng]
      lib_ring

include hu st in
/-- **S is a covariant average** -/
theorem avg (h : Q) (l : List D) (f : S → V3 Q) (x : S) : Hc (nb u σ τ h l) f x = Sm h (La u σ τ l) f x := by
  show ad ratR (sc ratR _ (rv (qo ratR) (f x))) (Hl f (nk u σ τ h x l)) = ad ratR (f x) (sc ratR (ratR.neg h) (La u σ τ l f x))
  rw [nk_v u σ τ hu st, rv_o]
  generalize ratR.mul h (cN ratR (l.length + l.length)) = c
  apply v3_ext <;>
  · dsimp only [ad, sc]
    lib_ring

include hu st in
theorem avg_n (h : Q) (l : List D) (f : S → V3 Q) : ∀ n x, Hn (nb u σ τ h l) f n x = it (Sm h (La u σ τ l)) f n x
  | 0, _ => rfl
  | n + 1, x => by
    show Hc (nb u σ τ h l) (Hn (nb u σ τ h l) f n) x = Sm h (La u σ τ l) (it (Sm h (La u σ τ l)) f n) x
    rw [avg u σ τ hu st]
    exact (sm_l h _ (la_l u σ τ l)).l.cg _ _ (avg_n h l f n) x

include hu in
theorem nk_ok (h : Q) (h0 : ratO.le ratR.zero h) (x : S) : ∀ l : List D, Ok (nk u σ τ h x l)
  | [] => fun _ m => nomatch m
  | k :: l => fun t m => by
    cases m with
    | head => exact ⟨h0, hu _ _⟩
    | tail _ m =>
      cases m with
      | head => exact ⟨h0, (qn_qc ratR _).trans (hu _ _)⟩
      | tail _ m => exact nk_ok h h0 x l t m

include hu in
theorem nb_ok (h : Q) (h0 : ratO.le ratR.zero h) (l : List D) (h1 : ratO.le (ratR.mul h (cN ratR (l.length + l.length))) ratR.one) (x : S) : Ok (nb u σ τ h l x) := fun t m => by
  cases m with
  | head => exact ⟨UVRec.to_sub ratR ratO _ _ h1, LoopDiag.qn_o⟩
  | tail _ m => exact nk_ok u σ τ hu h h0 x l t m

/-- the free sum -/
def fr (h : Q) (l : List D) (s : S → Q) : Nat → S → Q
  | 0, _ => ratR.zero
  | n + 1, x => ratR.add (fr h l s n x) (H0n (nb u σ τ h l) s n x)

include hu st in
/-- **the terms of the second order** -/
theorem q_b (h : Q) (h0 : ratO.le ratR.zero h) (l : List D) (h1 : ratO.le (ratR.mul h (cN ratR (l.length + l.length))) ratR.one) (q : S → V3 Q) (s : S → Q) (hq : Mj q s) :
    ∀ n, Mj (sp (Sm h (La u σ τ l)) q n) (fr u σ τ h l s n)
  | 0 => fun x => ⟨ratO.le_refl _, R2aAbs.leq ratR ratO _ _ (by
      show nr ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ = ratR.mul ratR.zero ratR.zero
      dsimp only [nr, dot]
      lib_ring)⟩
  | n + 1 => fun x => by
    have a := q_b h h0 l h1 q s hq n x
    have b := iter (nb u σ τ h l) (nb_ok u σ τ hu h h0 l h1) q s hq n x
    rw [avg_n u σ τ hu st] at b
    exact ⟨nn_add ratR ratO _ _ a.1 b.1, tri _ _ _ _ a.1 b.1 a.2 b.2⟩

/-- **the curvature and its averages** -/
theorem main (h : Q) (l : List D) (i j : D) (n : Nat) (x : S) :
    ad ratR (cw u σ i j x) (ng ratR (it (Sm h (La u σ τ l)) (cw u σ i j) n x)) =
      ad ratR (sc ratR h (sp (Sm h (La u σ τ l)) (fs (dd (Us u σ i) (gd (Ur u τ) (cw u σ) l j)) (dd (Us u σ j) (gd (Ur u τ) (cw u σ) l i))) n x))
        (sc ratR h (sp (Sm h (La u σ τ l)) (fsm (qd (Us u σ) (Ur u τ) (cw u σ) i j) l) n x)) := by
  have K := (sm_l h _ (la_l u σ τ l)).l
  rw [tel h _ (la_l u σ τ l) (cw u σ i j) n x, sp_cg _ K (La u σ τ l (cw u σ i j)) _ (fun x => lap (Us u σ) (Ur u τ) (us_l u σ) (ur_l u τ) (cw u σ) i j x l) n x]
  have a := sp_a _ K (fs (dd (Us u σ i) (gd (Ur u τ) (cw u σ) l j)) (dd (Us u σ j) (gd (Ur u τ) (cw u σ) l i))) (fsm (qd (Us u σ) (Ur u τ) (cw u σ) i j) l) n x
  refine (congrArg (sc ratR h) a).trans ?_
  apply v3_ext <;>
  · dsimp only [ad, sc]
    lib_ring
end

end CurvTel
#print axioms CurvTel.sm_l
#print axioms CurvTel.it_L
#print axioms CurvTel.tel
#print axioms CurvTel.it_a
#print axioms CurvTel.it_cg
#print axioms CurvTel.sp_a
#print axioms CurvTel.sp_cg
#print axioms CurvTel.dq_c
#print axioms CurvTel.uq
#print axioms CurvTel.rq
#print axioms CurvTel.co
#print axioms CurvTel.la_l
#print axioms CurvTel.ddk
#print axioms CurvTel.cn_a
#print axioms CurvTel.nk_v
#print axioms CurvTel.avg
#print axioms CurvTel.avg_n
#print axioms CurvTel.nk_ok
#print axioms CurvTel.nb_ok
#print axioms CurvTel.q_b
#print axioms CurvTel.main
#print axioms CurvTel.lz
#print axioms CurvTel.lp
