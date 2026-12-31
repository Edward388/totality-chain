/-
  ym/CovDuh — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e6): a covariant difference and the covariant averages do not commute; the exact identity for what is left.
    cd       the commutator [A, T] f = A (T f) − T (A f)
    duh      **A Sⁿ f = Sⁿ A f + Σ_(m<n) S^(n−1−m) [A, S] S^m f** (the sum is written as the recursion dh)
    com      **[A, S] = −h Σ_k ([A, d_k'] d_k f + d_k' [A, d_k] f)** for S = 1 − h Σ_k d_k' d_k
    dom      if |[A, S] S^m f| ≤ k_m at every site, the sum has length at most the same sum of free averages of the k_m (recursion dz)
  With A = d_i the commutators [d_i, d_k'] and [d_i, d_k] are the plaquettes in the directions i, k (CurvLap.com_b for the first kind), so the mismatch has one more power of the curvature.
  A bound of the k_m for the lattice is NOT proved here.  DefClos.FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurvTel

namespace CovDuh

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum CurlVar DiaMag CurvLap CurvTel
open SU2Char (cN)

section
variable {S : Type}

/-- **the commutator** -/
def cd (A T : (S → V3 Q) → S → V3 Q) (f : S → V3 Q) (x : S) : V3 Q := ad ratR (A (T f) x) (ng ratR (T (A f) x))

/-- the terms left by n steps -/
def dh (A T : (S → V3 Q) → S → V3 Q) (f : S → V3 Q) : Nat → S → V3 Q
  | 0 => f0
  | n + 1 => fa (T (dh A T f n)) (cd A T (CurvTel.it T f n))

/-- **a difference after n averages** -/
theorem duh (A T : (S → V3 Q) → S → V3 Q) (hT : Ln T) (f : S → V3 Q) : ∀ n x, A (CurvTel.it T f n) x = fa (CurvTel.it T (A f) n) (dh A T f n) x
  | 0, x => by
    show A f x = ad ratR (A f x) (f0 x)
    generalize A f x = v
    apply v3_ext <;>
    · dsimp only [ad, f0]
      lib_ring
  | n + 1, x => by
    have i := hT.cg _ _ (duh A T hT f n) x
    rw [hT.a] at i
    show A (T (CurvTel.it T f n)) x = ad ratR (T (CurvTel.it T (A f) n) x) (ad ratR (T (dh A T f n) x) (ad ratR (A (T (CurvTel.it T f n)) x) (ng ratR (T (A (CurvTel.it T f n)) x))))
    rw [i]
    generalize A (T (CurvTel.it T f n)) x = a
    generalize T (CurvTel.it T (A f) n) x = b
    generalize T (dh A T f n) x = c
    apply v3_ext <;>
    · dsimp only [ad, ng]
      lib_ring

/-- one direction -/
theorem c1 (A V V' : (S → V3 Q) → S → V3 Q) (h' : Ln V') (f : S → V3 Q) (x : S) :
    cd A (fun f => V' (V f)) f x = ad ratR (cd A V' (V f) x) (V' (cd A V f) x) := by
  have e : V' (cd A V f) x = ad ratR (V' (A (V f)) x) (ng ratR (V' (V (A f)) x)) := l_s V' h' (A (V f)) (V (A f)) x
  rw [e]
  show ad ratR (A (V' (V f)) x) (ng ratR (V' (V (A f)) x)) = ad ratR (ad ratR (A (V' (V f)) x) (ng ratR (V' (A (V f)) x))) _
  generalize A (V' (V f)) x = a
  generalize V' (V (A f)) x = b
  generalize V' (A (V f)) x = c
  apply v3_ext <;>
  · dsimp only [ad, ng]
    lib_ring

/-- the sum over the directions -/
theorem c2 {D : Type} (A : (S → V3 Q) → S → V3 Q) (hA : Ln A) (V V' : D → (S → V3 Q) → S → V3 Q) (h' : ∀ k, Ln (V' k)) (f : S → V3 Q) (x : S) : ∀ l : List D,
    cd A (fun f => fsm (fun k => V' k (V k f)) l) f x = fsm (fun k => fa (cd A (V' k) (V k f)) (V' k (cd A (V k) f))) l x
  | [] => by
    show ad ratR (A f0 x) (ng ratR (f0 x)) = f0 x
    rw [l_0 A hA]
    apply v3_ext <;> exact ratR.add_neg _
  | k :: l => by
    have i := c2 A hA V V' h' f x l
    have o := c1 A (V k) (V' k) (h' k) f x
    show ad ratR (A (fa (V' k (V k f)) (fsm (fun k => V' k (V k f)) l)) x) (ng ratR (ad ratR (V' k (V k (A f)) x) (fsm (fun k => V' k (V k (A f))) l x))) =
      ad ratR (ad ratR (cd A (V' k) (V k f) x) (V' k (cd A (V k) f) x)) (fsm (fun k => fa (cd A (V' k) (V k f)) (V' k (cd A (V k) f))) l x)
    rw [hA.a, ← i, ← o]
    show _ = ad ratR (ad ratR (A (V' k (V k f)) x) (ng ratR (V' k (V k (A f)) x))) (ad ratR (A (fsm (fun k => V' k (V k f)) l) x) (ng ratR (fsm (fun k => V' k (V k (A f))) l x)))
    generalize A (V' k (V k f)) x = a
    generalize A (fsm (fun k => V' k (V k f)) l) x = b
    generalize V' k (V k (A f)) x = c
    generalize fsm (fun k => V' k (V k (A f))) l x = d
    apply v3_ext <;>
    · dsimp only [ad, ng]
      lib_ring

/-- the commutator with 1 − h L -/
theorem c3 (A L : (S → V3 Q) → S → V3 Q) (hA : Lq A) (h : Q) (f : S → V3 Q) (x : S) : cd A (Sm h L) f x = sc ratR (ratR.neg h) (cd A L f x) := by
  have e : A (Sm h L f) x = ad ratR (A f x) (sc ratR (ratR.neg h) (A (L f) x)) := by
    rw [← hA.c]
    exact hA.l.a f (fc (ratR.neg h) (L f)) x
  show ad ratR (A (Sm h L f) x) (ng ratR (ad ratR (A f x) (sc ratR (ratR.neg h) (L (A f) x)))) = sc ratR (ratR.neg h) (ad ratR (A (L f) x) (ng ratR (L (A f) x)))
  rw [e]
  generalize A f x = a
  generalize A (L f) x = b
  generalize L (A f) x = c
  apply v3_ext <;>
  · dsimp only [ad, ng, sc]
    lib_ring
end

section
variable {S D : Type} (u : D → S → H4 Q) (σ τ : D → S → S) (hu : ∀ i x, qn ratR (u i x) = ratR.one) (st : ∀ i x, σ i (τ i x) = x)

/-- **the commutator of an operator with the covariant average** -/
theorem com (A : (S → V3 Q) → S → V3 Q) (hA : Lq A) (h : Q) (l : List D) (f : S → V3 Q) (x : S) : cd A (Sm h (La u σ τ l)) f x =
    sc ratR (ratR.neg h) (fsm (fun k => fa (cd A (dd (Ur u τ k)) (dd (Us u σ k) f)) (dd (Ur u τ k) (cd A (dd (Us u σ k)) f))) l x) := by
  rw [c3 A _ hA]
  exact congrArg (sc ratR (ratR.neg h)) (c2 A hA.l (fun k => dd (Us u σ k)) (fun k => dd (Ur u τ k)) (fun k => dd_l _ (ur_l u τ k)) f x l)

/-- the free averages of the bounds -/
def dz (h : Q) (l : List D) (k : Nat → S → Q) : Nat → S → Q
  | 0, _ => ratR.zero
  | n + 1, x => ratR.add (H0 (nb u σ τ h l) (dz h l k n) x) (k n x)

include hu st in
/-- **the sum of the mismatches** -/
theorem dom (A : (S → V3 Q) → S → V3 Q) (h : Q) (h0 : ratO.le ratR.zero h) (l : List D) (h1 : ratO.le (ratR.mul h (cN ratR (l.length + l.length))) ratR.one) (f : S → V3 Q) (k : Nat → S → Q)
    (hk : ∀ m, Mj (cd A (Sm h (La u σ τ l)) (CurvTel.it (Sm h (La u σ τ l)) f m)) (k m)) : ∀ n, Mj (dh A (Sm h (La u σ τ l)) f n) (dz u σ τ h l k n)
  | 0 => fun x => ⟨ratO.le_refl _, R2aAbs.leq ratR ratO _ _ (by
      show nr ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ = ratR.mul ratR.zero ratR.zero
      dsimp only [nr, dot]
      lib_ring)⟩
  | n + 1 => fun x => by
    have a := dia (nb u σ τ h l) (nb_ok u σ τ hu h h0 l h1) _ _ (dom A h h0 l h1 f k hk n) x
    rw [avg u σ τ hu st] at a
    have b := hk n x
    exact ⟨nn_add ratR ratO _ _ a.1 b.1, tri _ _ _ _ a.1 b.1 a.2 b.2⟩
end

end CovDuh
#print axioms CovDuh.duh
#print axioms CovDuh.c1
#print axioms CovDuh.c2
#print axioms CovDuh.c3
#print axioms CovDuh.com
#print axioms CovDuh.dom
