/-
  ym/DiaDif — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14y1): the covariant steps of ym/DiaMag for two configurations.
  The two steps have the same weights w ≥ 0 and the same ends, and unit quaternions q, q'; e ≥ 0 is a number with 4 |Im q'* q|² ≤ e².
    rot      |R(q) v − R(q') v| ≤ e |v|
    dif      **|H^n f − H'^n f| ≤ d_n at every site, d_0 = 0 and d_(n+1) = H₀ d_n + E (H₀^n s)**, |f| ≤ s and (E s)(x) = Σ w e s(y)
    unif     **if Σ w ≤ 1, Σ w e ≤ ε and |f| ≤ G, then |H^n f − H'^n f| ≤ n ε G**
  So for the covariant averages the change of the operator grows linearly with the number of steps; the constant κ^n of ym/SmoothDer is not needed for them.
  The averages are the powers of 1 − h Δ_U for the covariant Laplacian Δ_U; the covariant curl differs from it by the curvature, and that term is not treated here.
  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.DiaMag
import ym.CovShift
import ym.TwoBg
import ym.GaugeTwo

namespace DiaDif

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss TwistGap SheetSum CurlVar DiaMag
open CurlOp (rv rv_n)
open CovShift (rv_sc near_b nr_nn)
open OpHodge (t2)
open RectStokes (qn_qc qm_assoc inv_r)
open SU2Char (cN)

theorem nr_ng (a b : V3 Q) : nr ratR (ad ratR a (ng ratR b)) = nr ratR (ad ratR b (ng ratR a)) := by
  cases a with | mk a1 a2 a3 =>
  cases b with | mk b1 b2 b3 =>
  dsimp only [nr, dot, ad, ng]
  lib_ring

/-- **two rotations** -/
theorem rot (q q' : H4 Q) (h : qn ratR q = ratR.one) (h' : qn ratR q' = ratR.one) (e : Q)
    (he : ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR (qm ratR (qc ratR q') q).v)) (ratR.mul e e)) (v : V3 Q) :
    ratO.le (nr ratR (ad ratR (rv q v) (ng ratR (rv q' v)))) (ratR.mul (ratR.mul e e) (nr ratR v)) := by
  have u : qn ratR (qm ratR (qc ratR q') q) = ratR.one := by
    rw [SheetSum.qn_mul, qn_qc, h, h']
    exact ratR.one_mul _
  have k : rv q v = rv q' (rv (qm ratR (qc ratR q') q) v) := by
    rw [← rv_mul, ← qm_assoc, inv_r ratR q' h', rv_mul, rv_o]
  have a := near_b _ u e he v
  rw [k, ← rv_ng, ← rv_ad, rv_n, h', nr_ng]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) a
  generalize nr ratR (ad ratR v (ng ratR (rv (qm ratR (qc ratR q') q) v))) = x
  lib_ring

section
variable {S : Type}

/-- the two lists -/
def l1 : List (Q × H4 Q × H4 Q × Q × S) → List (Q × H4 Q × S)
  | [] => []
  | t :: l => (t.1, t.2.1, t.2.2.2.2) :: l1 l
def l2 : List (Q × H4 Q × H4 Q × Q × S) → List (Q × H4 Q × S)
  | [] => []
  | t :: l => (t.1, t.2.2.1, t.2.2.2.2) :: l2 l
/-- Σ w e s -/
def El (s : S → Q) : List (Q × H4 Q × H4 Q × Q × S) → Q
  | [] => ratR.zero
  | t :: l => ratR.add (ratR.mul (ratR.mul t.1 t.2.2.2.1) (s t.2.2.2.2)) (El s l)

/-- the hypotheses at one term -/
structure Tw (t : Q × H4 Q × H4 Q × Q × S) : Prop where
  w0 : ratO.le ratR.zero t.1
  u : qn ratR t.2.1 = ratR.one
  u' : qn ratR t.2.2.1 = ratR.one
  e0 : ratO.le ratR.zero t.2.2.2.1
  he : ratO.le (ratR.mul (ratR.mul t2 t2) (nr ratR (qm ratR (qc ratR t.2.2.1) t.2.1).v)) (ratR.mul t.2.2.2.1 t.2.2.2.1)

theorem nr_sc (c : Q) (v : V3 Q) : nr ratR (sc ratR c v) = ratR.mul (ratR.mul c c) (nr ratR v) := by
  cases v with | mk a b d =>
  dsimp only [nr, dot, sc]
  lib_ring

/-- the difference of two fields -/
def sb (f g : S → V3 Q) (x : S) : V3 Q := ad ratR (f x) (ng ratR (g x))

theorem step2 (f f' : S → V3 Q) (d s : S → Q) (hd : Mj (sb f f') d) (hs : Mj f' s) : ∀ l, (∀ t, t ∈ l → Tw t) →
    ratO.le ratR.zero (ratR.add (H0l d (l1 l)) (El s l)) ∧
      ratO.le (nr ratR (ad ratR (Hl f (l1 l)) (ng ratR (Hl f' (l2 l))))) (ratR.mul (ratR.add (H0l d (l1 l)) (El s l)) (ratR.add (H0l d (l1 l)) (El s l)))
  | [], _ => ⟨nn_add ratR ratO _ _ (ratO.le_refl _) (ratO.le_refl _), R2aAbs.leq ratR ratO _ _ (by
      show nr ratR (ad ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ (ng ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩)) = ratR.mul (ratR.add ratR.zero ratR.zero) (ratR.add ratR.zero ratR.zero)
      dsimp only [nr, dot, ad, ng]
      lib_ring)⟩
  | t :: l, o => by
    have k := step2 f f' d s hd hs l (fun r hr => o r (List.Mem.tail _ hr))
    have h := o t (List.Mem.head _)
    have a1 := hd t.2.2.2.2
    have a2 := hs t.2.2.2.2
    have p1 := ratO.mul_nonneg _ _ h.w0 a1.1
    have p2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h.w0 h.e0) a2.1
    -- the first part: the difference of the fields
    have b1 : ratO.le (nr ratR (sc ratR t.1 (rv t.2.1 (sb f f' t.2.2.2.2)))) (ratR.mul (ratR.mul t.1 (d t.2.2.2.2)) (ratR.mul t.1 (d t.2.2.2.2))) := by
      rw [nr_sc, rv_n, h.u]
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 t.1) (UVRec.to_sub ratR ratO _ _ a1.2)) ?_
      generalize nr ratR (sb f f' t.2.2.2.2) = z
      lib_ring
    -- the second part: the difference of the rotations
    have b2 : ratO.le (nr ratR (sc ratR t.1 (ad ratR (rv t.2.1 (f' t.2.2.2.2)) (ng ratR (rv t.2.2.1 (f' t.2.2.2.2))))))
        (ratR.mul (ratR.mul (ratR.mul t.1 t.2.2.2.1) (s t.2.2.2.2)) (ratR.mul (ratR.mul t.1 t.2.2.2.1) (s t.2.2.2.2))) := by
      rw [nr_sc]
      have r := rot t.2.1 t.2.2.1 h.u h.u' t.2.2.2.1 h.he (f' t.2.2.2.2)
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 t.1) (UVRec.to_sub ratR ratO _ _ r))
        (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 t.1) (SphPos.sq0 t.2.2.2.1)) (UVRec.to_sub ratR ratO _ _ a2.2))) ?_
      generalize nr ratR (ad ratR (rv t.2.1 (f' t.2.2.2.2)) (ng ratR (rv t.2.2.1 (f' t.2.2.2.2)))) = z
      generalize nr ratR (f' t.2.2.2.2) = y
      lib_ring
    have c := tri _ _ _ _ (nn_add ratR ratO _ _ p1 p2) k.1 (tri _ _ _ _ p1 p2 b1 b2) k.2
    have e : ad ratR (Hl f (l1 (t :: l))) (ng ratR (Hl f' (l2 (t :: l)))) =
        ad ratR (ad ratR (sc ratR t.1 (rv t.2.1 (sb f f' t.2.2.2.2))) (sc ratR t.1 (ad ratR (rv t.2.1 (f' t.2.2.2.2)) (ng ratR (rv t.2.2.1 (f' t.2.2.2.2))))))
          (ad ratR (Hl f (l1 l)) (ng ratR (Hl f' (l2 l)))) := by
      show ad ratR (ad ratR (sc ratR t.1 (rv t.2.1 (f t.2.2.2.2))) (Hl f (l1 l))) (ng ratR (ad ratR (sc ratR t.1 (rv t.2.2.1 (f' t.2.2.2.2))) (Hl f' (l2 l)))) = _
      unfold sb
      rw [rv_ad, rv_ng]
      generalize rv t.2.1 (f t.2.2.2.2) = a
      generalize rv t.2.1 (f' t.2.2.2.2) = b
      generalize rv t.2.2.1 (f' t.2.2.2.2) = c
      generalize Hl f (l1 l) = x
      generalize Hl f' (l2 l) = y
      apply v3_ext <;>
      · dsimp only [ad, ng, sc]
        lib_ring
    have e2 : ratR.add (H0l d (l1 (t :: l))) (El s (t :: l)) =
        ratR.add (ratR.add (ratR.mul t.1 (d t.2.2.2.2)) (ratR.mul (ratR.mul t.1 t.2.2.2.1) (s t.2.2.2.2))) (ratR.add (H0l d (l1 l)) (El s l)) := by
      show ratR.add (ratR.add (ratR.mul t.1 (d t.2.2.2.2)) (H0l d (l1 l))) (ratR.add (ratR.mul (ratR.mul t.1 t.2.2.2.1) (s t.2.2.2.2)) (El s l)) = _
      generalize H0l d (l1 l) = x
      generalize El s l = y
      lib_ring
    rw [e, e2]
    exact ⟨nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p1 p2) k.1, c⟩

theorem l2_ok : ∀ l : List (Q × H4 Q × H4 Q × Q × S), (∀ t, t ∈ l → Tw t) → Ok (l2 l)
  | [], _ => fun _ h => nomatch h
  | t :: l, o => fun r hr => by
    cases hr with
    | head => exact ⟨(o t (List.Mem.head _)).w0, (o t (List.Mem.head _)).u'⟩
    | tail _ h => exact l2_ok l (fun r hr => o r (List.Mem.tail _ hr)) r h

theorem h0_12 (s : S → Q) : ∀ l : List (Q × H4 Q × H4 Q × Q × S), H0l s (l2 l) = H0l s (l1 l)
  | [] => rfl
  | t :: l => congrArg (ratR.add (ratR.mul t.1 (s t.2.2.2.2))) (h0_12 s l)

variable (nb : S → List (Q × H4 Q × H4 Q × Q × S)) (hn : ∀ x t, t ∈ nb x → Tw t)

/-- the bound -/
def dn (s : S → Q) : Nat → S → Q
  | 0 => fun _ => ratR.zero
  | n + 1 => fun x => ratR.add (H0l (dn s n) (l1 (nb x))) (El (H0n (fun x => l2 (nb x)) s n) (nb x))

include hn in
/-- **the difference after n steps** -/
theorem dif (f : S → V3 Q) (s : S → Q) (h : Mj f s) : ∀ n, Mj (sb (Hn (fun x => l1 (nb x)) f n) (Hn (fun x => l2 (nb x)) f n)) (dn nb s n)
  | 0 => fun x => ⟨ratO.le_refl _, R2aAbs.leq ratR ratO _ _ (by
      show nr ratR (ad ratR (f x) (ng ratR (f x))) = ratR.mul ratR.zero ratR.zero
      cases f x with | mk a b c =>
      dsimp only [nr, dot, ad, ng]
      lib_ring)⟩
  | n + 1 => fun x => step2 _ _ _ _ (dif f s h n) (iter (fun x => l2 (nb x)) (fun x => l2_ok (nb x) (hn x)) f s h n) (nb x) (hn x)

/-! ## the uniform bound -/

theorem h0_le (s : S → Q) (G : Q) (hs : ∀ x, ratO.le (s x) G) : ∀ l : List (Q × H4 Q × H4 Q × Q × S), (∀ t, t ∈ l → Tw t) → ratO.le (H0l s (l1 l)) (ratR.mul (H0l (fun _ => ratR.one) (l1 l)) G)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul ratR.zero G
      lib_ring)
  | t :: l, o => by
    have a := ratO.mul_nonneg _ _ (o t (List.Mem.head _)).w0 (UVRec.to_sub ratR ratO _ _ (hs t.2.2.2.2))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a (UVRec.to_sub ratR ratO _ _ (h0_le s G hs l (fun r hr => o r (List.Mem.tail _ hr))))) ?_
    show ratR.add (ratR.mul (ratR.add (ratR.mul t.1 ratR.one) (H0l (fun _ => ratR.one) (l1 l))) G) (ratR.neg (ratR.add (ratR.mul t.1 (s t.2.2.2.2)) (H0l s (l1 l)))) = _
    generalize H0l (fun _ => ratR.one) (l1 l) = x
    generalize H0l s (l1 l) = y
    lib_ring

theorem el_le (s : S → Q) (G : Q) (hs : ∀ x, ratO.le (s x) G) : ∀ l : List (Q × H4 Q × H4 Q × Q × S), (∀ t, t ∈ l → Tw t) → ratO.le (El s l) (ratR.mul (El (fun _ => ratR.one) l) G)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul ratR.zero G
      lib_ring)
  | t :: l, o => by
    have ot := o t (List.Mem.head _)
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ot.w0 ot.e0) (UVRec.to_sub ratR ratO _ _ (hs t.2.2.2.2))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a (UVRec.to_sub ratR ratO _ _ (el_le s G hs l (fun r hr => o r (List.Mem.tail _ hr))))) ?_
    show ratR.add (ratR.mul (ratR.add (ratR.mul (ratR.mul t.1 t.2.2.2.1) ratR.one) (El (fun _ => ratR.one) l)) G) (ratR.neg (ratR.add (ratR.mul (ratR.mul t.1 t.2.2.2.1) (s t.2.2.2.2)) (El s l))) = _
    generalize El (fun _ => ratR.one) l = x
    generalize El s l = y
    lib_ring

theorem mul_1 (a b G : Q) (h : ratO.le a b) (G0 : ratO.le ratR.zero G) : ratO.le (ratR.mul a G) (ratR.mul b G) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ G0 (UVRec.to_sub ratR ratO _ _ h)) ?_
  lib_ring

variable (ε G : Q) (e0 : ratO.le ratR.zero ε) (G0 : ratO.le ratR.zero G)
  (h1 : ∀ x, ratO.le (H0l (fun _ => ratR.one) (l1 (nb x))) ratR.one) (h2 : ∀ x, ratO.le (El (fun _ => ratR.one) (nb x)) ε)

include hn G0 h1 in
theorem free (s : S → Q) (hs : ∀ x, ratO.le (s x) G) : ∀ n x, ratO.le (H0n (fun x => l2 (nb x)) s n x) G
  | 0, x => hs x
  | n + 1, x => by
    show ratO.le (H0l (H0n (fun x => l2 (nb x)) s n) (l2 (nb x))) G
    rw [h0_12]
    refine ratO.le_trans _ _ _ (h0_le _ G (free s hs n) (nb x) (hn x)) (ratO.le_trans _ _ _ (mul_1 _ _ _ (h1 x) G0) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul G)))

include hn e0 G0 h1 h2 in
theorem dn_b (s : S → Q) (hs : ∀ x, ratO.le (s x) G) : ∀ n x, ratO.le (dn nb s n x) (ratR.mul (cN ratR n) (ratR.mul ε G))
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul ratR.zero (ratR.mul ε G)
      lib_ring)
  | n + 1, x => by
    have z := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO LimLe.one_pos.1 n) (ratO.mul_nonneg _ _ e0 G0)
    have a := ratO.le_trans _ _ _ (h0_le _ _ (dn_b s hs n) (nb x) (hn x)) (mul_1 _ _ _ (h1 x) z)
    have b := ratO.le_trans _ _ _ (el_le _ _ (free nb hn G G0 h1 s hs n) (nb x) (hn x)) (mul_1 _ _ _ (h2 x) G0)
    refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul (ratR.add ratR.one (cN ratR n)) (ratR.mul ε G)
    generalize cN ratR n = c
    lib_ring

include hn e0 G0 h1 h2 in
/-- **linear in the number of steps** -/
theorem unif (f : S → V3 Q) (hf : ∀ x, ratO.le (nr ratR (f x)) (ratR.mul G G)) (n : Nat) :
    Mj (sb (Hn (fun x => l1 (nb x)) f n) (Hn (fun x => l2 (nb x)) f n)) (fun _ => ratR.mul (cN ratR n) (ratR.mul ε G)) := fun x => by
  have a := dif nb hn f (fun _ => G) (fun x => ⟨G0, hf x⟩) n x
  have b := dn_b nb hn ε G e0 G0 h1 h2 (fun _ => G) (fun _ => ratO.le_refl _) n x
  exact ⟨ratO.le_trans _ _ _ a.1 b, ratO.le_trans _ _ _ a.2 (GaugeTwo.sq_le _ _ a.1 (ratO.le_trans _ _ _ a.1 b) b)⟩
end

end DiaDif
#print axioms DiaDif.nr_ng
#print axioms DiaDif.rot
#print axioms DiaDif.nr_sc
#print axioms DiaDif.step2
#print axioms DiaDif.l2_ok
#print axioms DiaDif.h0_12
#print axioms DiaDif.dif
#print axioms DiaDif.h0_le
#print axioms DiaDif.el_le
#print axioms DiaDif.mul_1
#print axioms DiaDif.free
#print axioms DiaDif.dn_b
#print axioms DiaDif.unif
