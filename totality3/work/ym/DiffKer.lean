/-
  ym/DiffKer — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e5): the differences of the free averages in any directions.
    Cm       the shifts commute with each other; proved for the box of four dimensions (cm4)
    wk_S     so the difference in one direction commutes with the average
    e_s      Σ_k E(∂_k f) = |Δ f|²;  mix: |∂_i ∂_k f|² ≤ |Δ f|² for any two directions
    val      from the sum of the squares to the values at the points
    d1       **|(∂_k Sⁿ f)(y)| ≤ 2 · 2^(−4j) · 2^(−j)**
    d2       **|(∂_i ∂_k Sⁿ f)(y)| ≤ 2 · 2^(−4j) · 4^(−j)**, both at every point y, for f ≥ 0 periodic with sum 1 and a number of steps of the order 4^j x0
  With r = 2^j each difference on the kernel gains a factor 1/r.  Free averages only: for covariant averages the difference and the average do not commute, and the correlations of DefClos.FamB
  are not treated here.  FamB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.EnDec

namespace DiffKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine BlkProd CycAve FreeDec EnDec
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (xx Nn)
open SumDec (wj wj_0)

/-- **the shifts commute** -/
def Cm {B : Type} (U D : Nat → B → B) : Prop := (∀ j k b, U j (U k b) = U k (U j b)) ∧ ∀ j k b, D j (U k b) = U k (D j b)

theorem cm_u {B : Type} (l : Nat) (U D : Nat → B → B) (h : Cm U D) : Cm (Uu U) (Du l D) where
  left := fun j k a => by
    cases j with
    | zero =>
      cases k with
      | zero => rfl
      | succ k => rfl
    | succ j =>
      cases k with
      | zero => rfl
      | succ k => exact congrArg (Prod.mk a.1) (h.1 j k a.2)
  right := fun j k a => by
    cases j with
    | zero =>
      cases k with
      | zero => exact congrArg (fun q => (q, a.2)) (Nat.succ_add a.1 l)
      | succ k => rfl
    | succ j =>
      cases k with
      | zero => rfl
      | succ k => exact congrArg (Prod.mk a.1) (h.2 j k a.2)

theorem cm4 (l : Nat) : Cm U4 (D4 l) := cm_u l _ _ (cm_u l _ _ (cm_u l _ _ (cm_u l _ _ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)))

theorem tm (G : Nat → Q) (g0 : ∀ k, ratO.le ratR.zero (G k)) : ∀ d, ratO.le ratR.zero (sN G d) ∧ ∀ k, k < d → ratO.le (G k) (sN G d)
  | 0 => ⟨ratO.le_refl _, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | d + 1 => by
    have a := tm G g0 d
    refine ⟨nn_add ratR ratO _ _ a.1 (g0 d), fun k h => ?_⟩
    show ratO.le (G k) (ratR.add (sN G d) (G d))
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      rw [e]
      refine of_cert ratR ratO _ _ _ a.1 ?_
      lib_ring
    | inr e =>
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (a.2 k e)) (g0 d)) ?_
      lib_ring

section
variable {B : Type} (P E : (B → Q) → Q) (Pr : (B → Q) → Prop) (U D : Nat → B → B) (d : Nat) (h : Cy P E Pr U D d)
  (cg : ∀ f g : B → Q, (∀ b, f b = g b) → Pr f → Pr g) (c : Cm U D)

theorem wk_c (f g : B → Q) (e : ∀ b, f b = g b) (k : Nat) (b : B) : wk U f k b = wk U g k b := by
  unfold wk
  rw [e, e]

include c in
theorem lap_h (f : B → Q) (k : Nat) (b : B) : lapl U D d (fun b => f (U k b)) b = lapl U D d f (U k b) := s_cg _ _ d (fun j _ => by
  show sb (sb (f (U k (U j (D j b)))) (f (U k (D j b)))) (sb (f (U k (U j b))) (f (U k b))) = sb (sb (f (U j (D j (U k b)))) (f (D j (U k b)))) (sb (f (U j (U k b))) (f (U k b)))
  rw [c.2 j k b, c.1 j k (D j b), c.1 j k b])

theorem lap_d (F G : B → Q) (b : B) : lapl U D d (fun b => sb (F b) (G b)) b = sb (lapl U D d F b) (lapl U D d G b) := by
  have a : lapl U D d (fun b => sb (F b) (G b)) b = sN (fun k => sb (vk U D F k b) (ratR.mul ratR.one (vk U D G k b))) d := s_cg _ _ d (fun k _ => by
    dsimp only [vk, wk, sb]
    lib_ring)
  rw [a, sN_l]
  show sb (lapl U D d F b) (ratR.mul ratR.one (lapl U D d G b)) = _
  rw [ratR.one_mul]

include c in
/-- the Laplacian and a difference -/
theorem lap_w (f : B → Q) (k : Nat) (b : B) : lapl U D d (wk U f k) b = wk U (lapl U D d f) k b := by
  refine (lap_d U D d (fun b => f (U k b)) f b).trans ?_
  rw [lap_h U D d c]
  rfl

include c in
/-- **the average and a difference** -/
theorem wk_S (t : Q) (f : B → Q) (k : Nat) (b : B) : wk U (Sv U D d t f) k b = Sv U D d t (wk U f k) b := by
  unfold Sv
  rw [lap_w U D d c]
  dsimp only [wk, sb]
  lib_ring

include h cg c in
/-- **the energies of the differences** -/
theorem e_s (f : B → Q) (hf : Pr f) : sN (fun k => E (wk U f k)) d = P (fun b => sq (lapl U D d f b)) := by
  have a := FreeKer.par2 P E Pr U D d h cg f (lapl U D d f) hf (pr_L P E Pr U D d h cg f hf)
  refine Eq.trans ?_ a.symm
  refine s_cg _ _ d (fun k _ => ?_)
  rw [← par P E Pr U D d h cg _ (pr_w P E Pr U D d h cg f hf k)]
  exact h.s.cg _ _ (fun b => by
    rw [lap_w U D d c]
    exact ratR.mul_comm _ _)

include h in
theorem one (f : B → Q) (i : Nat) (hi : i < d) : ratO.le (P (fun b => sq (wk U f i b))) (E f) := by
  rw [h.en]
  exact (tm (fun k => P (fun b => sq (sb (f (U k b)) (f b)))) (fun k => p_nn P E Pr U D d h _ (fun _ => sq0 _)) d).2 i hi

include h cg c in
/-- **two directions** -/
theorem mix (f : B → Q) (hf : Pr f) (i k : Nat) (hi : i < d) (hk : k < d) : ratO.le (P (fun b => sq (wk U (wk U f k) i b))) (P (fun b => sq (lapl U D d f b))) := by
  rw [← e_s P E Pr U D d h cg c f hf]
  exact ratO.le_trans _ _ _ (one P E Pr U D d h (wk U f k) i hi) ((tm (fun k => E (wk U f k)) (fun k => e_0 P E Pr U D d h cg _) d).2 k hk)
end

/-! ## the values at the points -/

section
variable (l J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i) (t : Q) (ht : ratR.mul (cN ratR x0) t = ratR.one)

theorem wit (f : B4 → Q) (k : Nat) : ∀ n b, wk U4 (it l t f n) k b = it l t (wk U4 f k) n b
  | 0, _ => rfl
  | n + 1, b => (wk_S U4 (D4 l) 4 (cm4 l) t (it l t f n) k b).trans (sv_c U4 (D4 l) 4 t _ _ (wit f k n) b)

variable (j : Nat) (hj : ∃ i, J = j + i)

include hL h16 ht hj in
/-- **from the squares to the values** -/
theorem val (G : B4 → Q) (hG : Pr4 l G) (w c : Q) (c0 : ratO.le ratR.zero c) (x : ratR.mul c w = ratR.one)
    (C : ratO.le (I4 (l + 1) (fun b => sq (G b))) (ratR.mul (ratR.mul (ratR.add (vj j) (vj j)) w) w)) (e : Q) (he : sq e = ratR.one) (a : Nat)
    (y1 y2 y3 y4 : Nat) (h1 : y1 ≤ l) (h2 : y2 ≤ l) (h3 : y3 ≤ l) (h4 : y4 ≤ l) :
    ratO.le (ratR.mul e (it l t G (Nn x0 j + a) (y1, y2, y3, y4, ()))) (ratR.mul (ratR.add (vj j) (vj j)) w) := by
  obtain ⟨g, k⟩ := FreeKer.de4 l y1 y2 y3 y4 h1 h2 h3 h4
  have g1 : I4 (l + 1) g = ratR.one := (c4 l).s.cg _ _ (fun b => (ratR.one_mul (g b)).symm) |>.trans (k.v (fun _ => ratR.one))
  have A := decay l J hL x0 h16 t ht g k.p k.n g1 j hj a
  generalize Nn x0 j + a = m at A ⊢
  have s := FreeKer.sas l t G g hG k.p 0 m
  rw [Nat.zero_add] at s
  have r : I4 (l + 1) (fun x => ratR.mul (g x) (it l t G m x)) = it l t G m (y1, y2, y3, y4, ()) :=
    ((c4 l).s.cg _ _ (fun _ => ratR.mul_comm _ _)).trans (k.v (it l t G m))
  rw [r] at s
  have s2 : it l t G m (y1, y2, y3, y4, ()) = I4 (l + 1) (fun x => ratR.mul (it l t g m x) (G x)) := s
  rw [s2]
  have mo := (c4 l).s.mo (fun x => ratR.mul (ratR.mul (ratR.add w w) e) (ratR.mul (it l t g m x) (G x)))
    (fun x => ratR.add (ratR.mul (sq w) (sq (it l t g m x))) (sq (G x))) (fun x => by
      refine of_cert ratR ratO _ _ _ (sq0 (sb (ratR.mul w (it l t g m x)) (ratR.mul e (G x)))) ?_
      generalize it l t g m x = p
      generalize G x = q
      have z : sq (sb (ratR.mul w p) (ratR.mul e q)) = ratR.add (ratR.add (ratR.mul (sq w) (sq p)) (ratR.mul (sq e) (sq q))) (ratR.neg (ratR.mul (ratR.mul (ratR.add w w) e) (ratR.mul p q))) := by
        unfold sq sb
        lib_ring
      rw [z, he]
      lib_ring)
  rw [(c4 l).s.ad, (c4 l).s.sc, (c4 l).s.sc] at mo
  apply UVRec.of_sub ratR ratO
  apply CurlOp.hf
  have q := ratO.mul_nonneg _ _ c0 (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ mo) (ratO.mul_nonneg _ _ (sq0 w) (to_sub ratR ratO _ _ A))) (to_sub ratR ratO _ _ C))
  refine of_cert ratR ratO _ _ _ q ?_
  unfold us
  generalize I4 (l + 1) (fun x => ratR.mul (it l t g m x) (G x)) = p
  generalize I4 (l + 1) (fun b => sq (it l t g m b)) = p1
  generalize I4 (l + 1) (fun b => sq (G b)) = p2
  generalize vj j = v
  have z : ratR.mul c (ratR.add (ratR.add (ratR.add (ratR.add (ratR.mul (sq w) p1) p2) (ratR.neg (ratR.mul (ratR.mul (ratR.add w w) e) p))) (ratR.mul (sq w) (ratR.add (ratR.add v v) (ratR.neg p1))))
      (ratR.add (ratR.mul (ratR.mul (ratR.add v v) w) w) (ratR.neg p2))) = ratR.mul (ratR.mul c w) (ratR.add (ratR.add (ratR.mul (ratR.add v v) w) (ratR.mul (ratR.add v v) w)) (ratR.neg (ratR.add (ratR.mul e p) (ratR.mul e p)))) := by
    unfold sq
    lib_ring
  rw [z, x]
  lib_ring

variable (f : B4 → Q) (hf : Pr4 l f) (f0 : ∀ b, ratO.le ratR.zero (f b)) (f1 : I4 (l + 1) f = ratR.one)

include hL h16 ht hf f0 f1 hj in
/-- **one difference on the kernel**, with a sign e -/
theorem d1 (k : Nat) (hk : k < 4) (e : Q) (he : sq e = ratR.one) (a b : Nat) (y1 y2 y3 y4 : Nat) (h1 : y1 ≤ l) (h2 : y2 ≤ l) (h3 : y3 ≤ l) (h4 : y4 ≤ l) :
    ratO.le (ratR.mul e (wk U4 (it l t f (((Nn x0 j + b) + xx x0 j) + (Nn x0 j + a))) k (y1, y2, y3, y4, ()))) (ratR.mul (ratR.add (vj j) (vj j)) (hp j)) := by
  have C := en_j l J hL x0 h16 t ht f hf f0 f1 j hj b
  generalize (Nn x0 j + b) + xx x0 j = n at C ⊢
  have hn := it_p l t f hf n
  have o := ratO.le_trans _ _ _ (one _ _ _ _ _ 4 (c4 l) (it l t f n) k hk) C
  have o2 : ratO.le (I4 (l + 1) (fun b => sq (wk U4 (it l t f n) k b))) (ratR.mul (ratR.mul (ratR.add (vj j) (vj j)) (hp j)) (hp j)) := by
    refine ratO.le_trans _ _ _ o (R2aAbs.leq ratR ratO _ _ ?_)
    show ratR.mul (ratR.add (vj j) (vj j)) (ratR.mul (hp j) (hp j)) = _
    generalize vj j = v
    generalize hp j = w
    lib_ring
  have v := val l J hL x0 h16 t ht j hj (wk U4 (it l t f n) k) (pr_w _ _ _ _ _ 4 (c4 l) (cg4 l) _ hn k) (hp j) (cN ratR (n2 j)) (cn_0 _) (hp_e j) o2 e he a y1 y2 y3 y4 h1 h2 h3 h4
  rw [← wit l t (it l t f n) k, ← it_a l t f n] at v
  exact v

include hL h16 ht hf f0 f1 hj in
/-- **two differences on the kernel in any two directions**, with a sign e -/
theorem d2 (i k : Nat) (hi : i < 4) (hk : k < 4) (e : Q) (he : sq e = ratR.one) (a b : Nat) (y1 y2 y3 y4 : Nat) (h1 : y1 ≤ l) (h2 : y2 ≤ l) (h3 : y3 ≤ l) (h4 : y4 ≤ l) :
    ratO.le (ratR.mul e (wk U4 (wk U4 (it l t f ((((Nn x0 j + b) + xx x0 j) + xx x0 j) + (Nn x0 j + a))) k) i (y1, y2, y3, y4, ()))) (ratR.mul (ratR.add (vj j) (vj j)) (wj j)) := by
  have C := ln_j l J hL x0 h16 t ht f hf f0 f1 j hj b
  generalize ((Nn x0 j + b) + xx x0 j) + xx x0 j = n at C ⊢
  have hn := it_p l t f hf n
  have hk1 := pr_w _ _ _ _ _ 4 (c4 l) (cg4 l) _ hn k
  have o := ratO.le_trans _ _ _ (mix _ _ _ _ _ 4 (c4 l) (cg4 l) (cm4 l) (it l t f n) hn i k hi hk) C
  have v := val l J hL x0 h16 t ht j hj (wk U4 (wk U4 (it l t f n) k) i) (pr_w _ _ _ _ _ 4 (c4 l) (cg4 l) _ hk1 i) (wj j) (ratR.mul t (cN ratR (xx x0 j)))
    (ratO.mul_nonneg _ _ (t_0 x0 h16 t ht) (cn_0 _)) (xw x0 t ht j) o e he a y1 y2 y3 y4 h1 h2 h3 h4
  rw [← wit l t (wk U4 (it l t f n) k) i, wk_c U4 _ _ (fun b => (wit l t (it l t f n) k (Nn x0 j + a) b).symm), ← it_a l t f n] at v
  exact v
end

end DiffKer
#print axioms DiffKer.cm_u
#print axioms DiffKer.cm4
#print axioms DiffKer.tm
#print axioms DiffKer.wk_c
#print axioms DiffKer.lap_h
#print axioms DiffKer.lap_d
#print axioms DiffKer.lap_w
#print axioms DiffKer.wk_S
#print axioms DiffKer.e_s
#print axioms DiffKer.one
#print axioms DiffKer.mix
#print axioms DiffKer.wit
#print axioms DiffKer.val
#print axioms DiffKer.d1
#print axioms DiffKer.d2
