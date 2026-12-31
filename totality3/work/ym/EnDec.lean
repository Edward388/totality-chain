/-
  ym/EnDec — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e4): the energy and the Laplacian of the free averages fall faster than the averages.
    sy       the Laplacian is symmetric;  lc: it commutes with the average
    enf      **E(S f) + t |Δ f|² ≤ E(f)**, where S = 1 − t Δ
    en, ln   the energy and the sum of the squares of the Laplacian after n steps;  both fall with n;  t k E_(n+k) ≤ |Sⁿ f|², t k |Δ S^(n+k) f|² ≤ E_n
    en_j     **E ≤ 2 · 2^(−4j) · 4^(−j)** after N_j + 4^j x0 steps, and ln_j: |Δ|² ≤ 2 · 2^(−4j) · 4^(−2j) after N_j + 2 · 4^j x0 steps
    dk       **|(Δ Sⁿ f)(y)| ≤ 2 · 2^(−4j) · 4^(−j) at every point y** for f ≥ 0 periodic with sum 1: two differences on the kernel gain r^(−2) with r = 2^j
  The bounds are for free averages; the same for covariant averages, and the correlations of DefClos.FamB, are not treated here.  FamB, Band0, OneCell and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SumDec

namespace EnDec

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec PoinLine BlkProd CycAve FreeDec
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (xx Nn)
open SumDec (wj wj_0)

theorem sN_l (F G : Nat → Q) (t : Q) : ∀ d, sN (fun k => sb (F k) (ratR.mul t (G k))) d = sb (sN F d) (ratR.mul t (sN G d))
  | 0 => by
    show ratR.zero = sb ratR.zero (ratR.mul t ratR.zero)
    unfold sb
    lib_ring
  | d + 1 => by
    show ratR.add (sN (fun k => sb (F k) (ratR.mul t (G k))) d) (sb (F d) (ratR.mul t (G d))) = sb (ratR.add (sN F d) (F d)) (ratR.mul t (ratR.add (sN G d) (G d)))
    rw [sN_l F G t d]
    unfold sb
    lib_ring

section
variable {B : Type} (P E : (B → Q) → Q) (Pr : (B → Q) → Prop) (U D : Nat → B → B) (d : Nat) (h : Cy P E Pr U D d)
  (cg : ∀ f g : B → Q, (∀ b, f b = g b) → Pr f → Pr g)

theorem vk_c (f g : B → Q) (e : ∀ b, f b = g b) (k : Nat) (b : B) : vk U D f k b = vk U D g k b := by
  unfold vk wk
  rw [e, e, e, e]
theorem lap_c (f g : B → Q) (e : ∀ b, f b = g b) (b : B) : lapl U D d f b = lapl U D d g b := s_cg _ _ d (fun k _ => vk_c U D f g e k b)
theorem sv_c (t : Q) (f g : B → Q) (e : ∀ b, f b = g b) (b : B) : Sv U D d t f b = Sv U D d t g b := by
  unfold Sv
  rw [e, lap_c U D d f g e]

/-- **the Laplacian commutes with the average** -/
theorem lc (t : Q) (f : B → Q) (b : B) : lapl U D d (Sv U D d t f) b = Sv U D d t (lapl U D d f) b := by
  refine Eq.trans ?_ (sN_l (fun k => vk U D f k b) (fun k => vk U D (lapl U D d f) k b) t d)
  exact s_cg _ _ d (fun k _ => by
    unfold vk wk Sv
    generalize lapl U D d f (U k (D k b)) = a1
    generalize lapl U D d f (D k b) = a2
    generalize lapl U D d f (U k b) = a3
    generalize lapl U D d f b = a4
    unfold sb
    lib_ring)

include h cg in
theorem pr_L (f : B → Q) (hf : Pr f) : Pr (lapl U D d f) :=
  cg _ _ (fun b => by
    show sb (f b) (Sv U D d ratR.one f b) = lapl U D d f b
    unfold Sv sb
    lib_ring) (pr_sb P E Pr U D d h _ _ hf (pr_S P E Pr U D d h cg ratR.one f hf) cg)

include h cg in
/-- the Laplacian is symmetric -/
theorem sy (f g : B → Q) (hf : Pr f) (hg : Pr g) : P (fun b => ratR.mul (g b) (lapl U D d f b)) = P (fun b => ratR.mul (f b) (lapl U D d g b)) := by
  rw [FreeKer.par2 P E Pr U D d h cg f g hf hg, FreeKer.par2 P E Pr U D d h cg g f hg hf]
  exact s_cg _ _ d (fun k _ => h.s.cg _ _ (fun b => ratR.mul_comm _ _))

include h in
theorem p_nn (f : B → Q) (f0 : ∀ b, ratO.le ratR.zero (f b)) : ratO.le ratR.zero (P f) := by
  have a := h.s.mo (fun b => ratR.mul ratR.zero (f b)) f (fun b => by
    refine of_cert ratR ratO _ _ _ (f0 b) ?_
    lib_ring)
  rw [h.s.sc] at a
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) a
  generalize P f = x
  lib_ring

variable (t : Q) (t0 : ratO.le ratR.zero t) (t1 : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (cN ratR d)) t) ratR.one)

include h cg t0 t1 in
/-- **the energy falls** -/
theorem enf (f : B → Q) (hf : Pr f) : ratO.le (ratR.add (E (Sv U D d t f)) (ratR.mul t (P (fun b => sq (lapl U D d f b))))) (E f) := by
  have ha := pr_L P E Pr U D d h cg f hf
  have hs := pr_S P E Pr U D d h cg t f hf
  have s := sy P E Pr U D d h cg (lapl U D d f) f ha hf
  have dr := drop P E Pr U D d h cg t t0 t1 (lapl U D d f) ha
  have nn := p_nn P E Pr U D d h (fun b => sq (Sv U D d t (lapl U D d f) b)) (fun b => sq0 _)
  have e : E (Sv U D d t f) = ratR.add (E f) (ratR.add (ratR.mul (ratR.neg t) (P (fun b => sq (lapl U D d f b)))) (ratR.add (ratR.mul (ratR.neg t) (P (fun b => sq (lapl U D d f b))))
      (ratR.mul (sq t) (E (lapl U D d f))))) := by
    have s' : P (fun b => sq (lapl U D d f b)) = P (fun b => ratR.mul (f b) (lapl U D d (lapl U D d f) b)) := s.symm
    have k : ratR.add (E f) (ratR.add (ratR.mul (ratR.neg t) (P (fun b => ratR.mul (f b) (lapl U D d (lapl U D d f) b)))) (ratR.add (ratR.mul (ratR.neg t) (P (fun b => sq (lapl U D d f b))))
      (ratR.mul (sq t) (E (lapl U D d f))))) = E (Sv U D d t f) := by
      rw [← par P E Pr U D d h cg _ hs, ← par P E Pr U D d h cg f hf, ← par P E Pr U D d h cg _ ha, ← h.s.sc, ← h.s.sc, ← h.s.sc, ← h.s.ad, ← h.s.ad, ← h.s.ad]
      exact h.s.cg _ _ (fun b => by
        rw [lc]
        unfold Sv
        generalize lapl U D d (lapl U D d f) b = y
        generalize lapl U D d f b = x
        unfold sq sb
        lib_ring)
    rw [← s'] at k
    exact k.symm
  have a := ratO.mul_nonneg _ _ t0 (to_sub ratR ratO _ _ dr)
  have b := ratO.mul_nonneg _ _ t0 nn
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
  rw [e]
  generalize P (fun b => sq (lapl U D d f b)) = x
  generalize P (fun b => sq (Sv U D d t (lapl U D d f) b)) = y
  generalize E (lapl U D d f) = z
  generalize E f = w
  unfold sq
  lib_ring

include h cg t0 t1 in
/-- the squares of the Laplacian fall -/
theorem lnf (f : B → Q) (hf : Pr f) : ratO.le (P (fun b => sq (lapl U D d (Sv U D d t f) b))) (P (fun b => sq (lapl U D d f b))) := by
  have ha := pr_L P E Pr U D d h cg f hf
  have dr := drop P E Pr U D d h cg t t0 t1 (lapl U D d f) ha
  have e : P (fun b => sq (lapl U D d (Sv U D d t f) b)) = P (fun b => sq (Sv U D d t (lapl U D d f) b)) := h.s.cg _ _ (fun b => congrArg sq (lc U D d t f b))
  rw [e]
  have b := ratO.mul_nonneg _ _ t0 (e_0 P E Pr U D d h cg (lapl U D d f))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ dr) b) ?_
  lib_ring
end

/-! ## the box of four dimensions -/

section
variable (l J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i) (t : Q) (ht : ratR.mul (cN ratR x0) t = ratR.one)

def en (l : Nat) (t : Q) (f : B4 → Q) (n : Nat) : Q := E4 (l + 1) (it l t f n)
def La (l : Nat) (f : B4 → Q) : B4 → Q := lapl U4 (D4 l) 4 f
def ln (l : Nat) (t : Q) (f : B4 → Q) (n : Nat) : Q := I4 (l + 1) (fun b => sq (La l (it l t f n) b))

include h16 ht in
theorem t_4 : ratO.le (ratR.mul (ratR.mul (cN ratR 4) (cN ratR 4)) t) ratR.one := by
  rw [c44]
  exact t_1 x0 h16 t ht

variable (f : B4 → Q) (hf : Pr4 l f)

include h16 ht hf in
theorem en_s (n : Nat) : ratO.le (ratR.add (en l t f (n + 1)) (ratR.mul t (ln l t f n))) (en l t f n) :=
  enf _ _ _ _ _ 4 (c4 l) (cg4 l) t (t_0 x0 h16 t ht) (t_4 x0 h16 t ht) (it l t f n) (it_p l t f hf n)
theorem ln_0 (n : Nat) : ratO.le ratR.zero (ln l t f n) := p_nn _ _ _ _ _ 4 (c4 l) _ (fun _ => sq0 _)
include h16 ht hf in
theorem en_m (n : Nat) : ratO.le (en l t f (n + 1)) (en l t f n) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (en_s l x0 h16 t ht f hf n)) (ratO.mul_nonneg _ _ (t_0 x0 h16 t ht) (ln_0 l t f n))) ?_
  lib_ring
include h16 ht hf in
theorem ln_m (n : Nat) : ratO.le (ln l t f (n + 1)) (ln l t f n) :=
  lnf _ _ _ _ _ 4 (c4 l) (cg4 l) t (t_0 x0 h16 t ht) (t_4 x0 h16 t ht) (it l t f n) (it_p l t f hf n)

/-- a falling quantity whose sum is bounded by another one -/
theorem tel (t : Q) (t0 : ratO.le ratR.zero t) (a e : Nat → Q) (h : ∀ n, ratO.le (ratR.add (a (n + 1)) (ratR.mul t (e n))) (a n)) (m : ∀ n, ratO.le (e (n + 1)) (e n)) (n : Nat) :
    ∀ k, ratO.le (ratR.add (a (n + k)) (ratR.mul (ratR.mul t (cN ratR k)) (e (n + k)))) (a n)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.add (a n) (ratR.mul (ratR.mul t ratR.zero) (e n)) = a n
      lib_ring)
  | k + 1 => by
    have i := tel t t0 a e h m n k
    have p := h (n + k)
    have q := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ t0 (ratO.mul_nonneg _ _ t0 (cn_0 k))) (to_sub ratR ratO _ _ (m (n + k)))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ i) (to_sub ratR ratO _ _ p)) q) ?_
    show ratR.add (a n) (ratR.neg (ratR.add (a (n + k + 1)) (ratR.mul (ratR.mul t (ratR.add ratR.one (cN ratR k))) (e (n + k + 1))))) = _
    generalize a (n + k + 1) = a1
    generalize a (n + k) = a2
    generalize e (n + k + 1) = e1
    generalize e (n + k) = e2
    generalize cN ratR k = c
    lib_ring

include ht in
/-- t · 4^j x0 · 4^(−j) = 1 -/
theorem xw (j : Nat) : ratR.mul (ratR.mul t (cN ratR (xx x0 j))) (wj j) = ratR.one := by
  rw [xx_e]
  have e : ratR.mul (ratR.mul t (ratR.mul (sq (cN ratR (n2 j))) (cN ratR x0))) (wj j) = ratR.mul (ratR.mul (cN ratR x0) t) (sq (ratR.mul (cN ratR (n2 j)) (hp j))) := by
    unfold wj
    generalize cN ratR (n2 j) = a
    generalize hp j = b
    generalize cN ratR x0 = c
    unfold sq
    lib_ring
  rw [e, ht, hp_e]
  unfold sq
  lib_ring

include ht in
/-- from c · e ≤ A with c = t 4^j x0 to e ≤ A 4^(−j) -/
theorem dv (j : Nat) (a e A : Q) (a0 : ratO.le ratR.zero a) (h : ratO.le (ratR.add a (ratR.mul (ratR.mul t (cN ratR (xx x0 j))) e)) A) : ratO.le e (ratR.mul A (wj j)) := by
  have p := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) a0) (wj_0 j)
  refine of_cert ratR ratO _ _ _ p ?_
  have x := xw x0 t ht j
  have y : ratR.mul (ratR.add (ratR.add A (ratR.neg (ratR.add a (ratR.mul (ratR.mul t (cN ratR (xx x0 j))) e)))) a) (wj j) =
      ratR.add (ratR.mul A (wj j)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul t (cN ratR (xx x0 j))) (wj j)) e)) := by
    generalize cN ratR (xx x0 j) = c
    generalize wj j = w
    lib_ring
  rw [y, x]
  lib_ring

variable (f0 : ∀ b, ratO.le ratR.zero (f b)) (f1 : I4 (l + 1) f = ratR.one) (j : Nat) (hj : ∃ i, J = j + i)

include hL h16 ht hf f0 f1 hj in
/-- **the energy** -/
theorem en_j (k : Nat) : ratO.le (en l t f ((Nn x0 j + k) + xx x0 j)) (ratR.mul (ratR.add (vj j) (vj j)) (wj j)) := by
  have a := tel t (t_0 x0 h16 t ht) (us l t f) (en l t f) (fall l x0 h16 t ht f hf) (en_m l x0 h16 t ht f hf) (Nn x0 j + k) (xx x0 j)
  have b := decay l J hL x0 h16 t ht f hf f0 f1 j hj k
  exact dv x0 t ht j _ _ _ (p_nn _ _ _ _ _ 4 (c4 l) _ (fun _ => sq0 _)) (ratO.le_trans _ _ _ a b)

include hL h16 ht hf f0 f1 hj in
/-- **the squares of the Laplacian** -/
theorem ln_j (k : Nat) : ratO.le (ln l t f (((Nn x0 j + k) + xx x0 j) + xx x0 j)) (ratR.mul (ratR.mul (ratR.add (vj j) (vj j)) (wj j)) (wj j)) := by
  have a := tel t (t_0 x0 h16 t ht) (en l t f) (ln l t f) (en_s l x0 h16 t ht f hf) (ln_m l x0 h16 t ht f hf) ((Nn x0 j + k) + xx x0 j) (xx x0 j)
  have b := en_j l J hL x0 h16 t ht f hf f0 f1 j hj k
  exact dv x0 t ht j _ _ _ (e_0 _ _ _ _ _ 4 (c4 l) (cg4 l) _) (ratO.le_trans _ _ _ a b)

/-! ## the values at the points -/

theorem it_c (g g' : B4 → Q) (e : ∀ b, g b = g' b) : ∀ n b, it l t g n b = it l t g' n b
  | 0, b => e b
  | n + 1, b => sv_c U4 (D4 l) 4 t _ _ (it_c g g' e n) b
theorem it_L (g : B4 → Q) : ∀ n b, it l t (La l g) n b = La l (it l t g n) b
  | 0, _ => rfl
  | n + 1, b => (sv_c U4 (D4 l) 4 t _ _ (it_L g n) b).trans (lc U4 (D4 l) 4 t (it l t g n) b).symm
theorem it_a (g : B4 → Q) (b : Nat) : ∀ a, it l t g (b + a) = it l t (it l t g b) a
  | 0 => rfl
  | a + 1 => congrArg (Sv U4 (D4 l) 4 t) (it_a g b a)

include hL h16 ht hf f0 f1 hj in
/-- **two differences on the kernel**, with a sign e -/
theorem dk (e : Q) (he : sq e = ratR.one) (a b : Nat) (y1 y2 y3 y4 : Nat) (h1 : y1 ≤ l) (h2 : y2 ≤ l) (h3 : y3 ≤ l) (h4 : y4 ≤ l) :
    ratO.le (ratR.mul e (La l (it l t f ((((Nn x0 j + b) + xx x0 j) + xx x0 j) + (Nn x0 j + a))) (y1, y2, y3, y4, ()))) (ratR.mul (ratR.add (vj j) (vj j)) (wj j)) := by
  obtain ⟨g, k⟩ := FreeKer.de4 l y1 y2 y3 y4 h1 h2 h3 h4
  have g1 : I4 (l + 1) g = ratR.one := (c4 l).s.cg _ _ (fun b => (ratR.one_mul (g b)).symm) |>.trans (k.v (fun _ => ratR.one))
  have A := decay l J hL x0 h16 t ht g k.p k.n g1 j hj a
  have C := ln_j l J hL x0 h16 t ht f hf f0 f1 j hj b
  generalize ((Nn x0 j + b) + xx x0 j) + xx x0 j = n at C ⊢
  generalize Nn x0 j + a = m at A ⊢
  have hn := it_p l t f hf n
  have s := FreeKer.sas l t (La l (it l t f n)) g (pr_L _ _ _ _ _ 4 (c4 l) (cg4 l) _ hn) k.p 0 m
  rw [Nat.zero_add] at s
  have r : I4 (l + 1) (fun x => ratR.mul (g x) (it l t (La l (it l t f n)) m x)) = La l (it l t f (n + m)) (y1, y2, y3, y4, ()) := by
    refine ((c4 l).s.cg _ _ (fun x => ?_)).trans (k.v (La l (it l t f (n + m))))
    show ratR.mul (g x) (it l t (La l (it l t f n)) m x) = ratR.mul (La l (it l t f (n + m)) x) (g x)
    rw [it_L l t (it l t f n) m x, it_a l t f n m]
    exact ratR.mul_comm _ _
  rw [r] at s
  have s2 : La l (it l t f (n + m)) (y1, y2, y3, y4, ()) = I4 (l + 1) (fun x => ratR.mul (it l t g m x) (La l (it l t f n) x)) := s
  rw [s2]
  have mo := (c4 l).s.mo (fun x => ratR.mul (ratR.mul (ratR.add (wj j) (wj j)) e) (ratR.mul (it l t g m x) (La l (it l t f n) x)))
    (fun x => ratR.add (ratR.mul (sq (wj j)) (sq (it l t g m x))) (sq (La l (it l t f n) x))) (fun x => by
      refine of_cert ratR ratO _ _ _ (sq0 (sb (ratR.mul (wj j) (it l t g m x)) (ratR.mul e (La l (it l t f n) x)))) ?_
      generalize it l t g m x = p
      generalize La l (it l t f n) x = q
      generalize wj j = w
      have z : sq (sb (ratR.mul w p) (ratR.mul e q)) = ratR.add (ratR.add (ratR.mul (sq w) (sq p)) (ratR.mul (sq e) (sq q))) (ratR.neg (ratR.mul (ratR.mul (ratR.add w w) e) (ratR.mul p q))) := by
        unfold sq sb
        lib_ring
      rw [z, he]
      lib_ring)
  rw [(c4 l).s.ad, (c4 l).s.sc, (c4 l).s.sc] at mo
  apply UVRec.of_sub ratR ratO
  apply CurlOp.hf
  have x := xw x0 t ht j
  have c0 := ratO.mul_nonneg _ _ (t_0 x0 h16 t ht) (cn_0 (xx x0 j))
  have q := ratO.mul_nonneg _ _ c0 (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ mo) (ratO.mul_nonneg _ _ (sq0 (wj j)) (to_sub ratR ratO _ _ A))) (to_sub ratR ratO _ _ C))
  refine of_cert ratR ratO _ _ _ q ?_
  unfold us ln
  generalize I4 (l + 1) (fun x => ratR.mul (it l t g m x) (La l (it l t f n) x)) = p
  generalize I4 (l + 1) (fun b => sq (it l t g m b)) = p1
  generalize I4 (l + 1) (fun b => sq (La l (it l t f n) b)) = p2
  generalize vj j = v
  generalize ratR.mul t (cN ratR (xx x0 j)) = c at x ⊢
  generalize wj j = w at x ⊢
  have z : ratR.mul c (ratR.add (ratR.add (ratR.add (ratR.add (ratR.mul (sq w) p1) p2) (ratR.neg (ratR.mul (ratR.mul (ratR.add w w) e) p))) (ratR.mul (sq w) (ratR.add (ratR.add v v) (ratR.neg p1))))
      (ratR.add (ratR.mul (ratR.mul (ratR.add v v) w) w) (ratR.neg p2))) = ratR.mul (ratR.mul c w) (ratR.add (ratR.add (ratR.mul (ratR.add v v) w) (ratR.mul (ratR.add v v) w)) (ratR.neg (ratR.add (ratR.mul e p) (ratR.mul e p)))) := by
    unfold sq
    lib_ring
  rw [z, x]
  lib_ring
end

end EnDec
#print axioms EnDec.sN_l
#print axioms EnDec.vk_c
#print axioms EnDec.lap_c
#print axioms EnDec.sv_c
#print axioms EnDec.lc
#print axioms EnDec.pr_L
#print axioms EnDec.sy
#print axioms EnDec.p_nn
#print axioms EnDec.enf
#print axioms EnDec.lnf
#print axioms EnDec.t_4
#print axioms EnDec.en_s
#print axioms EnDec.ln_0
#print axioms EnDec.en_m
#print axioms EnDec.ln_m
#print axioms EnDec.tel
#print axioms EnDec.xw
#print axioms EnDec.dv
#print axioms EnDec.en_j
#print axioms EnDec.ln_j
#print axioms EnDec.it_c
#print axioms EnDec.it_L
#print axioms EnDec.it_a
#print axioms EnDec.dk
