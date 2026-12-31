/-
  ym/CovEn — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15e8): the energy of the covariant averages, for every field of unit quaternions on the links of the box of ym/SiteRed.
    adj      Σ g · d_k' w = Σ d_k g · w: the backward covariant difference is the adjoint of the forward one
    sy, par  the covariant Laplacian Δ is symmetric and Σ f · Δ f = E(f) = Σ_k Σ_x |d_k f|²
    lsq      |Δ f|² ≤ 16 E(f)
    drop     |S f|² + t E(f) ≤ |f|² and enf: E(S f) + t |Δ f|² ≤ E(f) for S = 1 − t Δ, 16 t ≤ 1
    en_j     **Σ_k Σ_x |d_k Sⁿ f|² ≤ 2 · 2^(−4j) · 4^(−j)** and ln_j: **Σ_x |Δ Sⁿ f|² ≤ 2 · 2^(−4j) · 4^(−2j)** after a number of steps of the order 4^j x0, for |f| ≤ s with Σ s = 1
  No bound of the curvature is assumed, and the constants are free of the box: in the sum of the squares the covariant averages gain the same powers as the free ones (ym/EnDec).
  The bounds are for the squares summed over the sites; the values at a point, and the correlations of DefClos.FamB, are not treated here.  FamB, Band0, OneCell and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SiteRed
import ym.EnDec
import ym.CovMis

namespace CovEn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec TwistGap SheetSum CurlVar DiaMag CurvLap CurvTel BlkProd FreeDec SiteRed
open FreeLift (dr)
open CurlOp (rv)
open SU2Char (cN)
open ScaleSys (cn_0 sN)
open NashSeq (xx Nn)
open SumDec (wj)
open CycAve (c4)

theorem d_c (u v : V3 Q) : dot ratR u v = dot ratR v u := by
  cases u
  cases v
  dsimp only [dot]
  lib_ring
theorem d_s (u v w : V3 Q) : dot ratR u (ad ratR v (ng ratR w)) = ratR.add (dot ratR u v) (ratR.mul (ratR.neg ratR.one) (dot ratR u w)) := by
  cases u
  cases v
  cases w
  dsimp only [dot, ad, ng]
  lib_ring

/-- four vectors -/
theorem n4 (a b c d : V3 Q) : ratO.le (nr ratR (ad ratR a (ad ratR b (ad ratR c (ad ratR d ⟨ratR.zero, ratR.zero, ratR.zero⟩)))))
    (ratR.mul (cN ratR 4) (ratR.add (ratR.add (ratR.add (nr ratR a) (nr ratR b)) (nr ratR c)) (nr ratR d))) := by
  have q := fun u v : V3 Q => nr0 ratR ratO (ad ratR u (ng ratR v))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (q a b) (q a c)) (nn_add ratR ratO _ _ (q a d) (q b c))) (nn_add ratR ratO _ _ (q b d) (q c d))) ?_
  show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _) _ = _
  cases a
  cases b
  cases c
  cases d
  dsimp only [nr, dot, ad, ng]
  lib_ring

theorem n2v (a b : V3 Q) : ratO.le (nr ratR (ad ratR a (ng ratR b))) (ratR.add (ratR.add (nr ratR a) (nr ratR a)) (ratR.add (nr ratR b) (nr ratR b))) := by
  refine of_cert ratR ratO _ _ _ (nr0 ratR ratO (ad ratR a b)) ?_
  cases a
  cases b
  dsimp only [nr, dot, ad, ng]
  lib_ring

section
variable (l : Nat)

/-- **the sum over the sites** -/
def PP (F : Si l → Q) : Q := I4 (l + 1) (fun b => F (red l b))

theorem pcg (F G : Si l → Q) (e : ∀ x, F x = G x) : PP l F = PP l G := (c4 l).s.cg _ _ (fun _ => e _)
theorem pad (F G : Si l → Q) : PP l (fun x => ratR.add (F x) (G x)) = ratR.add (PP l F) (PP l G) := (c4 l).s.ad _ _
theorem psc (c : Q) (F : Si l → Q) : PP l (fun x => ratR.mul c (F x)) = ratR.mul c (PP l F) := (c4 l).s.sc _ _
theorem pmo (F G : Si l → Q) (e : ∀ x, ratO.le (F x) (G x)) : ratO.le (PP l F) (PP l G) := (c4 l).s.mo _ _ (fun _ => e _)
theorem pnn (F : Si l → Q) (e : ∀ x, ratO.le ratR.zero (F x)) : ratO.le ratR.zero (PP l F) := EnDec.p_nn _ _ _ _ _ 4 (c4 l) _ (fun _ => e _)
/-- the sum does not change under a shift -/
theorem psh (F : Si l → Q) (k : Nat) (hk : k < 4) : PP l (fun x => F (sg l k x)) = PP l F := by
  refine Eq.trans ((c4 l).s.cg _ _ (fun b => ?_)) ((c4 l).iu k (fun b => F (red l b)) hk (per l F))
  exact congrArg F (red_u l k hk b).symm
theorem pst (F : Si l → Q) (k : Nat) (hk : k < 4) : PP l (fun x => F (ta l k x)) = PP l F := by
  rw [← psh l (fun x => F (ta l k x)) k hk]
  exact pcg l _ _ (fun x => congrArg F (ts l k x))

/-- the product and the square of fields -/
def ii (f g : Si l → V3 Q) : Q := PP l (fun x => dot ratR (f x) (g x))
def nn (f : Si l → V3 Q) : Q := PP l (fun x => nr ratR (f x))
theorem nn_0 (f : Si l → V3 Q) : ratO.le ratR.zero (nn l f) := pnn l _ (fun _ => nr0 ratR ratO _)
theorem ii_c (f g : Si l → V3 Q) : ii l f g = ii l g f := pcg l _ _ (fun _ => d_c _ _)

variable (u : Nat → Si l → H4 Q) (hu : ∀ k x, qn ratR (u k x) = ratR.one)

/-- the differences, the Laplacian and the average -/
def dU (k : Nat) (f : Si l → V3 Q) : Si l → V3 Q := dd (Us u (sg l) k) f
def dR (k : Nat) (f : Si l → V3 Q) : Si l → V3 Q := dd (Ur u (ta l) k) f
def LL (f : Si l → V3 Q) : Si l → V3 Q := La u (sg l) (ta l) dr f
def SS (t : Q) (f : Si l → V3 Q) : Si l → V3 Q := Sm t (La u (sg l) (ta l) dr) f
/-- **the energy** -/
def EE (f : Si l → V3 Q) : Q := sN (fun k => nn l (dU l u k f)) 4
theorem EE_0 (f : Si l → V3 Q) : ratO.le ratR.zero (EE l u f) :=
  nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.le_refl _) (nn_0 l _)) (nn_0 l _)) (nn_0 l _)) (nn_0 l _)

/-- **the adjoint** -/
theorem adj (g w : Si l → V3 Q) (k : Nat) (hk : k < 4) : ii l g (dR l u k w) = ii l (dU l u k g) w := by
  have a : ii l g (dR l u k w) = ratR.add (PP l (fun x => dot ratR (g x) (Ur u (ta l) k w x))) (ratR.mul (ratR.neg ratR.one) (ii l g w)) := by
    unfold ii
    rw [← psc, ← pad]
    exact pcg l _ _ (fun x => d_s _ _ _)
  have b : ii l (dU l u k g) w = ratR.add (PP l (fun x => dot ratR (Us u (sg l) k g x) (w x))) (ratR.mul (ratR.neg ratR.one) (ii l g w)) := by
    unfold ii
    rw [← psc, ← pad]
    refine pcg l _ _ (fun x => ?_)
    rw [d_c, d_c (Us u (sg l) k g x), d_c (g x)]
    exact d_s _ _ _
  rw [a, b, ← psh l (fun x => dot ratR (g x) (Ur u (ta l) k w x)) k hk]
  refine congrArg (fun z => ratR.add z _) (pcg l _ _ (fun x => ?_))
  show dot ratR (g (sg l k x)) (rv (qc ratR (u k (ta l k (sg l k x)))) (w (ta l k (sg l k x)))) = dot ratR (rv (u k x) (g (sg l k x))) (w x)
  rw [ts l k x]
  exact (CovShift.rv_dl _ _ _).symm

theorem sy (g f : Si l → V3 Q) : ii l g (LL l u f) = sN (fun k => ii l (dU l u k g) (dU l u k f)) 4 := by
  have a : ii l g (LL l u f) = PP l (fun x => sN (fun k => dot ratR (g x) (dR l u k (dU l u k f) x)) 4) := pcg l _ _ (fun x => by
    show dot ratR (g x) (ad ratR (dR l u 0 (dU l u 0 f) x) (ad ratR (dR l u 1 (dU l u 1 f) x) (ad ratR (dR l u 2 (dU l u 2 f) x) (ad ratR (dR l u 3 (dU l u 3 f) x) ⟨ratR.zero, ratR.zero, ratR.zero⟩)))) =
      ratR.add (ratR.add (ratR.add (ratR.add ratR.zero (dot ratR (g x) (dR l u 0 (dU l u 0 f) x))) (dot ratR (g x) (dR l u 1 (dU l u 1 f) x))) (dot ratR (g x) (dR l u 2 (dU l u 2 f) x))) (dot ratR (g x) (dR l u 3 (dU l u 3 f) x))
    generalize g x = v
    generalize dR l u 0 (dU l u 0 f) x = a
    generalize dR l u 1 (dU l u 1 f) x = b
    generalize dR l u 2 (dU l u 2 f) x = c
    generalize dR l u 3 (dU l u 3 f) x = d
    cases v
    cases a
    cases b
    cases c
    cases d
    dsimp only [dot, ad]
    lib_ring)
  rw [a]
  refine (BlkTor.sf_s (I4 (l + 1)) (c4 l).s (fun k b => dot ratR (g (red l b)) (dR l u k (dU l u k f) (red l b))) 4).trans ?_
  exact PoinLine.s_cg _ _ 4 (fun k hk => adj l u g (dU l u k f) k hk)

/-- **the energy is the product with the Laplacian** -/
theorem par (f : Si l → V3 Q) : ii l f (LL l u f) = EE l u f := sy l u f f
/-- **the Laplacian is symmetric** -/
theorem sym (g f : Si l → V3 Q) : ii l g (LL l u f) = ii l f (LL l u g) := by
  rw [sy, sy]
  exact PoinLine.s_cg _ _ 4 (fun k _ => ii_c l _ _)

include hu in
theorem nR (w : Si l → V3 Q) (k : Nat) (hk : k < 4) : ratO.le (nn l (dR l u k w)) (ratR.mul (cN ratR 4) (nn l w)) := by
  have a := pmo l (fun x => nr ratR (dR l u k w x)) (fun x => ratR.add (ratR.add (nr ratR (w (ta l k x))) (nr ratR (w (ta l k x)))) (ratR.add (nr ratR (w x)) (nr ratR (w x)))) (fun x => by
    have b := n2v (Ur u (ta l) k w x) (w x)
    have e : nr ratR (Ur u (ta l) k w x) = nr ratR (w (ta l k x)) := by
      show nr ratR (rv (qc ratR (u k (ta l k x))) (w (ta l k x))) = _
      rw [CurlOp.rv_n, RectStokes.qn_qc, hu]
      generalize nr ratR (w (ta l k x)) = y
      lib_ring
    rw [e] at b
    exact b)
  rw [pad, pad, pad, pst l (fun x => nr ratR (w x)) k hk] at a
  refine ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (PP l (fun x => nr ratR (w x)))
  generalize PP l (fun x => nr ratR (w x)) = y
  lib_ring

include hu in
/-- **the squares of the Laplacian** -/
theorem lsq (f : Si l → V3 Q) : ratO.le (nn l (LL l u f)) (ratR.mul (cN ratR 16) (EE l u f)) := by
  have a := pmo l (fun x => nr ratR (LL l u f x)) _ (fun x => n4 (dR l u 0 (dU l u 0 f) x) (dR l u 1 (dU l u 1 f) x) (dR l u 2 (dU l u 2 f) x) (dR l u 3 (dU l u 3 f) x))
  rw [psc, pad, pad, pad] at a
  have b0 := nR l u hu (dU l u 0 f) 0 (by decide)
  have b1 := nR l u hu (dU l u 1 f) 1 (by decide)
  have b2 := nR l u hu (dU l u 2 f) 2 (by decide)
  have b3 := nR l u hu (dU l u 3 f) 3 (by decide)
  have c := ratO.mul_nonneg _ _ (cn_0 4) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b0) (to_sub ratR ratO _ _ b1)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b2) (to_sub ratR ratO _ _ b3)))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) c) ?_
  rw [← c44]
  show ratR.add (ratR.mul _ (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero (nn l (dU l u 0 f))) (nn l (dU l u 1 f))) (nn l (dU l u 2 f))) (nn l (dU l u 3 f)))) (ratR.neg (PP l (fun x => nr ratR (LL l u f x)))) =
    ratR.add (ratR.add (ratR.mul (cN ratR 4) (ratR.add (ratR.add (ratR.add (nn l (dR l u 0 (dU l u 0 f))) (nn l (dR l u 1 (dU l u 1 f)))) (nn l (dR l u 2 (dU l u 2 f)))) (nn l (dR l u 3 (dU l u 3 f))))) (ratR.neg (PP l (fun x => nr ratR (LL l u f x))))) _
  generalize PP l (fun x => nr ratR (LL l u f x)) = z
  generalize nn l (dR l u 0 (dU l u 0 f)) = y0
  generalize nn l (dR l u 1 (dU l u 1 f)) = y1
  generalize nn l (dR l u 2 (dU l u 2 f)) = y2
  generalize nn l (dR l u 3 (dU l u 3 f)) = y3
  generalize nn l (dU l u 0 f) = x0
  generalize nn l (dU l u 1 f) = x1
  generalize nn l (dU l u 2 f) = x2
  generalize nn l (dU l u 3 f) = x3
  generalize cN ratR 4 = c
  lib_ring

variable (t : Q) (t0 : ratO.le ratR.zero t) (t1 : ratO.le (ratR.mul (cN ratR 16) t) ratR.one)

/-- the Laplacian of the average -/
theorem lS (f : Si l → V3 Q) (x : Si l) : LL l u (SS l u t f) x = ad ratR (LL l u f x) (sc ratR (ratR.neg t) (LL l u (LL l u f) x)) := by
  have H := la_l u (sg l) (ta l) dr
  show La u (sg l) (ta l) dr (fa f (fc (ratR.neg t) (LL l u f))) x = _
  rw [H.l.a, H.c]
  rfl

include hu t0 t1 in
/-- **the squares fall by the energy** -/
theorem drop (f : Si l → V3 Q) : ratO.le (ratR.add (nn l (SS l u t f)) (ratR.mul t (EE l u f))) (nn l f) := by
  have e : ratR.add (nn l f) (ratR.add (ratR.mul (ratR.neg (ratR.add t t)) (ii l f (LL l u f))) (ratR.mul (ratR.mul t t) (nn l (LL l u f)))) = nn l (SS l u t f) := by
    unfold nn ii
    rw [← psc, ← psc, ← pad, ← pad]
    exact pcg l _ _ (fun x => by
      show _ = nr ratR (ad ratR (f x) (sc ratR (ratR.neg t) (LL l u f x)))
      generalize f x = a
      generalize LL l u f x = b
      cases a
      cases b
      dsimp only [nr, dot, ad, sc]
      lib_ring)
  rw [par] at e
  rw [← e]
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) (to_sub ratR ratO _ _ (lsq l u hu f))
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 (EE_0 l u f)) (to_sub ratR ratO _ _ t1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
  generalize nn l (LL l u f) = x
  generalize nn l f = y
  generalize EE l u f = z
  generalize cN ratR 16 = c
  lib_ring

include hu t0 t1 in
/-- **the energy falls by the squares of the Laplacian** -/
theorem enf (f : Si l → V3 Q) : ratO.le (ratR.add (EE l u (SS l u t f)) (ratR.mul t (nn l (LL l u f)))) (EE l u f) := by
  have e : ratR.add (ii l f (LL l u f)) (ratR.add (ratR.mul (ratR.neg t) (ii l f (LL l u (LL l u f)))) (ratR.add (ratR.mul (ratR.neg t) (nn l (LL l u f))) (ratR.mul (ratR.mul t t) (ii l (LL l u f) (LL l u (LL l u f)))))) =
      ii l (SS l u t f) (LL l u (SS l u t f)) := by
    unfold nn ii
    rw [← psc, ← psc, ← psc, ← pad, ← pad, ← pad]
    exact pcg l _ _ (fun x => by
      rw [lS]
      show _ = dot ratR (ad ratR (f x) (sc ratR (ratR.neg t) (LL l u f x))) _
      generalize f x = a
      generalize LL l u (LL l u f) x = c
      generalize LL l u f x = b
      cases a
      cases b
      cases c
      dsimp only [nr, dot, ad, sc]
      lib_ring)
  have s : ii l f (LL l u (LL l u f)) = nn l (LL l u f) := sym l u f (LL l u f)
  rw [par, par, par, s] at e
  rw [← e]
  have a := ratO.mul_nonneg _ _ t0 (to_sub ratR ratO _ _ (drop l u hu t t0 t1 (LL l u f)))
  have b := ratO.mul_nonneg _ _ t0 (nn_0 l (SS l u t (LL l u f)))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
  generalize nn l (SS l u t (LL l u f)) = x
  generalize nn l (LL l u f) = y
  generalize EE l u (LL l u f) = z
  generalize EE l u f = w
  lib_ring

include hu t0 t1 in
theorem lnf (f : Si l → V3 Q) : ratO.le (nn l (LL l u (SS l u t f))) (nn l (LL l u f)) := by
  have e : nn l (LL l u (SS l u t f)) = nn l (SS l u t (LL l u f)) := pcg l _ _ (fun x => congrArg (nr ratR) (lS l u t f x))
  rw [e]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (drop l u hu t t0 t1 (LL l u f))) (ratO.mul_nonneg _ _ t0 (EE_0 l u (LL l u f)))) ?_
  lib_ring

/-! ## n steps -/

/-- n averages -/
def Sn (f : Si l → V3 Q) (n : Nat) : Si l → V3 Q := CurvTel.it (SS l u t) f n

include hu t0 t1 in
theorem en_s (f : Si l → V3 Q) (n : Nat) : ratO.le (ratR.add (EE l u (Sn l u t f (n + 1))) (ratR.mul t (nn l (LL l u (Sn l u t f n))))) (EE l u (Sn l u t f n)) := enf l u hu t t0 t1 (Sn l u t f n)
include hu t0 t1 in
theorem en_m (f : Si l → V3 Q) (n : Nat) : ratO.le (EE l u (Sn l u t f (n + 1))) (EE l u (Sn l u t f n)) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (en_s l u hu t t0 t1 f n)) (ratO.mul_nonneg _ _ t0 (nn_0 l (LL l u (Sn l u t f n))))) ?_
  lib_ring
end

section
variable (l : Nat) (u : Nat → Si l → H4 Q) (hu : ∀ k x, qn ratR (u k x) = ratR.one) (J : Nat) (hL : ∃ m, l + 1 = m * n2 J) (x0 : Nat) (h16 : ∃ i, x0 = 16 + i)
  (t : Q) (ht : ratR.mul (cN ratR x0) t = ratR.one) (f : Si l → V3 Q) (s : Si l → Q) (hM : Mj f s) (h1 : PP l s = ratR.one) (j : Nat) (hj : ∃ i, J = j + i)

include hu h16 ht hM in
/-- at one site -/
theorem sq_p (n : Nat) (b : B4) : ratO.le (nr ratR (Sn l u t f n (red l b))) (PoinLine.sq (FreeDec.it l t (fun b => s (red l b)) n b)) := by
  have t0 := t_0 x0 h16 t ht
  have t8 : ratO.le (ratR.mul t (cN ratR (dr.length + dr.length))) ratR.one := by
    have q := t_2 x0 h16 t ht
    have c : cN ratR (dr.length + dr.length) = ratR.add (cN ratR 4) (cN ratR 4) := SU2Char.cN_add ratR 4 4
    rw [c]
    exact q
  have i := (iter (nb u (sg l) (ta l) t dr) (nb_ok u (sg l) (ta l) hu t t0 dr t8) f s hM n (red l b)).2
  have e := avg_n u (sg l) (ta l) hu (SiteRed.st l) t dr f n (red l b)
  have e2 := FreeLift.h0n_e u (sg l) (ta l) (SiteRed.st l) l (red l) (red_u l) (red_d l) t s n b
  rw [e, ← e2] at i
  exact i

include hu h16 ht hM in
theorem sq_n (n : Nat) : ratO.le (nn l (Sn l u t f n)) (us l t (fun b => s (red l b)) n) :=
  (c4 l).s.mo (fun b => nr ratR (Sn l u t f n (red l b))) (fun b => PoinLine.sq (FreeDec.it l t (fun b => s (red l b)) n b)) (sq_p l u hu x0 h16 t ht f s hM n)

include hu hL h16 ht hM h1 hj in
/-- the squares of the averages, from the free ones -/
theorem sq_j (k : Nat) : ratO.le (nn l (Sn l u t f (Nn x0 j + k))) (ratR.add (vj j) (vj j)) := by
  have d := decay l J hL x0 h16 t ht (fun b => s (red l b)) (per l s) (fun b => (hM (red l b)).1) h1 j hj k
  generalize Nn x0 j + k = n at d ⊢
  exact ratO.le_trans _ _ _ (sq_n l u hu x0 h16 t ht f s hM n) d

include hu hL h16 ht hM h1 hj in
/-- **the covariant differences of the averages** -/
theorem en_j (k : Nat) : ratO.le (EE l u (Sn l u t f ((Nn x0 j + k) + xx x0 j))) (ratR.mul (ratR.add (vj j) (vj j)) (wj j)) := by
  have t0 := t_0 x0 h16 t ht
  have t1 := t_1 x0 h16 t ht
  have a := EnDec.tel t t0 (fun n => nn l (Sn l u t f n)) (fun n => EE l u (Sn l u t f n)) (fun n => drop l u hu t t0 t1 (Sn l u t f n)) (en_m l u hu t t0 t1 f) (Nn x0 j + k) (xx x0 j)
  exact EnDec.dv x0 t ht j _ _ _ (nn_0 l _) (ratO.le_trans _ _ _ a (sq_j l u hu J hL x0 h16 t ht f s hM h1 j hj k))

include hu hL h16 ht hM h1 hj in
/-- **the covariant Laplacian of the averages** -/
theorem ln_j (k : Nat) : ratO.le (nn l (LL l u (Sn l u t f (((Nn x0 j + k) + xx x0 j) + xx x0 j)))) (ratR.mul (ratR.mul (ratR.add (vj j) (vj j)) (wj j)) (wj j)) := by
  have t0 := t_0 x0 h16 t ht
  have t1 := t_1 x0 h16 t ht
  have a := EnDec.tel t t0 (fun n => EE l u (Sn l u t f n)) (fun n => nn l (LL l u (Sn l u t f n))) (en_s l u hu t t0 t1 f) (fun n => lnf l u hu t t0 t1 (Sn l u t f n)) ((Nn x0 j + k) + xx x0 j) (xx x0 j)
  exact EnDec.dv x0 t ht j _ _ _ (EE_0 l u _) (ratO.le_trans _ _ _ a (en_j l u hu J hL x0 h16 t ht f s hM h1 j hj k))
end

end CovEn
#print axioms CovEn.d_c
#print axioms CovEn.d_s
#print axioms CovEn.n4
#print axioms CovEn.n2v
#print axioms CovEn.pcg
#print axioms CovEn.pad
#print axioms CovEn.psc
#print axioms CovEn.pmo
#print axioms CovEn.pnn
#print axioms CovEn.psh
#print axioms CovEn.pst
#print axioms CovEn.nn_0
#print axioms CovEn.ii_c
#print axioms CovEn.EE_0
#print axioms CovEn.adj
#print axioms CovEn.sy
#print axioms CovEn.par
#print axioms CovEn.sym
#print axioms CovEn.nR
#print axioms CovEn.lsq
#print axioms CovEn.lS
#print axioms CovEn.drop
#print axioms CovEn.enf
#print axioms CovEn.lnf
#print axioms CovEn.en_s
#print axioms CovEn.en_m
#print axioms CovEn.sq_j
#print axioms CovEn.en_j
#print axioms CovEn.ln_j
#print axioms CovEn.sq_p
#print axioms CovEn.sq_n
