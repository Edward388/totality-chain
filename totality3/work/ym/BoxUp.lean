/-
  ym/BoxUp — T45, CL1-b3 (Band0, region of BandP, step 47m-15ci): **the Boltzmann weight of the box at a point of the grid, near a flat base in any direction, from above**.
  The box, the base v and the action Ac are those of ym/BoxLow.  R is a linear map of the numbers of the point which keeps |x|² (a rotation of the three numbers of each link,
  the same for all links): the motion of the links is the same for all cells, so a base with holonomies in another direction sees the point R x.
    see       F0 sees the numbers below T.b + S.b only
    sz        |R (x + σ)|² ≤ (T.b + S.b) (2 t² + 2 s²)
    up        **if λ Ac(R x) ≤ S₀ and every number of R x is at most t, then E(K' − λ Ac(R x)) ≤ Q · Wi**, Wi the Gaussian weight of the form FF(R x) with the shift σ
  Q = Qa of ym/ActUp with the error (number of plaquettes) · e(t, s) + μ (T.b + S.b)(2 t² + 2 s²).
  The error is of third order in t and s, so this is for bases which commute up to a small enough error; configurations near the center need a base with curvature.  That the
  configurations of small action are near such bases is not shown here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxLow
import ym.ActUp

namespace BoxUp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open PivAdd (PD pd)
open PivFun (Is su fe)
open ModeSum (su_ext)
open TorCurl (pm pc n2 tt)
open BoxAt (nB tB')
open TreeAll FreeLnk AxOne GridBox
open CellDbl (pvs)
open PivGau (Vn)
open PivGrid (Wi)
open TreeExp (T4)
open ActLow (as Fa lam)
open ExpWei (xv)
open BoxLow (Ac nP)
open ActUp (Qa)

theorem su_c (c : Q) (f : Nat → Q) (h : ∀ l, ratO.le (f l) c) : ∀ n, ratO.le (su n f) (ratR.mul (cN ratR n) c)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring)
  | n + 1 => by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h n)) (to_sub ratR ratO _ _ (su_c c f h n))) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR n)) c) (ratR.neg (ratR.add (f n) (su n f))) = _
    generalize cN ratR n = a
    generalize su n f = b
    generalize f n = d
    lib_ring

/-- (a + b)² ≤ 2 a² + 2 b² -/
theorem sq2 (a b A B : Q) (ha : ratO.le (ratR.mul a a) A) (hb : ratO.le (ratR.mul b b) B) : ratO.le (ratR.mul (ratR.add a b) (ratR.add a b)) (ratR.add (ratR.add A A) (ratR.add B B)) := by
  have x := to_sub ratR ratO _ _ ha
  have y := to_sub ratR ratO _ _ hb
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ x x) (nn_add ratR ratO _ _ y y)) (TwistGap.sq0 ratR ratO (ratR.add a (ratR.neg b)))) ?_
  lib_ring

section
variable {i j : Nat} {T : Trs i j} (S : Sg T)

/-- **the form of the action sees the numbers of the point only** -/
theorem see (w0 w1 w2 w3 : Q × Q) (μ : Q) (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (FF S w0 w1 w2 w3 μ)) (f g : Nat → Q) (h : ∀ l, l < T.b + S.b → f l = g l) :
    F0 S w0 w1 w2 w3 f = F0 S w0 w1 w2 w3 g := by
  have a := PivSum.sees (T.b + S.b) E _ hE f g h
  have b := su_ext (T.b + S.b) (fun l => ratR.mul (f l) (f l)) (fun l => ratR.mul (g l) (g l)) (fun l hl => by
    show ratR.mul (f l) (f l) = ratR.mul (g l) (g l)
    rw [h l hl])
  rw [GridBox.mass, GridBox.mass, b] at a
  generalize ratR.mul μ (su (T.b + S.b) (fun l => ratR.mul (g l) (g l))) = c at a
  generalize F0 S w0 w1 w2 w3 f = x at a ⊢
  generalize F0 S w0 w1 w2 w3 g = y at a ⊢
  refine Eq.trans (b := ratR.add (ratR.add x c) (ratR.neg c)) (by lib_ring) ?_
  rw [a]
  lib_ring

variable (v0 v1 v2 v3 : Q × Q)

/-- the bound of |x + σ|² -/
def r2 (T : Trs i j) (S : Sg T) (t s : Q) : Q := ratR.mul (cN ratR (T.b + S.b)) (ratR.add (ratR.add (ratR.mul t t) (ratR.mul t t)) (ratR.add (ratR.mul s s) (ratR.mul s s)))

variable (Ro : (Nat → Q) → Nat → Q) (hR : ∀ f, su (T.b + S.b) (fun l => ratR.mul (Ro f l) (Ro f l)) = su (T.b + S.b) (fun l => ratR.mul (f l) (f l)))
  (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)
  (y : Nat × Bx i j → H4 Q) (s : Q) (hs : ∀ a, Nb ratR ratO (m1 ratR (y a)) s) (σ : Nat → Q)
  (hσ : ∀ x l, l < T.b + S.b → Ro (fun k => ratR.add (x k) (σ k)) l = ratR.add (Ro x l) (sh S v0 v1 v2 v3 y l))

include hR h0 h1 h2 h3 hs hσ in
/-- **the size of the point with its shift** -/
theorem sz (t : Q) (x : Nat → Q) (hx : ∀ l, ratO.le (ratR.mul (Ro x l) (Ro x l)) (ratR.mul t t)) :
    ratO.le (su (T.b + S.b) (fun l => ratR.mul (ratR.add (x l) (σ l)) (ratR.add (x l) (σ l)))) (r2 T S t s) := by
  have a := hR (fun k => ratR.add (x k) (σ k))
  have b := su_ext (T.b + S.b) (fun l => ratR.mul (Ro (fun k => ratR.add (x k) (σ k)) l) (Ro (fun k => ratR.add (x k) (σ k)) l))
    (fun l => ratR.mul (ratR.add (Ro x l) (sh S v0 v1 v2 v3 y l)) (ratR.add (Ro x l) (sh S v0 v1 v2 v3 y l))) (fun l hl => by
      show ratR.mul _ _ = _
      rw [hσ x l hl])
  have c := su_c _ (fun l => ratR.mul (ratR.add (Ro x l) (sh S v0 v1 v2 v3 y l)) (ratR.add (Ro x l) (sh S v0 v1 v2 v3 y l))) (fun l => sq2 _ _ _ _ (hx l) (BoxLow.sh_n S v0 v1 v2 v3 h0 h1 h2 h3 y s hs l)) (T.b + S.b)
  rw [← b] at c
  exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ a.symm) c

include hR h0 h1 h2 h3 hs hσ in
/-- **the weight at one point near one base** -/
theorem up (io : Q) (i0 : ratO.le ratR.zero io) (M : Nat) (h c : Q) (B ε : Q) (hB : ratO.le ratR.zero B) (hε : ratO.le ratR.zero ε) (N : Nat) (P : T4 B ε (N + 1))
    (μ : Q) (μ0 : ratO.le ratR.zero μ) (E' : PD (T.b + S.b)) (hE' : Is (T.b + S.b) E' (FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ))
    (E : PD (T.b + S.b)) (hE : Is (T.b + S.b) E (fun f => FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro f)))
    (y1 : ∀ d z, Tz T d z → (y (d, z)).v = ⟨ratR.zero, ratR.zero, ratR.zero⟩) (u : ∀ a, qn ratR (y a) = ratR.one) (s0 : ratO.le ratR.zero s)
    (t : Q) (t0 : ratO.le ratR.zero t) (K' S0 g w : Q) (w0 : ratO.le ratR.zero w) (hw : ratR.mul (cN ratR (M + 1)) w = ratR.one) (S00 : ratO.le ratR.zero S0)
    (er : Q) (her : er = ratR.mul (lam io M) (ratR.add (ratR.mul (nP i j) (BoxNear.ee ratR t s)) (ratR.mul μ (r2 T S t s))))
    (g2 : ratO.le (ratR.add (ratR.mul w (ratR.add S0 er)) (ratR.mul w (ratR.add S0 er))) ratR.one) (hg : ratO.le (ratR.mul w (ratR.mul (ratR.add S0 er) (ratR.add S0 er))) g)
    (hS : ratO.le S0 K') (hb : ratO.le (ratR.add (ratR.add K' er) (ratR.add g g)) B)
    (z : Vn Nat (T.b + S.b)) (hx : ∀ l, ratO.le (ratR.mul (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l)) (ratR.mul t t))
    (a1 : ratO.le (ratR.mul (lam io M) (Ac S v0 v1 v2 v3 y (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z))))) S0) :
    ratO.le (Fa io M h c (N + 1) (fun x => Ac S v0 v1 v2 v3 y (Ro x)) K' (T.b + S.b) z)
      (ratR.mul (Qa ε (T.b + S.b) M N (ratR.add K' er) g) (Wi io M h c (pvs (T.b + S.b) E) (as h c σ (T.b + S.b) E) (T.b + S.b) z)) := by
  subst her
  have A := GridBox.act S v0 v1 v2 v3 h0 h1 h2 h3 (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z))) t t0 hx (BoxLow.wt S v0 v1 v2 v3 _) (BoxLow.wt_1 S v0 v1 v2 v3 _) (BoxLow.wt_0 S v0 v1 v2 v3 _) y y1 s u hs s0
  have rr : ratO.le ratR.zero (r2 T S t s) := by
    have a := TwistGap.sq0 ratR ratO t
    have b := TwistGap.sq0 ratR ratO s
    exact ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO RootLow.o1 _) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a a) (nn_add ratR ratO _ _ b b))
  refine ActUp.pt io i0 M h c B ε hB hε N P (T.b + S.b) E _ (fun f => F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (Ro f)) hE μ μ0 (fun f => ?_) σ (fun x => Ac S v0 v1 v2 v3 y (Ro x))
    (ratR.mul (nP i j) (BoxNear.ee ratR t s)) K' S0 (r2 T S t s) g w w0 hw (RadMom.ab_nn ratR ratO _ _ A) S00 rr g2 hg hS hb z ?_ a1 (sz S v0 v1 v2 v3 Ro hR h0 h1 h2 h3 y s hs σ hσ t _ hx)
  · show FF S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) μ (Ro f) = _
    rw [GridBox.mass, hR]
  · show ratO.le (F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (Ro (fun k => ratR.add (fe (T.b + S.b) (xv h c (T.b + S.b) z) k) (σ k)))) _
    rw [see S _ _ _ _ μ E' hE' _ _ (hσ (fe (T.b + S.b) (xv h c (T.b + S.b) z)))]
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ A.2) ?_
    show ratR.add (ratR.add (Ac S v0 v1 v2 v3 y (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)))) (ratR.mul (nP i j) (BoxNear.ee ratR t s))) (ratR.neg (F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (sh S v0 v1 v2 v3 y l))))
      = ratR.add (ratR.mul (nP i j) (BoxNear.ee ratR t s)) (ratR.neg (ratR.neg (ratR.add (Ac S v0 v1 v2 v3 y (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)))) (ratR.neg (F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (sh S v0 v1 v2 v3 y l)))))))
    generalize F0 S (pm ratR v0 v0) (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) (fun l => ratR.add (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z)) l) (sh S v0 v1 v2 v3 y l)) = x1
    generalize Ac S v0 v1 v2 v3 y (Ro (fe (T.b + S.b) (xv h c (T.b + S.b) z))) = x2
    generalize ratR.mul (nP i j) (BoxNear.ee ratR t s) = x3
    lib_ring
end

end BoxUp
#print axioms BoxUp.su_c
#print axioms BoxUp.sq2
#print axioms BoxUp.see
#print axioms BoxUp.sz
#print axioms BoxUp.up
