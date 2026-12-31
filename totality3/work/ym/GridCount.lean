/-
  ym/GridCount — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 13): the count of the grid points near a centre.
  sg X n is the sum of the bump (1 − |a h − X|²)^M over the points a h with n steps in each of three coordinates; X is the centre.
    s3_ae    a pointwise additive error η costs n³ η
    fl       every number between 0 and n h is within h of a multiple t h, t ≤ n
    mv       **sg X n ≤ sg Y N + n³ M 6 D d when t h + X − Y is at most d and t + n ≤ N, in each coordinate**
    up       **p³ Σ_(a < q N) bump(μ (a h − X)) ≤ q³ (sg Y N' + (p N)³ M 6 D d) + (p q N)³ M 6 D (p h)** for μ q = p and Y near t h + μ X
  mv with a fixed centre X bounds the count from below for every Y, and up with a fixed centre Y bounds the wider bump from above for every X.
  With ym/BumpIn these are the two bounds asked in ym/BumpErr; the choice of the numbers is not made here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BumpIn
import ym.MeasLoss

namespace GridCount

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum GridCmp GridBump BumpIn
open RadMom (ab)

/-- n³ η -/
def cu (n : Nat) (η : Q) : Q := ratR.mul (cN ratR n) (ratR.mul (cN ratR n) (ratR.mul (cN ratR n) η))

theorem s3_ae (F G : Nat → Nat → Nat → Q) (η : Q) (n : Nat) (h : ∀ a b c, a < n → b < n → c < n → ratO.le (F a b c) (ratR.add (G a b c) η)) :
    ratO.le (GridCmp.s3 ratR F n) (ratR.add (GridCmp.s3 ratR G n) (cu n η)) := by
  have k1 : ∀ a b, a < n → b < n → ratO.le (sN ratR (fun c => F a b c) n) (ratR.add (sN ratR (fun c => G a b c) n) (ratR.mul (cN ratR n) η)) := fun a b ha hb => by
    rw [← sN_ac]
    exact sN_mo ratR ratO _ _ n (fun c hc => h a b c ha hb hc)
  have k2 : ∀ a, a < n → ratO.le (sN ratR (fun b => sN ratR (fun c => F a b c) n) n) (ratR.add (sN ratR (fun b => sN ratR (fun c => G a b c) n) n) (ratR.mul (cN ratR n) (ratR.mul (cN ratR n) η))) := fun a ha => by
    rw [← sN_ac]
    exact sN_mo ratR ratO _ _ n (fun b hb => k1 a b ha hb)
  unfold cu GridCmp.s3
  rw [← sN_ac]
  exact sN_mo ratR ratO _ _ n (fun a ha => k2 a ha)

/-- **the nearest multiple from below** -/
theorem fl (h : Q) (h0 : ratO.le ratR.zero h) (z : Q) (z0 : ratO.le ratR.zero z) : ∀ n, ratO.le z (ratR.mul (cN ratR n) h) →
    ∃ t, t ≤ n ∧ ab ratR ratO (ratR.add (ratR.mul (cN ratR t) h) (ratR.neg z)) h
  | 0, hz => ⟨0, Nat.le_refl 0, by
      have e : ratR.mul (cN ratR 0) h = ratR.zero := by
        show ratR.mul ratR.zero h = ratR.zero
        lib_ring
      rw [e] at hz ⊢
      exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h0 z0) (by lib_ring), of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h0 (to_sub ratR ratO _ _ hz)) (by lib_ring)⟩⟩
  | n + 1, hz => by
    cases ratO.le_total z (ratR.mul (cN ratR n) h) with
    | inl a =>
      obtain ⟨t, h1, h2⟩ := fl h h0 z z0 n a
      exact ⟨t, Nat.le_succ_of_le h1, h2⟩
    | inr a =>
      have hz' : ratO.le z (ratR.mul (ratR.add ratR.one (cN ratR n)) h) := hz
      refine ⟨n, Nat.le_succ n, ?_, ?_⟩
      · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h0 (to_sub ratR ratO _ _ a)) (by lib_ring)
      · exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hz') (by lib_ring)

section
variable (M : Nat) (h D : Q)

/-- a coordinate of a point of the grid, from the centre -/
def pt (x : Q) (a : Nat) : Q := ratR.add (ratR.mul (cN ratR a) h) (ratR.neg x)
/-- the sum of the bump with the centre (x, y, z) -/
def sg (x y z : Q) (n : Nat) : Q := GridCmp.s3 ratR (fun a b c => bp M (pt h x a) (pt h y b) (pt h z c)) n

/-- the centres x and y after t steps, for n steps from x -/
structure Nx (x y : Q) (t n : Nat) (d : Q) : Prop where
  cl : ab ratR ratO (ratR.add (ratR.add (ratR.mul (cN ratR t) h) x) (ratR.neg y)) d
  sx : ∀ a, a < n → ab ratR ratO (pt h x a) D
  sy : ∀ a, a < n → ab ratR ratO (pt h y (t + a)) D

theorem nx_d (x y : Q) (t n : Nat) (d : Q) (k : Nx h D x y t n d) (a : Nat) : ab ratR ratO (ratR.add (pt h y (t + a)) (ratR.neg (pt h x a))) d := by
  have e : ratR.add (pt h y (t + a)) (ratR.neg (pt h x a)) = ratR.add (ratR.add (ratR.mul (cN ratR t) h) x) (ratR.neg y) := by
    unfold pt
    rw [SU2Char.cN_add]
    lib_ring
  rw [e]
  exact k.cl

variable (h3 : ratO.le (ratR.add (ratR.add (ratR.mul D D) (ratR.mul D D)) (ratR.mul D D)) ratR.one)

include h3 in
/-- **moving the centre** -/
theorem mv (x1 x2 x3 y1 y2 y3 d : Q) (d0 : ratO.le ratR.zero d) (t1 t2 t3 n r1 r2 r3 N : Nat) (e1 : t1 + n + r1 = N) (e2 : t2 + n + r2 = N) (e3 : t3 + n + r3 = N)
    (k1 : Nx h D x1 y1 t1 n d) (k2 : Nx h D x2 y2 t2 n d) (k3 : Nx h D x3 y3 t3 n d)
    (p0 : ∀ a b c, ratO.le ratR.zero (bp M (pt h y1 a) (pt h y2 b) (pt h y3 c))) :
    ratO.le (sg M h x1 x2 x3 n) (ratR.add (sg M h y1 y2 y3 N) (cu n (ratR.mul (cN ratR M) (er D d)))) := by
  refine ratO.le_trans _ _ _ (s3_ae _ (fun a b c => bp M (pt h y1 (t1 + a)) (pt h y2 (t2 + b)) (pt h y3 (t3 + c))) _ n (fun a b c ha hb hc =>
    bp_ch M _ _ _ _ _ _ d D d0 h3 (nx_d h D x1 y1 t1 n d k1 a) (k1.sx a ha) (k1.sy a ha) (nx_d h D x2 y2 t2 n d k2 b) (k2.sx b hb) (k2.sy b hb)
      (nx_d h D x3 y3 t3 n d k3 c) (k3.sx c hc) (k3.sy c hc))) ?_
  exact ratO.add_le_add _ _ _ _ (s3_in (fun a b c => bp M (pt h y1 a) (pt h y2 b) (pt h y3 c)) p0 t1 t2 t3 n r1 r2 r3 N e1 e2 e3) (ratO.le_refl _)

/-- the wider bump over q N steps against the bump over p N steps -/
theorem wd (h0 : ratO.le ratR.zero h) (μ : Q) (m0 : ratO.le ratR.zero μ) (p q N : Nat) (e : ratR.mul μ (cN ratR q) = cN ratR p) (x : Q)
    (b1 : ∀ j, j < N → ∀ i, i < q → ab ratR ratO (ratR.mul μ (pt h x (q * j + i))) D) (b2 : ∀ j, j < N → ∀ k, k < p → ab ratR ratO (pt h (ratR.mul μ x) (p * j + k)) D) :
    Bl (fun a => ratR.mul μ (pt h x a)) (pt h (ratR.mul μ x)) (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) D p q N where
  cl := bl_sc h x (ratR.mul μ x) μ ratR.zero p q N h0 m0 e (by
    have z : ratR.add (ratR.mul μ x) (ratR.neg (ratR.mul μ x)) = ratR.zero := by lib_ring
    rw [z]
    refine ⟨ratO.le_refl _, ?_⟩
    have z' : ratR.neg ratR.zero = ratR.zero := by lib_ring
    rw [z']
    exact ratO.le_refl _)
  sb := b1
  tb := b2

include h3 in
/-- **the count from above** -/
theorem up (h0 : ratO.le ratR.zero h) (μ : Q) (m0 : ratO.le ratR.zero μ) (p q N : Nat) (e : ratR.mul μ (cN ratR q) = cN ratR p) (x1 x2 x3 y1 y2 y3 d : Q)
    (d0 : ratO.le ratR.zero d) (t1 t2 t3 r1 r2 r3 N' : Nat) (e1 : t1 + p * N + r1 = N') (e2 : t2 + p * N + r2 = N') (e3 : t3 + p * N + r3 = N')
    (w1 : Bl (fun a => ratR.mul μ (pt h x1 a)) (pt h (ratR.mul μ x1)) (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) D p q N)
    (w2 : Bl (fun a => ratR.mul μ (pt h x2 a)) (pt h (ratR.mul μ x2)) (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) D p q N)
    (w3 : Bl (fun a => ratR.mul μ (pt h x3 a)) (pt h (ratR.mul μ x3)) (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) D p q N)
    (k1 : Nx h D (ratR.mul μ x1) y1 t1 (p * N) d) (k2 : Nx h D (ratR.mul μ x2) y2 t2 (p * N) d) (k3 : Nx h D (ratR.mul μ x3) y3 t3 (p * N) d)
    (p0 : ∀ a b c, ratO.le ratR.zero (bp M (pt h y1 a) (pt h y2 b) (pt h y3 c))) :
    ratO.le (cu p (GridCmp.s3 ratR (fun a b c => bp M (ratR.mul μ (pt h x1 a)) (ratR.mul μ (pt h x2 b)) (ratR.mul μ (pt h x3 c))) (q * N)))
      (ratR.add (cu q (ratR.add (sg M h y1 y2 y3 N') (cu (p * N) (ratR.mul (cN ratR M) (er D d)))))
        (ratR.mul (vo p q N) (ratR.mul (vo p q N) (ratR.mul (vo p q N) (ratR.mul (cN ratR M) (er D (ratR.add (ratR.mul (cN ratR p) h) ratR.zero))))))) := by
  have a := bp_3 M _ _ _ _ _ _ (ratR.add (ratR.mul (cN ratR p) h) ratR.zero) D p q N (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (cn_nn p) h0) (ratO.le_refl _)) h3 w1 w2 w3
  have b := mv M h D h3 (ratR.mul μ x1) (ratR.mul μ x2) (ratR.mul μ x3) y1 y2 y3 d d0 t1 t2 t3 (p * N) r1 r2 r3 N' e1 e2 e3 k1 k2 k3 p0
  refine ratO.le_trans _ _ _ a (ratO.add_le_add _ _ _ _ ?_ (ratO.le_refl _))
  have m := fun x y (g : ratO.le x y) => MeasLoss.ml (cN ratR q) x y (cn_nn q) g
  exact m _ _ (m _ _ (m _ _ b))
end

end GridCount
#print axioms GridCount.s3_ae
#print axioms GridCount.fl
#print axioms GridCount.nx_d
#print axioms GridCount.mv
#print axioms GridCount.wd
#print axioms GridCount.up
