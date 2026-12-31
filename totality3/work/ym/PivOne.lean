/-
  ym/PivOne — T45, CL1-b3 (Band0, region of BandP, step 47m-15bk): the sum of one Gaussian variable with the pivot q, for every q with one constant.
  gq q x = (1 − i q x²)₊^(M+1).  The grid has the step h, r is a rational number with r² near q, and r h = p η is a multiple of a fine step η.
    gq_ga    gq (r²) x is the weight g(r x) of ym/GauWei
    uni      the sums of g over all covering grids with p η ≤ d are within e of one number Γ, e = (2 R + 2 d) L 2 d
    up       **p η Σ_k gq q (x + k h) ≤ Γ + e for every shift x and every number of terms**, if r² ≤ q
    lo       **p η Σ_k gq q (x + k h) ≥ Γ − e**, if q ≤ r² and the grid covers the support
  So the sum times r h is Γ up to e with r on either side of the square root of q.  Γ does not depend on q, and no irrational number is used.
  This gives the one-variable bounds which ym/CellDbl asks for; they are not put together here.  BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GauWei
import ym.CutSharp
import ym.BumpIn

namespace PivOne

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open YMChain (Pos)
open RadMom (ab)
open LinkIntegral (pwR)
open BlockSum (sN sN_ad)
open RiemGrid (pt Rs c0)
open GauWei (ps ps_c ps_nn ps_ge ps_1 ps_0 ga Lg)

/-! ## powers -/

theorem pw_nn (a : Q) (a0 : ratO.le ratR.zero a) : ∀ n, ratO.le ratR.zero (pwR ratR a n)
  | 0 => RootLow.o1
  | n + 1 => ratO.mul_nonneg _ _ (pw_nn a a0 n) a0

theorem pw_mo (a b : Q) (a0 : ratO.le ratR.zero a) (h : ratO.le a b) : ∀ n, ratO.le (pwR ratR a n) (pwR ratR b n)
  | 0 => ratO.le_refl _
  | n + 1 => PlaqMove.mul_sq ratR ratO _ _ _ _ (pw_nn a a0 n) (ratO.le_trans _ _ _ a0 h) (pw_mo a b a0 h n) h

theorem ps_mo (x y : Q) (h : ratO.le x y) : ratO.le (ps x) (ps y) := by
  cases ps_c x with
  | inl a =>
    rw [a.1]
    exact ratO.le_trans _ _ _ h (ps_ge y)
  | inr a =>
    rw [a.1]
    exact ps_nn y

/-! ## the weight with the pivot q -/

section
variable (R : Q) (R0 : ratO.le ratR.zero R) (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) (M : Nat)

def gq (q x : Q) : Q := pwR ratR (ps (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul q (ratR.mul x x)))))) (M + 1)

theorem gq_nn (q x : Q) : ratO.le ratR.zero (gq i M q x) := pw_nn _ (ps_nn _) _

include i0 in
/-- a larger pivot, a smaller weight -/
theorem gq_mo (q q' x : Q) (h : ratO.le q q') : ratO.le (gq i M q' x) (gq i M q x) := by
  refine pw_mo _ _ (ps_nn _) (ps_mo _ _ ?_) _
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (TwistGap.sq0 ratR ratO x))) ?_
  lib_ring

include R0 i0 hi in
theorem gq_ga (r x : Q) : gq i M (ratR.mul r r) x = ga R i M (ratR.mul r x) := by
  have e : ratR.mul (ratR.mul r r) (ratR.mul x x) = ratR.mul (ratR.mul r x) (ratR.mul r x) := by lib_ring
  unfold gq
  rw [e]
  generalize ratR.mul r x = y
  have far : ratO.le (ratR.mul R R) (ratR.mul y y) → pwR ratR (ps (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul y y))))) (M + 1) = ratR.zero := fun h => by
    have t : ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul y y)))) ratR.zero := by
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ h)) ?_
      rw [← hi]
      lib_ring
    rw [ps_0 _ t]
    show ratR.mul (pwR ratR ratR.zero M) ratR.zero = ratR.zero
    generalize pwR ratR ratR.zero M = z
    lib_ring
  cases ratO.le_total R y with
  | inl a =>
    rw [GauWei.ga_hi R R0 i hi M y a]
    exact far (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ a) (nn_add ratR ratO _ _ R0 (ratO.le_trans _ _ _ R0 a))) (by lib_ring))
  | inr a =>
    cases ratO.le_total y (ratR.neg R) with
    | inl b =>
      rw [GauWei.ga_lo R R0 i hi M y b]
      exact far (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ b) (to_sub ratR ratO _ _ b)) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ R0 (to_sub ratR ratO _ _ b)) (ratO.mul_nonneg _ _ R0 (to_sub ratR ratO _ _ b)))) (by lib_ring))
    | inr b =>
      rw [GauWei.ga_in R i M y b a]
      have t : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul y y)))) := by
        refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b))) ?_
        rw [← hi]
        lib_ring
      rw [ps_1 _ t]

/-! ## one number for all grids -/

theorem ar (d z : Q) (hd : Pos ratR ratO d) : ∃ a, ratO.le z (ratR.mul (cN ratR a) d) := by
  obtain ⟨a, h⟩ := CutSharp.arch (ratR.mul z (invQ d))
  refine ⟨a, of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) hd.1) ?_⟩
  refine Eq.trans (b := ratR.add (ratR.mul (cN ratR a) d) (ratR.neg (ratR.mul z (ratR.mul d (invQ d))))) ?_ ?_
  · have q : ratR.mul d (invQ d) = ratR.one := mul_invQ _ hd.2
    rw [q]
    generalize ratR.mul (cN ratR a) d = u
    lib_ring
  · generalize cN ratR a = u
    generalize invQ d = v
    lib_ring

/-- the error -/
def er (d : Q) : Q := ratR.mul (ratR.add (ratR.add R R) (ratR.add d d)) (ratR.mul (Lg R i M) (ratR.add d d))

variable (η : Q) (hη : Pos ratR ratO η) (d : Q) (K : Nat) (hK : ratO.le R (pt η (ratR.neg R) 1 K))

include R0 i0 in
theorem lg_nn : ratO.le ratR.zero (Lg R i M) := ratO.mul_nonneg _ _ (c0 _) (ratO.mul_nonneg _ _ i0 (nn_add ratR ratO _ _ R0 R0))

/-- the number Γ -/
def Gm : Q := Rs (ga R i M) η (ratR.neg R) 1 K

include R0 i0 hi hη hK in
/-- **all covering grids** -/
theorem uni (p : Nat) (hp : Pos ratR ratO (ratR.mul (cN ratR p) η)) (hd : ratO.le (ratR.mul (cN ratR p) η) d) (x : Q) (n : Nat) (hx : ratO.le x (ratR.neg R)) (hn : ratO.le R (pt η x p n)) :
    ab ratR ratO (ratR.add (Rs (ga R i M) η x p n) (ratR.neg (Gm R i M η K))) (er R i M d) := by
  have rr : ratO.le ratR.zero (ratR.add (ratR.add R R) (ratR.mul (cN ratR p) η)) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ R0 R0) hp.1
  obtain ⟨a, ha⟩ := ar _ (ratR.add (ratR.add R R) (ratR.mul (cN ratR p) η)) hp
  obtain ⟨k, _, k2, k3⟩ := GridOne.land ratR.zero (ratR.add (ratR.add R R) (ratR.mul (cN ratR p) η)) _ hp.1 rr a (ratO.le_trans _ _ _ ha (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
  have e : ratR.mul (cN ratR (k + 1)) (ratR.mul (cN ratR p) η) = ratR.add (ratR.add ratR.zero (ratR.mul (cN ratR k) (ratR.mul (cN ratR p) η))) (ratR.mul (cN ratR p) η) := by
    show ratR.mul (ratR.add ratR.one (cN ratR k)) (ratR.mul (cN ratR p) η) = _
    generalize ratR.mul (cN ratR p) η = u
    generalize cN ratR k = v
    lib_ring
  have n1 : ratO.le (ratR.add (ratR.add R R) (ratR.mul (cN ratR p) η)) (ratR.mul (cN ratR (k + 1)) (ratR.mul (cN ratR p) η)) := by
    rw [e]
    exact k3
  have n2 : ratO.le (ratR.mul (cN ratR (k + 1)) (ratR.mul (cN ratR p) η)) (ratR.add (ratR.add R R) (ratR.add d d)) := by
    rw [e]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k2) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hd) (to_sub ratR ratO _ _ hd))) ?_
    generalize ratR.mul (cN ratR p) η = u
    generalize ratR.mul (cN ratR k) u = v
    lib_ring
  have t := GridOne.all (ga R i M) (Lg R i M) R (GauWei.ga_li R R0 i i0 hi M) (GauWei.ga_hi R R0 i hi M) (GauWei.ga_lo R R0 i hi M) η hη.1 R0 x p n (k + 1) hx hn n1
  have cv : ratO.le R (pt η (ratR.neg R) 1 (p * (k + 1))) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ n1) hp.1) ?_
    unfold pt
    rw [SU2CharExp.cN_mul ratR p (k + 1), SU2CharExp.cN_one]
    generalize cN ratR (k + 1) = v
    generalize cN ratR p = u
    lib_ring
  rw [GridOne.tw (ga R i M) R (GauWei.ga_hi R R0 i hi M) η hη.1 (ratR.neg R) 1 (p * (k + 1)) K cv hK] at t
  have dd : ratO.le (ratR.add (ratR.mul (cN ratR p) η) (ratR.mul (cN ratR p) η)) (ratR.add d d) := ratO.add_le_add _ _ _ _ hd hd
  have d0 : ratO.le ratR.zero d := ratO.le_trans _ _ _ hp.1 hd
  have l0 := lg_nn R R0 i i0 M
  exact RadMom.ab_le ratR ratO _ _ _ t (PlaqMove.mul_sq ratR ratO _ _ _ _ (ratO.mul_nonneg _ _ (c0 _) hp.1) (ratO.mul_nonneg _ _ l0 (nn_add ratR ratO _ _ d0 d0)) n2 (ExpProdTail.mul_le_l ratR ratO _ l0 dd))

theorem ga_nn (x : Q) (R0 : ratO.le ratR.zero R) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one) : ratO.le ratR.zero (ga R i M x) := pw_nn _ (GauWei.eb_01 R R0 i i0 hi x).1 _

include R0 i0 hi in
/-- a grid is a part of a covering grid -/
theorem ext (p : Nat) (hp : Pos ratR ratO (ratR.mul (cN ratR p) η)) (x : Q) (n : Nat) :
    ∃ y m, ratO.le y (ratR.neg R) ∧ ratO.le R (pt η y p m) ∧ ratO.le (Rs (ga R i M) η x p n) (Rs (ga R i M) η y p m) := by
  obtain ⟨a, ha⟩ := ar _ (ratR.add x R) hp
  obtain ⟨b, hb⟩ := ar _ (ratR.add R (ratR.neg x)) hp
  have e : pt η (ratR.add x (ratR.neg (ratR.mul (cN ratR a) (ratR.mul (cN ratR p) η)))) p a = x := by
    unfold pt
    generalize ratR.mul (cN ratR a) (ratR.mul (cN ratR p) η) = u
    lib_ring
  refine ⟨ratR.add x (ratR.neg (ratR.mul (cN ratR a) (ratR.mul (cN ratR p) η))), a + n + b, ?_, ?_, ?_⟩
  · refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ ha) ?_
    generalize ratR.mul (cN ratR a) (ratR.mul (cN ratR p) η) = u
    lib_ring
  · rw [Nat.add_assoc, GridOne.pt_ad, e]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hb) (ratO.mul_nonneg _ _ (c0 n) hp.1)) ?_
    unfold pt
    rw [SU2Char.cN_add]
    generalize ratR.mul (cN ratR p) η = u
    generalize cN ratR n = v
    generalize cN ratR b = s
    lib_ring
  · have t := BumpIn.sN_in (fun j => ga R i M (pt η (ratR.add x (ratR.neg (ratR.mul (cN ratR a) (ratR.mul (cN ratR p) η)))) p j)) (fun j => ga_nn R i M _ R0 i0 hi) a n b
    have s : sN ratR (fun j => ga R i M (pt η (ratR.add x (ratR.neg (ratR.mul (cN ratR a) (ratR.mul (cN ratR p) η)))) p (a + j))) n = sN ratR (fun j => ga R i M (pt η x p j)) n :=
      GridCon.sN_cg _ _ (fun j => congrArg (ga R i M) (by rw [GridOne.pt_ad, e])) n
    have t' : ratO.le (sN ratR (fun j => ga R i M (pt η (ratR.add x (ratR.neg (ratR.mul (cN ratR a) (ratR.mul (cN ratR p) η)))) p (a + j))) n) _ := t
    rw [s] at t'
    exact ExpProdTail.mul_le_l ratR ratO _ hp.1 t'

/-! ## the pivot q -/

variable (h : Q)

/-- the sum with the pivot q and the step h -/
def Sq (q x : Q) (n : Nat) : Q := sN ratR (fun k => gq i M q (ratR.add x (ratR.mul (cN ratR k) h))) n

theorem ptr (r x : Q) (p k : Nat) (hr : ratR.mul r h = ratR.mul (cN ratR p) η) : ratR.mul r (ratR.add x (ratR.mul (cN ratR k) h)) = pt η (ratR.mul r x) p k := by
  unfold pt
  rw [← hr]
  generalize cN ratR k = u
  lib_ring

include R0 i0 hi hη hK in
/-- **from above, for every shift** -/
theorem up (q r : Q) (hq : ratO.le (ratR.mul r r) q) (p : Nat) (hr : ratR.mul r h = ratR.mul (cN ratR p) η) (hp : Pos ratR ratO (ratR.mul (cN ratR p) η)) (hd : ratO.le (ratR.mul (cN ratR p) η) d) (x : Q) (n : Nat) :
    ratO.le (ratR.mul (ratR.mul (cN ratR p) η) (Sq i M h q x n)) (ratR.add (Gm R i M η K) (er R i M d)) := by
  have a : ratO.le (Sq i M h q x n) (sN ratR (fun k => ga R i M (pt η (ratR.mul r x) p k)) n) := GridCmp.sN_mo ratR ratO _ _ n (fun k _ => by
    show ratO.le (gq i M q (ratR.add x (ratR.mul (cN ratR k) h))) (ga R i M (pt η (ratR.mul r x) p k))
    rw [← ptr η h r x p k hr, ← gq_ga R R0 i i0 hi M]
    exact gq_mo i i0 M _ _ _ hq)
  obtain ⟨y, m, y1, y2, y3⟩ := ext R R0 i i0 hi M η p hp (ratR.mul r x) n
  have u := (uni R R0 i i0 hi M η hη d K hK p hp hd y m y1 y2).1
  have b : ratO.le (ratR.mul (ratR.mul (cN ratR p) η) (Sq i M h q x n)) (Rs (ga R i M) η (ratR.mul r x) p n) := ExpProdTail.mul_le_l ratR ratO _ hp.1 a
  refine ratO.le_trans _ _ _ b (ratO.le_trans _ _ _ y3 ?_)
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ u) ?_
  generalize Rs (ga R i M) η y p m = s
  generalize Gm R i M η K = g
  generalize er R i M d = e
  lib_ring

include R0 i0 hi hη hK in
/-- **from below, if the grid covers the support** -/
theorem lo (q r : Q) (hq : ratO.le q (ratR.mul r r)) (p : Nat) (hr : ratR.mul r h = ratR.mul (cN ratR p) η) (hp : Pos ratR ratO (ratR.mul (cN ratR p) η)) (hd : ratO.le (ratR.mul (cN ratR p) η) d) (x : Q) (n : Nat)
    (x1 : ratO.le (ratR.mul r x) (ratR.neg R)) (x2 : ratO.le R (ratR.mul r (ratR.add x (ratR.mul (cN ratR n) h)))) :
    ratO.le (ratR.add (Gm R i M η K) (ratR.neg (er R i M d))) (ratR.mul (ratR.mul (cN ratR p) η) (Sq i M h q x n)) := by
  have a : ratO.le (sN ratR (fun k => ga R i M (pt η (ratR.mul r x) p k)) n) (Sq i M h q x n) := GridCmp.sN_mo ratR ratO _ _ n (fun k _ => by
    show ratO.le (ga R i M (pt η (ratR.mul r x) p k)) (gq i M q (ratR.add x (ratR.mul (cN ratR k) h)))
    rw [← ptr η h r x p k hr, ← gq_ga R R0 i i0 hi M]
    exact gq_mo i i0 M _ _ _ hq)
  rw [ptr η h r x p n hr] at x2
  have u := (uni R R0 i i0 hi M η hη d K hK p hp hd _ n x1 x2).2
  have b : ratO.le (Rs (ga R i M) η (ratR.mul r x) p n) (ratR.mul (ratR.mul (cN ratR p) η) (Sq i M h q x n)) := ExpProdTail.mul_le_l ratR ratO _ hp.1 a
  refine ratO.le_trans _ _ _ ?_ b
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ u) ?_
  generalize Rs (ga R i M) η (ratR.mul r x) p n = s
  generalize Gm R i M η K = g
  generalize er R i M d = e
  lib_ring
end

end PivOne
#print axioms PivOne.pw_nn
#print axioms PivOne.pw_mo
#print axioms PivOne.ps_mo
#print axioms PivOne.gq_nn
#print axioms PivOne.gq_mo
#print axioms PivOne.gq_ga
#print axioms PivOne.ar
#print axioms PivOne.lg_nn
#print axioms PivOne.uni
#print axioms PivOne.ga_nn
#print axioms PivOne.ext
#print axioms PivOne.ptr
#print axioms PivOne.up
#print axioms PivOne.lo
