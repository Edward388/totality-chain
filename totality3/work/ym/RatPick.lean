/-
  ym/RatPick — T45, CL1-b3 (Band0, region of BandP, step 47m-15el): **the numbers of the grid of one link**.
  For N links take m ≥ 280 N, w = 48 m, s = 2 m + 2, c = 4 w², k = K² ≥ c³, h = 1/(K s), θ = 1/(2 w² m) and τ = c/k.
    pick     **every link has a grid sum of at most ρ times that of a link near 1, and ρ^N ≤ 2**; near 1 means coordinates of at most half of w/K
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RatPow

namespace RatPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open TwistGap (H4 qn)
open WedgeLoss (hf)
open LinkMass (hh1)
open BmpMean (hf0)
open LinkIntegral (pwR)
open SU2Char (cN)
open PeakSum (pt cn)
open PeakFn (ee)
open LinkSum (Sm M3 m3_0)
open LinkNear (mn an sb n2 n3 n6 n15 n30)
open LinkRat (Af Bf Rf Mid c4 c2)
open CellSum (cg)
open OneRat (cm)
open RatPow (o1 rho rho_0)
open GridIt (mm)

theorem cmo {a b : Nat} (h : a ≤ b) : ratO.le (cN ratR a) (cN ratR b) := SU2CharExp.cN_mono ratR ratO o1 a b h
theorem one_c {a : Nat} (h : 1 ≤ a) : ratO.le ratR.one (cN ratR a) := ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by
    show ratR.one = ratR.add ratR.one ratR.zero
    lib_ring)) (cmo h)

/-- the inverse of a positive number of the naturals -/
theorem inv (a : Nat) (h : 1 ≤ a) : ratR.mul (cN ratR a) (invQ (cN ratR a)) = ratR.one ∧ ratO.le ratR.zero (invQ (cN ratR a)) := by
  have p := HomPos.pos_ge _ (one_c h)
  have e := mul_invQ _ p.2
  exact ⟨e, LinkSum.inv_nn _ _ e p.1⟩

/-! ## the parts of the ratio -/

/-- B against A -/
theorem hB (m : Nat) (q : Q) (hq : ratR.mul (cN ratR m) q = ratR.one) (m1 : 1 ≤ m) :
    ratO.le (Bf (48 * m) (2 * m) q) (ratR.mul (Af (48 * m) (2 * m)) (ratR.add ratR.one (ratR.mul (cN ratR 5) q))) := by
  have u := sb (one_c m1)
  have c5 : cN ratR 5 = ratR.add ratR.one (cN ratR 4) := rfl
  have t2 : cN ratR 2 = ratR.add ratR.one ratR.one := by
    show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = _
    lib_ring
  unfold Bf Af
  rw [c2 (2 * m), cm 48 m, cm 2 m, c5, c4, t2]
  have g0 := cn 48
  generalize cN ratR 48 = g at g0 ⊢
  generalize cN ratR m = μ at hq u ⊢
  refine of_cert ratR ratO _ _ _ (mn g0 (an (an u u) (an u u))) ?_
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (ratR.mul g μ) (ratR.add μ μ)) (ratR.mul (ratR.mul (ratR.mul g (ratR.add μ μ)) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) ratR.one)) (ratR.mul μ q)))
    (ratR.neg (ratR.mul (ratR.add (ratR.add (ratR.mul g μ) (ratR.mul g (ratR.mul μ q))) g) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add μ μ))))) (by lib_ring) ?_
  rw [hq]
  lib_ring

/-- the cube -/
theorem hy (q : Q) (q0 : ratO.le ratR.zero q) (q5 : ratO.le (ratR.mul (cN ratR 5) q) ratR.one) :
    ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul (cN ratR 5) q)) (ratR.add ratR.one (ratR.mul (cN ratR 5) q))) (ratR.add ratR.one (ratR.mul (cN ratR 5) q))) (ratR.add ratR.one (ratR.mul (cN ratR 35) q)) := by
  have e : cN ratR 35 = ratR.mul (cN ratR 7) (cN ratR 5) := cm 7 5
  have c7 : cN ratR 7 = ratR.add (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (cN ratR 4) := by
    show ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (cN ratR 4))) = _
    generalize cN ratR 4 = x
    lib_ring
  have a0 := mn (cn 5) q0
  rw [e, ratR.mul_assoc (cN ratR 7), c7, c4]
  generalize ratR.mul (cN ratR 5) q = a at q5 a0 ⊢
  have d := sb q5
  have ad := mn a0 d
  refine of_cert ratR ratO _ _ _ (an (an (an ad ad) ad) (mn a0 (mn d (an o1 a0)))) ?_
  lib_ring

/-- the number of the M factor -/
def z7 (η τ : Q) : Q := ratR.add (ratR.mul (ratR.add (cN ratR 7) (cN ratR 7)) η) (ratR.mul n30 (ratR.mul τ τ))

theorem n30_0 : ratO.le ratR.zero n30 := by
  unfold n30 n15 n6 n3 n2
  exact an (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an o1 o1) o1))) (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an (an (an o1 o1) o1) (an (an o1 o1) o1)) (an (an o1 o1) o1)))

theorem hM (i d τ : Q) (e0 : ratO.le ratR.zero (ee i d)) (e1 : ratO.le (ee i d) ratR.one) (t1 : ratO.le (ratR.mul n30 (ratR.mul τ τ)) ratR.one) :
    ratO.le (M3 i d) (ratR.add ratR.one (z7 (ee i d) τ)) ∧ ratO.le (ratR.mul (M3 i d) (ratR.add ratR.one (ratR.mul n30 (ratR.mul τ τ)))) (ratR.add ratR.one (z7 (ee i d) τ)) := by
  have c7 : cN ratR 7 = ratR.add (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (cN ratR 4) := by
    show ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (cN ratR 4))) = _
    generalize cN ratR 4 = x
    lib_ring
  have t0 := mn n30_0 (SphPos.sq0 τ)
  unfold z7 M3
  rw [c7, c4]
  generalize ratR.mul n30 (ratR.mul τ τ) = t at t0 t1 ⊢
  generalize ee i d = a at e0 e1 ⊢
  have dd := sb e1
  have ad := mn e0 dd
  -- 1 + 7 a − (1 + a)³ ≥ 0
  have x1 := an (an (an ad ad) ad) (mn e0 (mn dd (an o1 e0)))
  have a7 := an (an (an e0 e0) (an e0 e0)) (an (an e0 e0) e0)
  constructor
  · refine of_cert ratR ratO _ _ _ (an (an x1 a7) t0) ?_
    lib_ring
  · refine of_cert ratR ratO _ _ _ (an (mn x1 (an o1 t0)) (mn a7 (sb t1))) ?_
    lib_ring

/-! ## the numbers -/

theorem n2c : cN ratR 2 = n2 := by
  show ratR.add ratR.one (ratR.add ratR.one ratR.zero) = ratR.add ratR.one ratR.one
  lib_ring
theorem n3c : cN ratR 3 = n3 := by
  show ratR.add ratR.one (cN ratR 2) = ratR.add n2 ratR.one
  rw [n2c]
  exact ratR.add_comm _ _
theorem n6c : cN ratR 6 = n6 := (SU2Char.cN_add ratR 3 3).trans (by rw [n3c]; rfl)
theorem n15c : cN ratR 15 = n15 := (SU2Char.cN_add ratR 6 9).trans (by
  rw [show cN ratR 9 = ratR.add (cN ratR 6) (cN ratR 3) from SU2Char.cN_add ratR 6 3, n6c, n3c]
  rfl)
theorem n30c : cN ratR 30 = n30 := (SU2Char.cN_add ratR 15 15).trans (by rw [n15c]; rfl)

theorem ge1 (a x : Q) (h : ratO.le ratR.one a) (x0 : ratO.le ratR.zero x) : ratO.le x (ratR.mul a x) := of_cert ratR ratO _ _ _ (mn (sb h) x0) (by lib_ring)
theorem hlf (a b : Q) (ha : ratO.le (ratR.add a a) ratR.one) (hb : ratO.le (ratR.add b b) ratR.one) : ratO.le (ratR.add a b) ratR.one := by
  refine of_cert ratR ratO _ _ _ (mn hf0 (an (sb ha) (sb hb))) ?_
  refine Eq.trans (b := ratR.mul (ratR.add hf hf) (ratR.add ratR.one (ratR.neg (ratR.add a b)))) (by rw [hh1, ratR.one_mul]) ?_
  generalize hf = z
  lib_ring

/-- the inequalities of the natural numbers, c = 4 w², w = 48 m -/
theorem nat (N m : Nat) (N1 : 1 ≤ N) (hm : 280 * N ≤ m) : 1 ≤ m ∧ 5 ≤ m ∧ 960 * N ≤ 4 * (48 * m * (48 * m)) ∧ 112 * N ≤ 4 * (48 * m * (48 * m)) ∧ 6 ≤ 4 * (48 * m * (48 * m)) ∧ 1 + 2 * (48 * m * (48 * m)) * m ≤ 4 * (48 * m * (48 * m)) * (4 * (48 * m * (48 * m))) := by
  have a : 280 ≤ m := Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 280) N1) hm
  have m1 : 1 ≤ m := Nat.le_trans (by decide) a
  have w1 : m ≤ 48 * m := Nat.le_trans (Nat.le_of_eq (Nat.one_mul m).symm) (Nat.mul_le_mul (by decide) (Nat.le_refl m))
  have w2 : 48 * m ≤ 48 * m * (48 * m) := Nat.le_trans (Nat.le_of_eq (Nat.mul_one (48 * m)).symm) (Nat.mul_le_mul (Nat.le_refl _) (Nat.le_trans m1 w1))
  generalize 48 * m * (48 * m) = x at w2 ⊢
  have mx := Nat.le_trans w1 w2
  have x1 := Nat.le_trans m1 mx
  have c0 : 4 * m ≤ 4 * x := Nat.mul_le_mul (Nat.le_refl 4) mx
  have e1 : 960 * N ≤ 4 * (280 * N) := Nat.le_trans (Nat.mul_le_mul (by decide : 960 ≤ 1120) (Nat.le_refl N)) (Nat.le_of_eq (by lib_nat))
  have x4 : x ≤ 4 * x := Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm) (Nat.mul_le_mul (by decide) (Nat.le_refl x))
  refine ⟨m1, Nat.le_trans (by decide) a, Nat.le_trans e1 (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 4) hm) c0), Nat.le_trans (Nat.mul_le_mul (by decide) (Nat.le_refl N)) (Nat.le_trans hm (Nat.le_trans mx x4)), Nat.le_trans (Nat.le_trans (by decide) a) (Nat.le_trans mx x4), ?_⟩
  -- 1 + 2 x m ≤ x x + 2 x x
  have b1 : 1 ≤ x * x := Nat.mul_le_mul x1 x1
  have b2 : 2 * x * m ≤ 2 * x * x := Nat.mul_le_mul (Nat.le_refl _) mx
  exact Nat.le_trans (Nat.add_le_add b1 b2) (Nat.le_trans (Nat.le_add_right _ (13 * (x * x))) (Nat.le_of_eq (by lib_nat)))

set_option maxRecDepth 100000 in
/-- the two parts of the number z -/
theorem parts (N c I k J τ : Q) (N0 : ratO.le ratR.zero N) (c0 : ratO.le ratR.zero c) (I0 : ratO.le ratR.zero I) (k0 : ratO.le ratR.zero k) (J0 : ratO.le ratR.zero J) (hJ : ratR.mul k J = ratR.one) (hτ : τ = ratR.mul c J)
    (h1 : ratO.le (ratR.mul (ratR.mul (cN ratR 960) N) (ratR.mul c c)) k) (h2 : ratO.le (ratR.mul (ratR.mul (cN ratR 112) N) (ratR.add ratR.one I)) k) (h3 : ratO.le (ratR.mul (ratR.mul c c) c) k) :
    ratO.le (ratR.mul (cN ratR 448) (ratR.mul N (ratR.mul k (ee I (ratR.mul τ (ratR.mul τ τ)))))) ratR.one ∧ ratO.le (ratR.mul (cN ratR 960) (ratR.mul N (ratR.mul k (ratR.mul τ τ)))) ratR.one := by
  subst hτ
  constructor
  · have e : cN ratR 448 = ratR.mul (cN ratR 112) (cN ratR 4) := cm 112 4
    have a0 := mn (mn (cn 112) N0) (an o1 I0)
    have s := mn (mn a0 J0) (mn (sb h3) J0)
    have t := mn (sb h2) J0
    refine of_cert ratR ratO _ _ _ (an s t) ?_
    have l : ratR.mul (cN ratR 448) (ratR.mul N (ratR.mul k (ee I (ratR.mul (ratR.mul c J) (ratR.mul (ratR.mul c J) (ratR.mul c J)))))) =
        ratR.mul (ratR.mul (cN ratR 4) (ratR.mul hf hf)) (ratR.mul (ratR.mul (ratR.mul (ratR.mul (cN ratR 112) N) (ratR.add ratR.one I)) (ratR.mul (ratR.mul (ratR.mul c c) c) (ratR.mul J J))) (ratR.mul k J)) := by
      rw [e]
      unfold ee
      generalize cN ratR 4 = f
      generalize cN ratR 112 = g
      generalize hf = z
      lib_ring
    have q4 : ratR.mul (cN ratR 4) (ratR.mul hf hf) = ratR.one := by
      rw [c4]
      refine Eq.trans ?_ (LinkPeak.q4 ratR.one)
      generalize hf = z
      lib_ring
    rw [l, q4, ratR.one_mul]
    generalize cN ratR 112 = g
    refine Eq.trans (b := ratR.add (ratR.mul k J) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.add ratR.one I)) (ratR.mul (ratR.mul (ratR.mul c c) c) (ratR.mul J J))) (ratR.mul k J)))) (by rw [hJ]) ?_
    refine Eq.trans (b := ratR.add (ratR.mul k J) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.add ratR.one I)) (ratR.mul (ratR.mul (ratR.mul c c) c) (ratR.mul J J))) ratR.one))) (by rw [hJ]) ?_
    have r : ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.add ratR.one I)) J) (ratR.mul (ratR.add k (ratR.neg (ratR.mul (ratR.mul c c) c))) J) =
        ratR.add (ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.add ratR.one I)) J) (ratR.mul k J)) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.add ratR.one I)) (ratR.mul (ratR.mul (ratR.mul c c) c) (ratR.mul J J))) ratR.one)) := by lib_ring
    rw [r, hJ]
    rw [show ratR.mul (ratR.add k (ratR.neg (ratR.mul (ratR.mul g N) (ratR.add ratR.one I)))) J = ratR.add (ratR.mul k J) (ratR.neg (ratR.mul (ratR.mul (ratR.mul g N) (ratR.add ratR.one I)) J)) by lib_ring, hJ]
    lib_ring
  · refine of_cert ratR ratO _ _ _ (mn (sb h1) J0) ?_
    generalize cN ratR 960 = g
    refine Eq.trans (b := ratR.add (ratR.mul k J) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.mul c c)) J) (ratR.mul k J)))) (by
      rw [show ratR.mul g (ratR.mul N (ratR.mul k (ratR.mul (ratR.mul c J) (ratR.mul c J)))) = ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.mul c c)) J) (ratR.mul k J) by lib_ring, hJ]) ?_
    refine Eq.trans (b := ratR.add (ratR.mul k J) (ratR.neg (ratR.mul (ratR.mul (ratR.mul (ratR.mul g N) (ratR.mul c c)) J) ratR.one))) (by rw [hJ]) ?_
    lib_ring

set_option maxRecDepth 100000 in
/-- the conditions on z, η and τ -/
theorem conds (N k η t : Q) (N1 : ratO.le ratR.one N) (k1 : ratO.le ratR.one k) (η0 : ratO.le ratR.zero η) (t0 : ratO.le ratR.zero t)
    (h1 : ratO.le (ratR.mul (cN ratR 448) (ratR.mul N (ratR.mul k η))) ratR.one) (h2 : ratO.le (ratR.mul (cN ratR 960) (ratR.mul N (ratR.mul k t))) ratR.one) :
    ratO.le η ratR.one ∧ ratO.le (ratR.mul n30 t) ratR.one ∧
      ratO.le (ratR.mul (cN ratR 8) (ratR.mul N (ratR.add (ratR.mul k (ratR.add (ratR.mul (ratR.add (cN ratR 7) (cN ratR 7)) η) (ratR.mul n30 t))) (ratR.mul k (ratR.add (ratR.mul (ratR.add (cN ratR 7) (cN ratR 7)) η) (ratR.mul n30 t)))))) ratR.one := by
  have k0 := ratO.le_trans _ _ _ o1 k1
  have N0 := ratO.le_trans _ _ _ o1 N1
  have e1 : cN ratR 448 = ratR.mul (ratR.mul (cN ratR 8) (cN ratR 4)) (ratR.add (cN ratR 7) (cN ratR 7)) := (cm 32 14).trans (by
    rw [show cN ratR 32 = ratR.mul (cN ratR 8) (cN ratR 4) from cm 8 4, show cN ratR 14 = ratR.add (cN ratR 7) (cN ratR 7) from SU2Char.cN_add ratR 7 7])
  have e2 : cN ratR 960 = ratR.mul (ratR.mul (cN ratR 8) (cN ratR 4)) n30 := (cm 32 30).trans (by
    rw [show cN ratR 32 = ratR.mul (cN ratR 8) (cN ratR 4) from cm 8 4, n30c])
  refine ⟨?_, ?_, ?_⟩
  · exact ratO.le_trans _ _ _ (ge1 k η k1 η0) (ratO.le_trans _ _ _ (ge1 N _ N1 (mn k0 η0)) (ratO.le_trans _ _ _ (ge1 _ _ (one_c (by decide : 1 ≤ 448)) (mn N0 (mn k0 η0))) h1))
  · have s0 := mn n30_0 t0
    refine ratO.le_trans _ _ _ (ge1 k _ k1 s0) (ratO.le_trans _ _ _ (ge1 N _ N1 (mn k0 s0)) (ratO.le_trans _ _ _ (ge1 (cN ratR 32) _ (one_c (by decide : 1 ≤ 32)) (mn N0 (mn k0 s0))) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h2)))
    rw [show cN ratR 960 = ratR.mul (cN ratR 32) n30 from (cm 32 30).trans (by rw [n30c])]
    generalize cN ratR 32 = a
    generalize n30 = b
    lib_ring
  · rw [e1, c4] at h1
    rw [e2, c4] at h2
    generalize ratR.add (cN ratR 7) (cN ratR 7) = f at h1 ⊢
    generalize n30 = b at h2 ⊢
    generalize cN ratR 8 = g at h1 h2 ⊢
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (hlf (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul f (ratR.mul N (ratR.mul k η)))) (ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (ratR.mul b (ratR.mul N (ratR.mul k t))))
      (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h1) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) h2))
    lib_ring

set_option maxRecDepth 100000 in
/-- the difference of the two values of κ -/
theorem dk (κ θ : Q) (θ0 : ratO.le ratR.zero θ) (κ0 : ratO.le ratR.zero κ) (hκ : ratR.mul κ (ratR.add ratR.one θ) = ratR.mul hf hf) : ratO.le (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.neg κ)) θ := by
  have q4 := LinkPeak.q4 ratR.one
  rw [← hκ] at q4 ⊢
  refine of_cert ratR ratO _ _ _ (mn θ0 (an (an κ0 κ0) (an (mn κ0 θ0) (an (mn κ0 θ0) (mn κ0 θ0))))) ?_
  refine Eq.trans (b := ratR.add (ratR.mul θ (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul κ (ratR.add ratR.one θ)) ratR.one))) (ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul κ (ratR.add ratR.one θ))) (ratR.neg κ)))) (by rw [q4, ratR.mul_comm θ ratR.one, ratR.one_mul]) ?_
  lib_ring

/-- a point of the grid -/
theorem ptb (a v : Q) (a0 : ratO.le ratR.zero a) (v0 : ratO.le ratR.zero v) (h : ratO.le a (ratR.add (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add v v))) :
    ratO.le (ratR.mul (ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) a) (ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) a)) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v))) := by
  have w := mn v0 v0
  refine of_cert ratR ratO _ _ _ (an (mn a0 (sb h)) (an (an (an w w) (an w w)) (an (an w w) w))) ?_
  lib_ring

/-- the coordinate x is near 1 -/
def Nx (v x : Q) : Prop := ratO.le (ratR.neg v) x ∧ ratO.le x v
theorem nx_s (v x : Q) (v0 : ratO.le ratR.zero v) (h : Nx v x) : ratO.le (ratR.mul x x) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v))) := by
  have w := mn v0 v0
  have w2 := an w w
  have w4 := an w2 w2
  refine of_cert ratR ratO _ _ _ (an (mn (sb h.1) (sb h.2)) (an (an w4 w4) (an w4 (an w2 w)))) ?_
  lib_ring
theorem nx_m (h v x : Q) (W : Nat) (hV : ratR.mul (cN ratR W) h = ratR.add v v) (k : Nx v x) : Mid h (ratR.neg (ratR.add (ratR.add v v) v)) x W := by
  constructor
  · show ratO.le (ratR.add (ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) (ratR.neg x)) (ratR.mul (cN ratR W) h)) ratR.zero
    rw [hV]
    refine of_cert ratR ratO _ _ _ (sb k.1) ?_
    lib_ring
  · show ratO.le ratR.zero (ratR.add (ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) (ratR.neg x)) (ratR.mul (cN ratR (W + W)) h))
    rw [SU2Char.cN_add, show ratR.mul (ratR.add (cN ratR W) (cN ratR W)) h = ratR.add (ratR.mul (cN ratR W) h) (ratR.mul (cN ratR W) h) by
      generalize cN ratR W = c
      lib_ring, hV]
    refine ratO.le_trans _ _ _ (sb k.2) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring

/-- a positive factor is removed -/
theorem canc (A i S X : Q) (hi : ratR.mul A i = ratR.one) (i0 : ratO.le ratR.zero i) (h : ratO.le (ratR.mul (ratR.mul (ratR.mul A A) A) S) (ratR.mul (ratR.mul (ratR.mul A A) A) X)) : ratO.le S X := by
  refine of_cert ratR ratO _ _ _ (mn (mn (mn i0 i0) i0) (sb h)) ?_
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (ratR.mul A i) (ratR.mul A i)) (ratR.mul A i)) (ratR.add X (ratR.neg S))) (by rw [hi, ratR.one_mul, ratR.one_mul, ratR.one_mul]) ?_
  lib_ring

theorem sm_0 (c : Nat → Nat → Nat → H4 Q) (hc : ∀ x y z, qn ratR (c x y z) = ratR.one) (G : Nat) (u : H4 Q) (hu : qn ratR u = ratR.one) (k : Nat) : ratO.le ratR.zero (Sm c G u k) :=
  LinkSum.sN_0 _ (fun _ => LinkSum.sN_0 _ (fun _ => LinkSum.sN_0 _ (fun _ => GapIterR.pw_nn _ (LinkSum.zf_n _ _ (hc _ _ _) hu) k) G) G) G

set_option maxHeartbeats 4000000 in
/-- **the numbers** -/
theorem pick (N m K : Nat) (N1 : 1 ≤ N) (hm : 280 * N ≤ m) (hK : 4 * (48 * m * (48 * m)) * (4 * (48 * m * (48 * m))) * (4 * (48 * m * (48 * m))) ≤ K * K) :
    ∃ (G : Nat) (h e v ρ : Q), 1 ≤ G ∧ (e = ratR.neg (ratR.add (ratR.add v v) v) ∧ ratR.add e (ratR.mul (cN ratR G) h) = ratR.add (ratR.add v v) v) ∧ ratO.le ratR.zero v ∧ ratR.mul (cN ratR K) (ratR.add v v) = cN ratR (48 * m) ∧ ratO.le ratR.zero ρ ∧ ratO.le (pwR ratR ρ N) (ratR.add ratR.one ratR.one) ∧
      (∀ x, x < G → ratO.le (ratR.mul (pt h e x) (pt h e x)) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v)))) ∧
      ∀ u u' : H4 Q, qn ratR u = ratR.one → qn ratR u' = ratR.one → ratO.le ratR.zero u'.w → Nx v u'.v.x → Nx v u'.v.y → Nx v u'.v.z →
        ratO.le (Sm (cg h e) G u (K * K)) (ratR.mul ρ (Sm (cg h e) G u' (K * K))) := by
  obtain ⟨m1, m5, a1, a2, a3, a4⟩ := nat N m N1 hm
  have w1 : 1 ≤ 48 * m := Nat.le_trans m1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul m).symm) (Nat.mul_le_mul (by decide) (Nat.le_refl m)))
  -- the natural numbers
  have c1 : 1 ≤ 4 * (48 * m * (48 * m)) := Nat.le_trans (by decide) a3
  have K1 : 1 ≤ K := by
    cases K with
    | zero => exact absurd (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul c1 c1) c1) hK) (Nat.not_succ_le_zero 0)
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  have b1 : 960 * N * (4 * (48 * m * (48 * m)) * (4 * (48 * m * (48 * m)))) ≤ K * K := Nat.le_trans (Nat.mul_le_mul a1 (Nat.le_refl _)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) hK)
  have b2 : 112 * N * (1 + 2 * (48 * m * (48 * m)) * m) ≤ K * K := Nat.le_trans (Nat.mul_le_mul a2 a4) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) hK)
  have b3 : 6 * (4 * (48 * m * (48 * m))) ≤ K * K := Nat.le_trans (Nat.mul_le_mul (Nat.le_trans a3 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul c1 (Nat.le_refl _)))) (Nat.le_refl _)) hK
  have I1 : 1 ≤ 2 * (48 * m * (48 * m)) * m := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 2) (Nat.mul_le_mul w1 w1)) m1
  have KK1 : 1 ≤ K * K := Nat.mul_le_mul K1 K1
  -- the inverses
  obtain ⟨hq, q0⟩ := inv m m1
  obtain ⟨hθ', θ0⟩ := inv (2 * (48 * m * (48 * m)) * m) I1
  obtain ⟨hk, k0⟩ := inv K K1
  obtain ⟨hs, s0⟩ := inv (2 * m + 2) (Nat.succ_le_succ (Nat.zero_le _))
  generalize invQ (cN ratR m) = q at hq q0
  generalize invQ (cN ratR (2 * (48 * m * (48 * m)) * m)) = θ at hθ' θ0
  generalize invQ (cN ratR K) = k at hk k0
  generalize invQ (cN ratR (2 * m + 2)) = s at hs s0
  have hθ : ratR.mul θ (cN ratR (2 * (48 * m * (48 * m)) * m)) = ratR.one := (ratR.mul_comm _ _).trans hθ'
  have h0 := mn k0 s0
  have hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR (2 * m + 2))) (ratR.mul k s) = ratR.one := by
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR K) k) (ratR.mul (cN ratR (2 * m + 2)) s)) ?_ (by rw [hk, hs, ratR.one_mul])
    generalize cN ratR K = x
    generalize cN ratR (2 * m + 2) = y
    lib_ring
  have hW : ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s) = ratR.mul (cN ratR (48 * m)) k := by
    rw [cm (48 * m) (2 * m + 2)]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR (48 * m)) k) (ratR.mul (cN ratR (2 * m + 2)) s)) ?_ (by rw [hs, ratR.mul_comm _ ratR.one, ratR.one_mul])
    generalize cN ratR (48 * m) = x
    generalize cN ratR (2 * m + 2) = y
    lib_ring
  have v0 : ratO.le ratR.zero (ratR.mul hf (ratR.mul (cN ratR (48 * m)) k)) := mn hf0 (mn (cn _) k0)
  have hv : ratR.add (ratR.mul hf (ratR.mul (cN ratR (48 * m)) k)) (ratR.mul hf (ratR.mul (cN ratR (48 * m)) k)) = ratR.mul (cN ratR (48 * m)) k := by
    refine Eq.trans (b := ratR.mul (ratR.add hf hf) (ratR.mul (cN ratR (48 * m)) k)) ?_ (by rw [hh1, ratR.one_mul])
    generalize ratR.mul (cN ratR (48 * m)) k = x
    generalize hf = z
    lib_ring
  have hKv : ratR.mul (cN ratR K) (ratR.add (ratR.mul hf (ratR.mul (cN ratR (48 * m)) k)) (ratR.mul hf (ratR.mul (cN ratR (48 * m)) k))) = cN ratR (48 * m) := by
    rw [hv]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR K) k) (cN ratR (48 * m))) ?_ (by rw [hk, ratR.one_mul])
    generalize cN ratR (48 * m) = x
    generalize cN ratR K = y
    lib_ring
  have hJ : ratR.mul (cN ratR (K * K)) (ratR.mul k k) = ratR.one := by
    rw [cm K K]
    refine Eq.trans (b := ratR.mul (ratR.mul (cN ratR K) k) (ratR.mul (cN ratR K) k)) ?_ (by rw [hk, ratR.one_mul])
    generalize cN ratR K = y
    lib_ring
  -- τ = 16 v² = c/k
  have hτc : ratR.mul (ratR.add (ratR.mul (cN ratR (48 * m)) k) (ratR.mul (cN ratR (48 * m)) k)) (ratR.add (ratR.mul (cN ratR (48 * m)) k) (ratR.mul (cN ratR (48 * m)) k)) = ratR.mul (cN ratR (4 * (48 * m * (48 * m)))) (ratR.mul k k) := by
    rw [cm 4 (48 * m * (48 * m)), cm (48 * m) (48 * m), c4]
    generalize cN ratR (48 * m) = x
    lib_ring
  have W0 := ratO.le_trans _ _ _ v0 (ratO.le_refl _)
  rw [← hv] at hW hτc
  generalize ratR.mul hf (ratR.mul (cN ratR (48 * m)) k) = v at v0 hv hKv hW hτc W0
  generalize hτ : ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v)) = τ at hτc
  have hx : ∀ x, x < 48 * m * (2 * m + 2) + 48 * m * (2 * m + 2) + 48 * m * (2 * m + 2) → ratO.le (ratR.mul (pt (ratR.mul k s) (ratR.neg (ratR.add (ratR.add v v) v)) x) (pt (ratR.mul k s) (ratR.neg (ratR.add (ratR.add v v) v)) x)) τ := fun x hx => by
    rw [← hτ]
    refine ptb (ratR.mul (cN ratR x) (ratR.mul k s)) v (mn (cn x) h0) v0 ?_
    have t := ExpProdTail.mul_le_l ratR ratO _ h0 (cmo (Nat.le_of_lt hx))
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (ratO.le_trans _ _ _ t (R2aAbs.leq ratR ratO _ _ ?_))
    rw [ratR.mul_comm, SU2Char.cN_add, SU2Char.cN_add]
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s)) (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s))) (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s))) ?_ (by rw [hW])
    generalize cN ratR (48 * m * (2 * m + 2)) = x
    lib_ring
  have τ0 : ratO.le ratR.zero τ := by
    rw [← hτ]
    exact SphPos.sq0 _
  -- θ and κ
  have I0 := cn (2 * (48 * m * (48 * m)) * m)
  have θ1 : ratO.le θ ratR.one := by
    rw [← hθ']
    exact ge1 _ θ (one_c I1) θ0
  have p1 := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ θ0 (by lib_ring) : ratO.le ratR.one (ratR.add ratR.one θ))
  have pe : ratR.mul (ratR.add ratR.one θ) (invQ (ratR.add ratR.one θ)) = ratR.one := mul_invQ _ p1.2
  have pi := LinkSum.inv_nn _ _ pe p1.1
  have κ0 := mn (mn hf0 hf0) pi
  have hκ : ratR.mul (ratR.mul (ratR.mul hf hf) (invQ (ratR.add ratR.one θ))) (ratR.add ratR.one θ) = ratR.mul hf hf := by
    refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one θ) (invQ (ratR.add ratR.one θ))) (ratR.mul hf hf)) ?_ (by rw [pe, ratR.one_mul])
    generalize invQ (ratR.add ratR.one θ) = x
    generalize hf = z
    lib_ring
  generalize ratR.mul (ratR.mul hf hf) (invQ (ratR.add ratR.one θ)) = κ at κ0 hκ
  -- q
  have q1 : ratO.le q ratR.one := by
    rw [← hq]
    exact ge1 _ q (one_c m1) q0
  have q5 : ratO.le (ratR.mul (cN ratR 5) q) ratR.one := by
    rw [← hq]
    exact of_cert ratR ratO _ _ _ (mn (sb (cmo m5)) q0) (by lib_ring)
  -- ε
  have T1 := OneRat.kk K (2 * m + 2) (ratR.mul k s) hh (48 * m)
  have hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.neg κ)) (ratR.mul (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s)) (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s))))) (K * K)) (ratR.add ratR.one q) := by
    have d := dk κ θ θ0 κ0 hκ
    have d0 := sb (LinkRat.kap κ θ θ0 θ1 κ0 hκ).2.1
    generalize ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.neg κ) = δ at d d0 ⊢
    have T0 := SphPos.sq0 (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s))
    generalize ratR.mul (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s)) (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s)) = T at T1 T0 ⊢
    have w0 := SphPos.sq0 (cN ratR (48 * m))
    have hq2 : ratR.add (ratR.mul (ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m))) θ) (ratR.mul (ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m))) θ) = q := by
      rw [cm (2 * (48 * m * (48 * m))) m, cm 2 (48 * m * (48 * m)), cm (48 * m) (48 * m), n2c] at hθ'
      unfold n2 at hθ'
      generalize ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m)) = x at hθ' ⊢
      generalize cN ratR m = μ at hθ' hq
      refine Eq.trans (b := ratR.mul (ratR.add (ratR.mul x θ) (ratR.mul x θ)) (ratR.mul μ q)) (by rw [hq, ratR.mul_comm _ ratR.one, ratR.one_mul]) (Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) x) μ) θ) q) (by lib_ring) (by rw [hθ', ratR.one_mul]))
    have b : ratO.le (ratR.add (ratR.mul (cN ratR (K * K)) (ratR.mul δ T)) (ratR.mul (cN ratR (K * K)) (ratR.mul δ T))) q := by
      rw [show ratR.mul (cN ratR (K * K)) (ratR.mul δ T) = ratR.mul δ (ratR.mul (cN ratR (K * K)) T) by
        generalize cN ratR (K * K) = y
        lib_ring, T1, ← hq2]
      have t := mn w0 (sb d)
      refine of_cert ratR ratO _ _ _ (an t t) ?_
      generalize ratR.mul (cN ratR (48 * m)) (cN ratR (48 * m)) = x
      lib_ring
    refine ratO.le_trans _ _ _ (RatPow.bern _ (mn d0 T0) (K * K) (ratO.le_trans _ _ _ b q1)) (of_cert ratR ratO _ _ _ (sb b) ?_)
    generalize ratR.mul (cN ratR (K * K)) (ratR.mul δ T) = y
    lib_ring
  -- z
  have r1 := cmo b1
  have r2 := cmo b2
  have r3 := cmo hK
  have r6 := cmo b3
  rw [cm (960 * N) (4 * (48 * m * (48 * m)) * (4 * (48 * m * (48 * m)))), cm 960 N, cm (4 * (48 * m * (48 * m))) (4 * (48 * m * (48 * m)))] at r1
  rw [cm (112 * N) (1 + 2 * (48 * m * (48 * m)) * m), cm 112 N, SU2Char.cN_add ratR 1, show cN ratR 1 = ratR.one by
    show ratR.add ratR.one ratR.zero = ratR.one
    lib_ring] at r2
  rw [cm (4 * (48 * m * (48 * m)) * (4 * (48 * m * (48 * m)))) (4 * (48 * m * (48 * m))), cm (4 * (48 * m * (48 * m))) (4 * (48 * m * (48 * m)))] at r3
  rw [cm 6 (4 * (48 * m * (48 * m))), n6c] at r6
  obtain ⟨z1, z2⟩ := parts (cN ratR N) (cN ratR (4 * (48 * m * (48 * m)))) (cN ratR (2 * (48 * m * (48 * m)) * m)) (cN ratR (K * K)) (ratR.mul k k) τ (cn N) (cn _) I0 (cn _) (mn k0 k0) hJ hτc r1 r2 r3
  have η0 : ratO.le ratR.zero (ee (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) := mn (an o1 I0) (mn PeakFn.qq (mn τ0 (mn τ0 τ0)))
  obtain ⟨y1, y2, y3⟩ := conds (cN ratR N) (cN ratR (K * K)) _ (ratR.mul τ τ) (one_c N1) (one_c KK1) η0 (mn τ0 τ0) z1 z2
  have t6 : ratO.le (ratR.mul n6 τ) ratR.one := by
    rw [hτc, ← hJ]
    exact of_cert ratR ratO _ _ _ (mn (sb r6) (mn k0 k0)) (by lib_ring)
  have z0 : ratO.le ratR.zero (z7 (ee (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) τ) := an (mn (an (cn 7) (cn 7)) η0) (mn n30_0 (mn τ0 τ0))
  obtain ⟨g1, g2⟩ := hM _ _ τ η0 y1 y2
  have y35 := mn (cn 35) q0
  have hN8 : ratO.le (ratR.mul (cN ratR 8) (ratR.mul (cN ratR N) (ratR.mul (cN ratR 35) q))) ratR.one := by
    have t := cmo hm
    rw [cm 280 N, show cN ratR 280 = ratR.mul (cN ratR 8) (cN ratR 35) from cm 8 35] at t
    rw [← hq]
    refine of_cert ratR ratO _ _ _ (mn (sb t) q0) ?_
    generalize cN ratR 8 = a
    generalize cN ratR 35 = b
    lib_ring
  have hcov : ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) (ratR.mul (cN ratR (48 * m * (2 * m + 2) + 48 * m * (2 * m + 2) + 48 * m * (2 * m + 2))) (ratR.mul k s)) = ratR.add (ratR.add v v) v := by
    rw [SU2Char.cN_add, SU2Char.cN_add]
    refine Eq.trans (b := ratR.add (ratR.neg (ratR.add (ratR.add v v) v)) (ratR.add (ratR.add (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s)) (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s))) (ratR.mul (cN ratR (48 * m * (2 * m + 2))) (ratR.mul k s)))) ?_ (by
      rw [hW]
      lib_ring)
    generalize cN ratR (48 * m * (2 * m + 2)) = x
    generalize ratR.mul k s = y
    lib_ring
  refine ⟨48 * m * (2 * m + 2) + 48 * m * (2 * m + 2) + 48 * m * (2 * m + 2), ratR.mul k s, ratR.neg (ratR.add (ratR.add v v) v), v, rho (ratR.mul (cN ratR 35) q) (z7 (ee (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) τ) (K * K),
    Nat.le_trans (Nat.mul_le_mul w1 (Nat.succ_le_succ (Nat.zero_le (2 * m + 1)))) (Nat.le_add_left _ _), ⟨rfl, hcov⟩, v0, hKv, rho_0 _ _ y35 z0 _, RatPow.pow2 _ _ y35 z0 (K * K) N N1 hN8 y3, fun x l => by
      rw [hτ]
      exact hx x l, ?_⟩
  intro u u' hu hu' w0 n1 n2' n3'
  have l := LinkRat.link K (2 * m) (48 * m) (ratR.mul k s) (ratR.neg (ratR.add (ratR.add v v) v)) θ (cN ratR (2 * (48 * m * (48 * m)) * m)) κ q _ τ h0 hh K1 w1 θ0 θ1 I0 hθ κ0 hκ q0
    (fun a ha => by
      have t := ExpProdTail.mul_le_l ratR ratO _ h0 (cmo (Nat.le_of_lt ha))
      rw [ratR.mul_comm _ (cN ratR a), ratR.mul_comm _ (cN ratR (48 * m * (2 * m + 2)))] at t
      exact mm _ _ _ _ (mn (cn a) h0) (mn (cn _) h0) t t) hε hx t6 u u' hu hu' w0
    (by rw [← hτ]; exact nx_s v _ v0 n1) (by rw [← hτ]; exact nx_s v _ v0 n2') (by rw [← hτ]; exact nx_s v _ v0 n3')
    (nx_m _ v _ _ hW n1) (nx_m _ v _ _ hW n2') (nx_m _ v _ _ hW n3')
  have A0 := LinkRat.af_0 (48 * m) (2 * m)
  have b := RatPow.le_rho (Af (48 * m) (2 * m)) (Bf (48 * m) (2 * m) q) (M3 (cN ratR (2 * (48 * m * (48 * m)) * m)) (ratR.mul τ (ratR.mul τ τ))) (ratR.add ratR.one (ratR.mul n30 (ratR.mul τ τ))) (ratR.mul (cN ratR 5) q) (ratR.mul (cN ratR 35) q) _ (K * K) A0 (LinkRat.bf_0 _ _ q q0)
    (m3_0 _ _ I0 (mn τ0 (mn τ0 τ0))) (an o1 (mn n30_0 (mn τ0 τ0))) (mn (cn 5) q0) z0 (hB m q hq m1) (hy q q0 q5) g1 g2
  have S0 := sm_0 (cg (ratR.mul k s) (ratR.neg (ratR.add (ratR.add v v) v))) (CellSum.c_un _ _) (48 * m * (2 * m + 2) + 48 * m * (2 * m + 2) + 48 * m * (2 * m + 2)) u' hu' (K * K)
  obtain ⟨ia, ia0⟩ := inv (48 * m * (2 * m)) (Nat.mul_le_mul w1 (Nat.mul_le_mul (by decide : 1 ≤ 2) m1))
  rw [cm (48 * m) (2 * m)] at ia ia0
  refine canc (Af (48 * m) (2 * m)) _ _ _ ia ia0 (ratO.le_trans _ _ _ l (of_cert ratR ratO _ _ _ (mn (sb b) S0) ?_))
  unfold Rf
  generalize Sm _ _ u' (K * K) = x
  generalize rho _ _ _ = y
  generalize Af (48 * m) (2 * m) = a
  lib_ring

end RatPick

#print axioms RatPick.cmo
#print axioms RatPick.one_c
#print axioms RatPick.inv
#print axioms RatPick.hB
#print axioms RatPick.hy
#print axioms RatPick.n30_0
#print axioms RatPick.hM
#print axioms RatPick.n2c
#print axioms RatPick.n3c
#print axioms RatPick.n6c
#print axioms RatPick.n15c
#print axioms RatPick.n30c
#print axioms RatPick.ge1
#print axioms RatPick.hlf
#print axioms RatPick.nat
#print axioms RatPick.parts
#print axioms RatPick.conds
#print axioms RatPick.dk
#print axioms RatPick.ptb
#print axioms RatPick.nx_s
#print axioms RatPick.nx_m
#print axioms RatPick.canc
#print axioms RatPick.sm_0
#print axioms RatPick.pick
