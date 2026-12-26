/-
  ym/SphPos — T45, CL1-b2, step 3: a polynomial in the four quaternion coordinates that is ≥ 0 at every RATIONAL UNIT quaternion has
  S³-moment ≥ 0.
    lip          a polynomial at a point close to y
    sqrt_near    for N, h > 0 a rational r > 0 with r² ≤ N ≤ r² + h r
    near         every rational point has, at distance ≤ h, a rational point whose length is rational and > 0
    homog        the even part of p, made homogeneous by powers of |x|²: same moment, same values at unit points
    sph_pos      **the theorem**
  Lean 4 core only, no axioms.
-/
import ym.HomPos
import ym.LinkSign
import ym.ActLog

namespace SphPos

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing RadMom HomPos
open Open.YangMillsC.HaarScale (V4)
open SU2Char (cN cN_add)

theorem pos_ne (x : Q) (h : ratO.le ratR.zero x) (h0 : x ≠ ratR.zero) : YMChain.Pos ratR ratO x := ⟨h, h0⟩

theorem inv_pos (x : Q) (h : YMChain.Pos ratR ratO x) : YMChain.Pos ratR ratO (invQ x) := ⟨PlaqW.inv_nn x h.1 h.2, fun e => by
  have i := mul_invQ x h.2
  rw [e] at i
  exact HaarGenS.one_ne (i.symm.trans (show ratR.mul x ratR.zero = ratR.zero from by lib_ring))⟩

/-- x² ≤ D², D ≥ 0 ⇒ |x| ≤ D -/
theorem sq_ab (x D : Q) (hD : ratO.le ratR.zero D) (h : ratO.le (ratR.mul x x) (ratR.mul D D)) : ab ratR ratO x D := by
  have key : ∀ y : Q, ratO.le (ratR.mul y y) (ratR.mul D D) → ratO.le y D := fun y hy => by
    cases ratO.le_total y D with
    | inl a => exact a
    | inr a =>
      have g := UVRec.to_sub ratR ratO _ _ a
      cases LibSqrtLip.decQ (ratR.add y (ratR.neg D)) ratR.zero with
      | isTrue e =>
        refine R2aAbs.leq ratR ratO _ _ ?_
        refine Eq.trans (b := ratR.add (ratR.add y (ratR.neg D)) D) (by lib_ring) ?_
        rw [e]
        lib_ring
      | isFalse e =>
        have p := pos_mul _ _ (pos_ne _ g e) (pos_ne _ g e)
        have t := UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ hy) (ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ hD hD) g)
        exact absurd (ratO.le_antisymm _ _ (UVRec.of_cert ratR ratO _ _ _ t (by lib_ring)) p.1) p.2
  refine ⟨key x h, key (ratR.neg x) ?_⟩
  rw [show ratR.mul (ratR.neg x) (ratR.neg x) = ratR.mul x x from by lib_ring]
  exact h

/-! ## values at close points -/

theorem ab_ex (x : Q) : ∃ B, ratO.le ratR.zero B ∧ ab ratR ratO x B := by
  obtain ⟨C, hC, h⟩ := ab_c ratR ratO x
  have o : ab ratR ratO ratR.one ratR.one := ⟨ratO.le_refl _, UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ one_nn one_nn) (by lib_ring)⟩
  have k := h _ _ o
  rw [show ratR.mul x ratR.one = x from by lib_ring, show ratR.mul C ratR.one = C from by lib_ring] at k
  exact ⟨C, hC, k⟩

/-- z is within h of y -/
def Nr (y z : Nat → Q) (h : Q) : Prop := ∀ v, ab ratR ratO (ratR.add (z v) (ratR.neg (y v))) h

theorem lip_mono (y : Nat → Q) : ∀ m : List Nat, ∃ C, ratO.le ratR.zero C ∧ ∀ z h, ratO.le ratR.zero h → ratO.le h ratR.one → Nr y z h →
    ab ratR ratO (ratR.add (evMono z m) (ratR.neg (evMono y m))) (ratR.mul C h)
  | [] => ⟨ratR.zero, ratO.le_refl _, fun z h _ _ _ => by
      show ab ratR ratO (ratR.add ratR.one (ratR.neg ratR.one)) (ratR.mul ratR.zero h)
      rw [show ratR.add ratR.one (ratR.neg ratR.one) = ratR.zero from by lib_ring, show ratR.mul ratR.zero h = ratR.zero from by lib_ring]
      exact ab_zero ratR ratO _ (ratO.le_refl _)⟩
  | v :: m => by
    obtain ⟨C, hC, i⟩ := lip_mono y m
    obtain ⟨B, hB, b⟩ := ab_ex (evMono y m)
    obtain ⟨D, hD, d⟩ := ab_c ratR ratO (y v)
    refine ⟨ratR.add (ratR.add B C) (ratR.mul D C), UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ hB hC) (ratO.mul_nonneg _ _ hD hC), fun z h h0 h1 hz => ?_⟩
    have k := i z h h0 h1 hz
    have mz : ab ratR ratO (evMono z m) (ratR.add B C) := by
      have s := ab_add ratR ratO _ _ _ _ b k
      rw [show ratR.add (evMono y m) (ratR.add (evMono z m) (ratR.neg (evMono y m))) = evMono z m from by lib_ring] at s
      exact ab_le ratR ratO _ _ _ s (UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hC (UVRec.to_sub ratR ratO _ _ h1)) (by lib_ring))
    have s := ab_add ratR ratO _ _ _ _ (ab_mul2 _ _ _ _ mz (hz v)) (d _ _ k)
    show ab ratR ratO (ratR.add (ratR.mul (z v) (evMono z m)) (ratR.neg (ratR.mul (y v) (evMono y m)))) _
    rw [show ratR.add (ratR.mul (z v) (evMono z m)) (ratR.neg (ratR.mul (y v) (evMono y m))) =
      ratR.add (ratR.mul (evMono z m) (ratR.add (z v) (ratR.neg (y v)))) (ratR.mul (y v) (ratR.add (evMono z m) (ratR.neg (evMono y m)))) from by lib_ring,
      show ratR.mul (ratR.add (ratR.add B C) (ratR.mul D C)) h = ratR.add (ratR.mul (ratR.add B C) h) (ratR.mul D (ratR.mul C h)) from by lib_ring]
    exact s

theorem lip (y : Nat → Q) : ∀ F : MP, ∃ C, ratO.le ratR.zero C ∧ ∀ z h, ratO.le ratR.zero h → ratO.le h ratR.one → Nr y z h →
    ab ratR ratO (ratR.add (evP z F) (ratR.neg (evP y F))) (ratR.mul C h)
  | [] => ⟨ratR.zero, ratO.le_refl _, fun z h _ _ _ => by
      show ab ratR ratO (ratR.add ratR.zero (ratR.neg ratR.zero)) (ratR.mul ratR.zero h)
      rw [show ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.zero from by lib_ring, show ratR.mul ratR.zero h = ratR.zero from by lib_ring]
      exact ab_zero ratR ratO _ (ratO.le_refl _)⟩
  | (c, m) :: r => by
    obtain ⟨C, hC, i⟩ := lip y r
    obtain ⟨B, hB, b⟩ := lip_mono y m
    obtain ⟨D, hD, d⟩ := ab_c ratR ratO c
    refine ⟨ratR.add (ratR.mul D B) C, UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hD hB) hC, fun z h h0 h1 hz => ?_⟩
    have s := ab_add ratR ratO _ _ _ _ (d _ _ (b z h h0 h1 hz)) (i z h h0 h1 hz)
    show ab ratR ratO (ratR.add (ratR.add (ratR.mul c (evMono z m)) (evP z r)) (ratR.neg (ratR.add (ratR.mul c (evMono y m)) (evP y r)))) _
    rw [show ratR.add (ratR.add (ratR.mul c (evMono z m)) (evP z r)) (ratR.neg (ratR.add (ratR.mul c (evMono y m)) (evP y r))) =
      ratR.add (ratR.mul c (ratR.add (evMono z m) (ratR.neg (evMono y m)))) (ratR.add (evP z r) (ratR.neg (evP y r))) from by lib_ring,
      show ratR.mul (ratR.add (ratR.mul D B) C) h = ratR.add (ratR.mul D (ratR.mul B h)) (ratR.mul C h) from by lib_ring]
    exact s

/-- a number above −C h for all small h is ≥ 0 -/
theorem small (x C : Q) (hC : ratO.le ratR.zero C) (h : ∀ e, YMChain.Pos ratR ratO e → ratO.le e ratR.one → ratO.le (ratR.neg (ratR.mul C e)) x) : ratO.le ratR.zero x := by
  cases ratO.le_total ratR.zero x with
  | inl a => exact a
  | inr a =>
    have a' : ratO.le ratR.zero (ratR.neg x) := ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ a) (R2aAbs.leq ratR ratO _ _ (by lib_ring))
    cases LibSqrtLip.decQ (ratR.neg x) ratR.zero with
    | isTrue e =>
      refine R2aAbs.leq ratR ratO _ _ ?_
      refine Eq.trans (b := ratR.neg (ratR.neg x)) ?_ (by lib_ring)
      rw [e]
      lib_ring
    | isFalse e =>
      have d := pos_ne _ a' e
      generalize hd : ratR.neg x = y at d a'
      have E : YMChain.Pos ratR ratO (ratR.add (ratR.add C ratR.one) y) := pos_ge' C y hC a'
      have I := inv_pos _ E
      have i := mul_invQ _ E.2
      have k := h (ratR.mul y (invQ (ratR.add (ratR.add C ratR.one) y))) (pos_mul _ _ d I) (by
        refine UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ hC one_nn) I.1) ?_
        refine Eq.trans (congrArg (fun q => ratR.add q (ratR.neg (ratR.mul y (invQ (ratR.add (ratR.add C ratR.one) y))))) i.symm) ?_
        show ratR.add (ratR.mul (ratR.add (ratR.add C ratR.one) y) (invQ (ratR.add (ratR.add C ratR.one) y))) _ = _
        generalize invQ (ratR.add (ratR.add C ratR.one) y) = q
        lib_ring)
      have xe : x = ratR.neg y := by
        rw [← hd]
        lib_ring
      rw [xe] at k ⊢
      have k' := ratO.mul_nonneg _ _ E.1 (UVRec.to_sub ratR ratO _ _ k)
      have p := pos_mul _ _ d (pos_ge _ (UVRec.of_cert ratR ratO ratR.one (ratR.add ratR.one y) y a' (by lib_ring)))
      refine absurd (ratO.le_antisymm _ _ (UVRec.of_cert ratR ratO _ _ _ k' ?_) p.1) p.2
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul C y) (ratR.mul (ratR.add (ratR.add C ratR.one) y) (invQ (ratR.add (ratR.add C ratR.one) y)))) (ratR.neg (ratR.mul (ratR.add (ratR.add C ratR.one) y) y))) ?_ ?_
      · rw [show ratR.mul (ratR.add (ratR.add C ratR.one) y) (invQ (ratR.add (ratR.add C ratR.one) y)) = ratR.one from i]
        lib_ring
      · generalize invQ (ratR.add (ratR.add C ratR.one) y) = q
        lib_ring
where
  pos_ge' (C y : Q) (hC : ratO.le ratR.zero C) (a' : ratO.le ratR.zero y) : YMChain.Pos ratR ratO (ratR.add (ratR.add C ratR.one) y) :=
    pos_ge _ (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ hC a') (by lib_ring))

/-! ## rational lengths -/

/-- the square of k i lies below N, that of (k+1) i above -/
theorem fl (N i : Q) (hi : ratO.le (ratR.mul i i) N) (i0 : ratO.le ratR.zero i) : ∀ m : Nat,
    ratO.le N (ratR.mul (ratR.mul (cN ratR (m + 1)) i) (ratR.mul (cN ratR (m + 1)) i)) →
    ∃ k : Nat, ratO.le (ratR.mul (ratR.mul (cN ratR (k + 1)) i) (ratR.mul (cN ratR (k + 1)) i)) N ∧
      ratO.le N (ratR.mul (ratR.mul (cN ratR (k + 2)) i) (ratR.mul (cN ratR (k + 2)) i))
  | 0, h => ⟨0, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul (ratR.mul (ratR.add ratR.one ratR.zero) i) (ratR.mul (ratR.add ratR.one ratR.zero) i) = ratR.mul i i
      lib_ring)) hi, ratO.le_trans _ _ _ h (by
      have s := ratO.mul_nonneg _ _ i0 i0
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ s (UVRec.nn_add ratR ratO _ _ s s)) ?_
      show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) i) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) i))
        (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one ratR.zero) i) (ratR.mul (ratR.add ratR.one ratR.zero) i))) = _
      lib_ring)⟩
  | m + 1, h => by
    cases ratO.le_total (ratR.mul (ratR.mul (cN ratR (m + 1)) i) (ratR.mul (cN ratR (m + 1)) i)) N with
    | inl a => exact ⟨m, a, h⟩
    | inr a => exact fl N i hi i0 m a

theorem qmin (a b : Q) (ha : YMChain.Pos ratR ratO a) (hb : YMChain.Pos ratR ratO b) : ∃ c, YMChain.Pos ratR ratO c ∧ ratO.le c a ∧ ratO.le c b := by
  cases ratO.le_total a b with
  | inl h => exact ⟨a, ha, ratO.le_refl _, h⟩
  | inr h => exact ⟨b, hb, h, ratO.le_refl _⟩

/-- **an approximate rational square root** -/
theorem sqrt_near (N h : Q) (hN : YMChain.Pos ratR ratO N) (hh : YMChain.Pos ratR ratO h) :
    ∃ r, YMChain.Pos ratR ratO r ∧ ratO.le (ratR.mul r r) N ∧ ratO.le (ratR.add N (ratR.neg (ratR.mul r r))) (ratR.mul h r) := by
  have t3 := ActLog.cN_pos 3 (Nat.succ_pos 2)
  obtain ⟨c, hc, c1, c2⟩ := qmin N _ hN (pos_mul _ _ hh (inv_pos _ t3))
  obtain ⟨i, hi, i1, i2⟩ := qmin c ratR.one hc (pos_ge _ (ratO.le_refl _))
  have i3 : ratO.le (ratR.mul (cN ratR 3) i) h := by
    have s := ratO.mul_nonneg _ _ t3.1 (UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ i1 c2))
    refine UVRec.of_cert ratR ratO _ _ _ s ?_
    have e := mul_invQ _ t3.2
    refine Eq.trans (b := ratR.add (ratR.mul h (ratR.mul (cN ratR 3) (invQ (cN ratR 3)))) (ratR.neg (ratR.mul (cN ratR 3) i))) ?_ ?_
    · rw [show ratR.mul (cN ratR 3) (invQ (cN ratR 3)) = ratR.one from e]
      lib_ring
    · generalize invQ (cN ratR 3) = q
      generalize cN ratR 3 = t
      lib_ring
  have ii : ratO.le (ratR.mul i i) N := ratO.le_trans _ _ _ (UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hi.1 (UVRec.to_sub ratR ratO _ _ i2)) (by
      show ratR.add i (ratR.neg (ratR.mul i i)) = _
      lib_ring)) (ratO.le_trans _ _ _ i1 c1)
  have sq := pos_mul _ _ hi hi
  obtain ⟨n, hn⟩ := UpperRat.harchQ (ratR.mul i i) N sq.1 sq.2
  have top : ratO.le N (ratR.mul (ratR.mul (cN ratR (n + 1)) i) (ratR.mul (cN ratR (n + 1)) i)) := by
    cases ratO.le_total (ratR.mul (cN ratR n) (ratR.mul i i)) N with
    | inl a => exact absurd a hn
    | inr a =>
      refine ratO.le_trans _ _ _ a ?_
      have n0 := B2Box.cN_nn ratR ratO one_nn n
      have s1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ n0 n0) sq.1
      have s2 := ratO.mul_nonneg _ _ (UVRec.nn_add ratR ratO _ _ n0 one_nn) sq.1
      refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ s1 s2) ?_
      show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR n)) i) (ratR.mul (ratR.add ratR.one (cN ratR n)) i)) _ = _
      lib_ring
  obtain ⟨k, k1, k2⟩ := fl N i ii hi.1 n top
  have kp := pos_ge _ (cN1 k)
  refine ⟨ratR.mul (cN ratR (k + 1)) i, pos_mul _ _ kp hi, k1, ?_⟩
  have k0 := B2Box.cN_nn ratR ratO one_nn k
  have u1 := ratO.mul_nonneg _ _ k0 sq.1
  have u2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ kp.1 hi.1) (UVRec.to_sub ratR ratO _ _ i3)
  refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ k2) u1) u2) ?_
  show ratR.add (ratR.mul h (ratR.mul (ratR.add ratR.one (cN ratR k)) i)) (ratR.neg (ratR.add N (ratR.neg (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR k)) i) (ratR.mul (ratR.add ratR.one (cN ratR k)) i))))) =
    ratR.add (ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (cN ratR k))) i) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (cN ratR k))) i)) (ratR.neg N)) (ratR.mul (cN ratR k) (ratR.mul i i)))
      (ratR.mul (ratR.mul (ratR.add ratR.one (cN ratR k)) i) (ratR.add h (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) i))))
  generalize cN ratR k = x
  lib_ring

/-- the square length of the first four coordinates -/
def n4 (y : Nat → Q) : Q := ratR.add (ratR.add (ratR.mul (y 0) (y 0)) (ratR.mul (y 1) (y 1))) (ratR.add (ratR.mul (y 2) (y 2)) (ratR.mul (y 3) (y 3)))

theorem sq0 (x : Q) : ratO.le ratR.zero (ratR.mul x x) := QuatUnit.sq_nn ratR ratO x

/-- **every point has a close point of rational length** -/
theorem near (a b c d h : Q) (hh : YMChain.Pos ratR ratO h) : ∃ (z : Nat → Q) (r : Q), YMChain.Pos ratR ratO r ∧ n4 z = ratR.mul r r ∧ Nr (pt4 a b c d) z h := by
  have nn : ratO.le ratR.zero (n4 (pt4 a b c d)) := UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (sq0 a) (sq0 b)) (UVRec.nn_add ratR ratO _ _ (sq0 c) (sq0 d))
  cases LibSqrtLip.decQ (n4 (pt4 a b c d)) ratR.zero with
  | isTrue e =>
    have z1 : ∀ x : Q, ratO.le (ratR.mul x x) (n4 (pt4 a b c d)) → x = ratR.zero := fun x hx => by
      rw [e] at hx
      have q := sq_ab x ratR.zero (ratO.le_refl _) (ratO.le_trans _ _ _ hx (R2aAbs.leq ratR ratO _ _ (by lib_ring)))
      exact ratO.le_antisymm _ _ q.1 (UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ q.2) (by lib_ring))
    have ea := z1 a (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (sq0 b) (UVRec.nn_add ratR ratO _ _ (sq0 c) (sq0 d))) (by
      show ratR.add (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul c c) (ratR.mul d d))) _ = _
      lib_ring))
    have eb := z1 b (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (sq0 a) (UVRec.nn_add ratR ratO _ _ (sq0 c) (sq0 d))) (by
      show ratR.add (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul c c) (ratR.mul d d))) _ = _
      lib_ring))
    have ec := z1 c (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (sq0 b) (UVRec.nn_add ratR ratO _ _ (sq0 a) (sq0 d))) (by
      show ratR.add (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul c c) (ratR.mul d d))) _ = _
      lib_ring))
    have ed := z1 d (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (sq0 b) (UVRec.nn_add ratR ratO _ _ (sq0 c) (sq0 a))) (by
      show ratR.add (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul c c) (ratR.mul d d))) _ = _
      lib_ring))
    have z0 : ab ratR ratO (ratR.add ratR.zero (ratR.neg ratR.zero)) h := by
      rw [show ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.zero from by lib_ring]
      exact ab_zero ratR ratO _ hh.1
    refine ⟨pt4 h ratR.zero ratR.zero ratR.zero, h, hh, ?_, ?_⟩
    · show ratR.add (ratR.add (ratR.mul h h) (ratR.mul ratR.zero ratR.zero)) (ratR.add (ratR.mul ratR.zero ratR.zero) (ratR.mul ratR.zero ratR.zero)) = _
      lib_ring
    · rw [ea, eb, ec, ed]
      intro v
      match v with
      | 0 =>
        show ab ratR ratO (ratR.add h (ratR.neg ratR.zero)) h
        rw [show ratR.add h (ratR.neg ratR.zero) = h from by lib_ring]
        exact ⟨ratO.le_refl _, UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ hh.1 hh.1) (by lib_ring)⟩
      | 1 => exact z0
      | 2 => exact z0
      | _ + 3 => exact z0
  | isFalse e =>
    obtain ⟨r, hr, r1, r2⟩ := sqrt_near _ h (pos_ne _ nn e) hh
    -- the pole E = (g, 0, 0, 0) with g = ± r on the side away from y
    have pole : ∃ g : Q, ratR.mul g g = ratR.mul r r ∧ ratO.le (ratR.mul g a) ratR.zero := by
      cases ratO.le_total ratR.zero a with
      | inl p => exact ⟨ratR.neg r, by lib_ring, UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hr.1 p) (by lib_ring)⟩
      | inr p => exact ⟨r, rfl, UVRec.of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hr.1 (UVRec.to_sub ratR ratO _ _ p)) (by lib_ring)⟩
    obtain ⟨g, g2, ga⟩ := pole
    have ga' := UVRec.to_sub ratR ratO _ _ ga
    have rr := pos_mul _ _ hr hr
    have ex : ∃ D, D = ratR.add (ratR.add (ratR.mul (ratR.add a (ratR.neg g)) (ratR.add a (ratR.neg g))) (ratR.mul b b)) (ratR.add (ratR.mul c c) (ratR.mul d d)) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ := ex
    have eN : n4 (pt4 a b c d) = ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.add (ratR.mul c c) (ratR.mul d d)) := rfl
    have D1 : D = ratR.add (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.add (ratR.mul g a) (ratR.mul g a)))) (ratR.mul r r) := by
      rw [hD, eN, ← g2]
      lib_ring
    have Dr : ratO.le (ratR.mul r r) D := UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ nn (UVRec.nn_add ratR ratO _ _ ga' ga')) (by
      rw [D1]
      lib_ring)
    have Dp : YMChain.Pos ratR ratO D := ⟨ratO.le_trans _ _ _ rr.1 Dr, fun e => rr.2 (ratO.le_antisymm _ _ (by
      rw [e] at Dr
      exact Dr) rr.1)⟩
    have q := inv_pos D Dp
    have qe : ratR.mul D (invQ D) = ratR.one := mul_invQ D Dp.2
    generalize invQ D = w at q qe
    have s0 := UVRec.to_sub ratR ratO _ _ r1
    -- the size of one coordinate
    have co : ∀ x : Q, ratO.le (ratR.mul x x) D → ab ratR ratO (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) x) w)) h := fun x hx => by
      have rx : ab ratR ratO (ratR.mul r x) D := sq_ab _ _ Dp.1 (UVRec.of_cert ratR ratO _ _ _
        (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ rr.1 (UVRec.to_sub ratR ratO _ _ hx)) (ratO.mul_nonneg _ _ Dp.1 (UVRec.to_sub ratR ratO _ _ Dr))) (by lib_ring))
      have rx' : ab ratR ratO (ratR.neg x) (ratR.mul D (invQ r)) := by
        have i := mul_invQ r hr.2
        have t := ab_mul ratR ratO (invQ r) _ _ (inv_pos r hr).1 rx
        have e1 : ratR.mul (invQ r) (ratR.mul r x) = x := by
          refine Eq.trans (b := ratR.mul (ratR.mul r (invQ r)) x) (by lib_ring) ?_
          rw [show ratR.mul r (invQ r) = ratR.one from i]
          lib_ring
        rw [e1] at t
        exact ⟨ratO.le_trans _ _ _ t.2 (R2aAbs.leq ratR ratO _ _ (by lib_ring)), by
          rw [show ratR.neg (ratR.neg x) = x from by lib_ring]
          exact ratO.le_trans _ _ _ t.1 (R2aAbs.leq ratR ratO _ _ (by lib_ring))⟩
      have t := ab_mul ratR ratO _ _ _ (ratO.mul_nonneg _ _ s0 q.1) rx'
      rw [show ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) x) w) =
        ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) w) (ratR.neg x) from by lib_ring]
      refine ab_le ratR ratO _ _ _ t ?_
      have i := mul_invQ r hr.2
      have u := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ r2) (inv_pos r hr).1
      refine UVRec.of_cert ratR ratO _ _ _ u ?_
      refine Eq.trans (b := ratR.add h (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) (ratR.mul D w)) (invQ r)))) (by lib_ring) ?_
      rw [qe]
      refine Eq.trans (b := ratR.add (ratR.mul h (ratR.mul r (invQ r))) (ratR.neg (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) (invQ r)))) ?_ ?_
      · rw [show ratR.mul r (invQ r) = ratR.one from i]
        lib_ring
      · lib_ring
    have S : ∀ x y : Q, ratR.add (ratR.add y (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) x) w))) (ratR.neg y) =
        ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) x) w) := fun x y => by lib_ring
    let Z : Q → Q → Q := fun y x => ratR.add y (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) x) w))
    have b1 := sq0 (ratR.add a (ratR.neg g))
    have b2 := sq0 b
    have b3 := sq0 c
    have b4 := sq0 d
    refine ⟨pt4 (Z a (ratR.add a (ratR.neg g))) (Z b b) (Z c c) (Z d d), r, hr, ?_, fun v => ?_⟩
    · show ratR.add (ratR.add (ratR.mul (Z a (ratR.add a (ratR.neg g))) (Z a (ratR.add a (ratR.neg g)))) (ratR.mul (Z b b) (Z b b))) (ratR.add (ratR.mul (Z c c) (Z c c)) (ratR.mul (Z d d) (Z d d))) = _
      have T : ratR.add (ratR.add (ratR.mul (Z a (ratR.add a (ratR.neg g))) (Z a (ratR.add a (ratR.neg g)))) (ratR.mul (Z b b) (Z b b))) (ratR.add (ratR.mul (Z c c) (Z c c)) (ratR.mul (Z d d) (Z d d))) =
          ratR.add (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) w) (ratR.add (ratR.add (n4 (pt4 a b c d)) (n4 (pt4 a b c d))) (ratR.neg (ratR.add (ratR.mul g a) (ratR.mul g a)))))))
            (ratR.mul (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r)))) w) (ratR.mul D w)) := by
        show ratR.add (ratR.add (ratR.mul (ratR.add a (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) (ratR.add a (ratR.neg g))) w))) (ratR.add a (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) (ratR.add a (ratR.neg g))) w))))
          (ratR.mul (ratR.add b (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) b) w))) (ratR.add b (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) b) w)))))
          (ratR.add (ratR.mul (ratR.add c (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) c) w))) (ratR.add c (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) c) w))))
          (ratR.mul (ratR.add d (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) d) w))) (ratR.add d (ratR.neg (ratR.mul (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) d) w))))) = _
        rw [hD]
        generalize ratR.mul r r = R
        rw [eN]
        lib_ring
      rw [T, qe]
      have T2 : ratR.add (ratR.add (n4 (pt4 a b c d)) (n4 (pt4 a b c d))) (ratR.neg (ratR.add (ratR.mul g a) (ratR.mul g a))) =
          ratR.add D (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) := by
        rw [D1]
        lib_ring
      rw [T2]
      refine Eq.trans (b := ratR.add (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul (ratR.add (n4 (pt4 a b c d)) (ratR.neg (ratR.mul r r))) (ratR.mul D w)))) ratR.zero) (by lib_ring) ?_
      rw [qe]
      lib_ring
    · match v with
      | 0 =>
        show ab ratR ratO (ratR.add (Z a (ratR.add a (ratR.neg g))) (ratR.neg a)) h
        rw [show ratR.add (Z a (ratR.add a (ratR.neg g))) (ratR.neg a) = _ from S _ _]
        exact co _ (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ b2 (UVRec.nn_add ratR ratO _ _ b3 b4)) (by
          rw [hD]
          lib_ring))
      | 1 =>
        show ab ratR ratO (ratR.add (Z b b) (ratR.neg b)) h
        rw [show ratR.add (Z b b) (ratR.neg b) = _ from S _ _]
        exact co _ (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ b1 (UVRec.nn_add ratR ratO _ _ b3 b4)) (by
          rw [hD]
          lib_ring))
      | 2 =>
        show ab ratR ratO (ratR.add (Z c c) (ratR.neg c)) h
        rw [show ratR.add (Z c c) (ratR.neg c) = _ from S _ _]
        exact co _ (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ b1 (UVRec.nn_add ratR ratO _ _ b2 b4)) (by
          rw [hD]
          lib_ring))
      | _ + 3 =>
        show ab ratR ratO (ratR.add (Z d d) (ratR.neg d)) h
        rw [show ratR.add (Z d d) (ratR.neg d) = _ from S _ _]
        exact co _ (UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ b1 (UVRec.nn_add ratR ratO _ _ b2 b3)) (by
          rw [hD]
          lib_ring))

/-! ## homogenisation -/

/-- |x|² as a polynomial -/
def nP : MP := [(oneQ, [0, 0]), (oneQ, [1, 1]), (oneQ, [2, 2]), (oneQ, [3, 3])]

theorem ev_nP (ρ : Nat → Q) : evP ρ nP = n4 ρ := by
  show ratR.add (ratR.mul ratR.one (ratR.mul (ρ 0) (ratR.mul (ρ 0) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (ρ 1) (ratR.mul (ρ 1) ratR.one)))
    (ratR.add (ratR.mul ratR.one (ratR.mul (ρ 2) (ratR.mul (ρ 2) ratR.one))) (ratR.add (ratR.mul ratR.one (ratR.mul (ρ 3) (ratR.mul (ρ 3) ratR.one))) ratR.zero))) = _
  unfold n4
  lib_ring

open Open.YangMillsC.SuppSU2 in
/-- **|x|² does not change the moment** -/
theorem momP_nP (q : MP) : momP (mpMul nP q) = momP q := by
  rw [momP_eq, momP_eq, momL_mul]
  have g : ∀ (r : MP) (u : W4), mulF u nP r = momL u r := fun r => by
    induction r with
    | nil => exact fun u => mulF_nil u nP
    | cons t r ih =>
      intro u
      obtain ⟨c, m⟩ := t
      have a : mulF u nP ((c, m) :: r) = addQ (mulF u nP [(c, m)]) (mulF u nP r) := mulF_app_r u [(c, m)] r nP
      rw [a, ih u]
      show addQ _ (momL u r) = addQ (mulQ c (M (sh u m))) (momL u r)
      refine congrArg (fun x => addQ x (momL u r)) ?_
      have k := Open.YangMillsC.MomRec.mom_rec (sh u m).a (sh u m).b (sh u m).c (sh u m).d
      have s : ∀ m' : List Nat, M (sh (sh u m') m) = M (sh (sh u m) m') := fun m' => by
        unfold sh M
        dsimp only
        rw [Nat.add_right_comm, Nat.add_right_comm u.b, Nat.add_right_comm u.c, Nat.add_right_comm u.d]
      show ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (M (sh (sh u [0, 0]) m))) ratR.zero)) (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (M (sh (sh u [1, 1]) m))) ratR.zero))
        (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (M (sh (sh u [2, 2]) m))) ratR.zero)) (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (M (sh (sh u [3, 3]) m))) ratR.zero)) ratR.zero))) = _
      rw [s, s, s, s]
      show ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (momS3 ((sh u m).a + 2) (sh u m).b (sh u m).c (sh u m).d)) ratR.zero))
        (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (momS3 (sh u m).a ((sh u m).b + 2) (sh u m).c (sh u m).d)) ratR.zero))
        (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (momS3 (sh u m).a (sh u m).b ((sh u m).c + 2) (sh u m).d)) ratR.zero))
        (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul c (momS3 (sh u m).a (sh u m).b (sh u m).c ((sh u m).d + 2))) ratR.zero)) ratR.zero))) =
        ratR.mul c (momS3 (sh u m).a (sh u m).b (sh u m).c (sh u m).d)
      rw [← k]
      show _ = ratR.mul c (ratR.add (ratR.add (momS3 ((sh u m).a + 2) (sh u m).b (sh u m).c (sh u m).d) (momS3 (sh u m).a ((sh u m).b + 2) (sh u m).c (sh u m).d))
        (ratR.add (momS3 (sh u m).a (sh u m).b ((sh u m).c + 2) (sh u m).d) (momS3 (sh u m).a (sh u m).b (sh u m).c ((sh u m).d + 2))))
      lib_ring
  exact g q w0

/-- all terms have variables below 4 and degree s -/
def Hg (s : Nat) (F : MP) : Prop := (∀ t, t ∈ F → V4 t.2) ∧ (∀ t, t ∈ F → t.2.length = s)

theorem hg_app (s : Nat) (F G : MP) (hF : Hg s F) (hG : Hg s G) : Hg s (mpAdd F G) :=
  ⟨fun t ht => (TimeShift.mem_app_or t _ _ ht).elim (hF.1 t) (hG.1 t), fun t ht => (TimeShift.mem_app_or t _ _ ht).elim (hF.2 t) (hG.2 t)⟩

theorem v4_two (v : Nat) (hv : v < 4) (n : List Nat) (h : V4 n) : V4 (v :: v :: n) := fun x hx => by
  cases hx with
  | head => exact hv
  | tail _ hx =>
    cases hx with
    | head => exact hv
    | tail _ hx => exact h x hx

theorem hg_two (s v : Nat) (hv : v < 4) : ∀ F : MP, Hg s F → Hg (s + 2) (mpScale oneQ [v, v] F)
  | [], _ => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | (d, n) :: r, h => by
    have i := hg_two s v hv r ⟨fun t ht => h.1 t (List.Mem.tail _ ht), fun t ht => h.2 t (List.Mem.tail _ ht)⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · cases ht with
      | head => exact v4_two v hv n (h.1 _ (List.Mem.head _))
      | tail _ ht => exact i.1 t ht
    · cases ht with
      | head => exact congrArg (fun x => x + 2) (h.2 _ (List.Mem.head _))
      | tail _ ht => exact i.2 t ht

theorem hg_nP (s : Nat) (F : MP) (h : Hg s F) : Hg (s + 2) (mpMul nP F) :=
  hg_app _ _ _ (hg_two s 0 (by decide) F h) (hg_app _ _ _ (hg_two s 1 (by decide) F h) (hg_app _ _ _ (hg_two s 2 (by decide) F h)
    (hg_app _ _ _ (hg_two s 3 (by decide) F h) ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩)))

/-- raise the degree by 2 j -/
theorem raise (l : Nat) (F : MP) (h : Hg (dd l) F) : ∀ j, ∃ G, Hg (dd (l + j)) G ∧ momP G = momP F ∧ ∀ ρ, n4 ρ = ratR.one → evP ρ G = evP ρ F
  | 0 => ⟨F, h, rfl, fun _ _ => rfl⟩
  | j + 1 => by
    obtain ⟨G, hG, mG, eG⟩ := raise l F h j
    refine ⟨mpMul nP G, hg_nP _ G hG, (momP_nP G).trans mG, fun ρ hρ => ?_⟩
    rw [evP_mul, ev_nP, hρ, eG ρ hρ]
    exact ratR.one_mul _

def ngp (ρ : Nat → Q) : Nat → Q := fun v => ratR.neg (ρ v)

theorem mono_ng (ρ : Nat → Q) : ∀ (l : Nat) (m : List Nat), (m.length = dd l → evMono (ngp ρ) m = evMono ρ m) ∧ (m.length = dd l + 1 → evMono (ngp ρ) m = ratR.neg (evMono ρ m))
  | 0, [] => ⟨fun _ => rfl, fun h => (nomatch h)⟩
  | 0, [v] => ⟨fun h => (nomatch h), fun _ => by
      show ratR.mul (ratR.neg (ρ v)) ratR.one = ratR.neg (ratR.mul (ρ v) ratR.one)
      lib_ring⟩
  | 0, _ :: _ :: _ => ⟨fun h => (nomatch h), fun h => nomatch (Nat.succ.inj h)⟩
  | _ + 1, [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ + 1, [_] => ⟨fun h => (nomatch (Nat.succ.inj h)), fun h => (nomatch (Nat.succ.inj h))⟩
  | l + 1, a :: b :: m => by
    have i := mono_ng ρ l m
    constructor
    · intro h
      show ratR.mul (ratR.neg (ρ a)) (ratR.mul (ratR.neg (ρ b)) (evMono (ngp ρ) m)) = ratR.mul (ρ a) (ratR.mul (ρ b) (evMono ρ m))
      rw [i.1 (Nat.succ.inj (Nat.succ.inj h))]
      lib_ring
    · intro h
      show ratR.mul (ratR.neg (ρ a)) (ratR.mul (ratR.neg (ρ b)) (evMono (ngp ρ) m)) = ratR.neg (ratR.mul (ρ a) (ratR.mul (ρ b) (evMono ρ m)))
      rw [i.2 (Nat.succ.inj (Nat.succ.inj h))]
      lib_ring

theorem od_dd : ∀ l, LinkSign.od (dd l + 1) = true
  | 0 => rfl
  | l + 1 => by
    show (!(!(LinkSign.od (dd l + 1)))) = true
    rw [od_dd l]
    rfl

/-- **the even part, homogeneous of degree 2M** -/
theorem homog (M : Nat) : ∀ p : MP, (∀ t, t ∈ p → V4 t.2) → (∀ t, t ∈ p → t.2.length ≤ dd M) →
    ∃ F, Hg (dd M) F ∧ momP F = momP p ∧ ∀ ρ, n4 ρ = ratR.one → ratR.add (evP ρ F) (evP ρ F) = ratR.add (evP ρ p) (evP (ngp ρ) p)
  | [], _, _ => ⟨[], ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, rfl, fun _ _ => rfl⟩
  | (c, m) :: r, hv, hl => by
    obtain ⟨F, hF, mF, eF⟩ := homog M r (fun t ht => hv t (List.Mem.tail _ ht)) (fun t ht => hl t (List.Mem.tail _ ht))
    have v0 : V4 m := hv _ (List.Mem.head _)
    have l0 : m.length ≤ dd M := hl _ (List.Mem.head _)
    obtain ⟨l, h⟩ := half_cases m.length
    cases h with
    | inl h =>
      have hs1 : ∀ t, t ∈ [(c, m)] → V4 t.2 := fun t ht => by
        cases ht with
        | head => exact v0
        | tail _ k => exact nomatch k
      have hs2 : ∀ t, t ∈ [(c, m)] → t.2.length = dd l := fun t ht => by
        cases ht with
        | head => exact h
        | tail _ k => exact nomatch k
      have hs : Hg (dd l) [(c, m)] := ⟨hs1, hs2⟩
      have lM : l ≤ M := by
        rw [h] at l0
        cases Nat.lt_or_ge M l with
        | inl a =>
          obtain ⟨d, e⟩ := LibNatSub.le_ex a
          have b := dd_mono (M + 1) d
          rw [← e] at b
          exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self (dd M))) (Nat.le_trans b l0)) (Nat.lt_irrefl _)
        | inr a => exact a
      obtain ⟨j, hj⟩ := LibNatSub.le_ex lM
      obtain ⟨G, hG, mG, eG⟩ := raise l _ hs j
      rw [← hj] at hG
      refine ⟨mpAdd G F, hg_app _ _ _ hG hF, ?_, fun ρ hρ => ?_⟩
      · refine (Open.YangMillsC.HaarLin.momP_app G F).trans ?_
        rw [mG, mF]
        show ratR.add (ratR.add (ratR.mul c (momMono m)) ratR.zero) (momP r) = ratR.add (ratR.mul c (momMono m)) (momP r)
        lib_ring
      · have e := eF ρ hρ
        rw [evP_add, eG ρ hρ]
        show ratR.add (ratR.add (ratR.add (ratR.mul c (evMono ρ m)) ratR.zero) (evP ρ F)) (ratR.add (ratR.add (ratR.mul c (evMono ρ m)) ratR.zero) (evP ρ F)) =
          ratR.add (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r)) (ratR.add (ratR.mul c (evMono (ngp ρ) m)) (evP (ngp ρ) r))
        rw [(mono_ng ρ l m).1 h]
        refine Eq.trans (b := ratR.add (ratR.add (ratR.mul c (evMono ρ m)) (ratR.mul c (evMono ρ m))) (ratR.add (evP ρ F) (evP ρ F))) (by lib_ring) ?_
        rw [e]
        lib_ring
    | inr h =>
      refine ⟨F, hF, ?_, fun ρ hρ => ?_⟩
      · have z : momP [(c, m)] = ratR.zero := LinkSign.momP_odd _ (fun t ht => by
          cases ht with
          | head => exact Or.inr ⟨v0, by
              show LinkSign.od m.length = true
              rw [h]
              exact od_dd l⟩
          | tail _ k => exact nomatch k)
        have z' : ratR.add (ratR.mul c (momMono m)) ratR.zero = ratR.zero := z
        rw [mF]
        show momP r = ratR.add (ratR.mul c (momMono m)) (momP r)
        refine Eq.trans (b := ratR.add (ratR.add (ratR.mul c (momMono m)) ratR.zero) (momP r)) ?_ (by lib_ring)
        rw [z']
        lib_ring
      · rw [eF ρ hρ]
        show _ = ratR.add (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r)) (ratR.add (ratR.mul c (evMono (ngp ρ) m)) (evP (ngp ρ) r))
        rw [(mono_ng ρ l m).2 h]
        lib_ring

/-- the degree is bounded -/
theorem deg_bd : ∀ p : MP, ∃ M, ∀ t, t ∈ p → t.2.length ≤ dd M
  | [] => ⟨0, fun _ h => (nomatch h)⟩
  | t :: r => by
    obtain ⟨M, h⟩ := deg_bd r
    have g : ∀ n, n ≤ dd n := fun n => by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_succ _))
    refine ⟨M + t.2.length, fun s hs => ?_⟩
    cases hs with
    | head =>
      refine Nat.le_trans (g _) ?_
      rw [Nat.add_comm]
      exact dd_mono _ _
    | tail _ hs => exact Nat.le_trans (h s hs) (dd_mono _ _)

/-! ## the theorem -/

theorem mono_sc (c : Q) (ρ : Nat → Q) : ∀ m : List Nat, evMono (fun v => ratR.mul c (ρ v)) m = ratR.mul (p ratR c m.length) (evMono ρ m)
  | [] => by
    show ratR.one = ratR.mul ratR.one ratR.one
    lib_ring
  | v :: m => by
    show ratR.mul (ratR.mul c (ρ v)) (evMono _ m) = ratR.mul (ratR.mul (p ratR c m.length) c) (ratR.mul (ρ v) (evMono ρ m))
    rw [mono_sc c ρ m]
    lib_ring

theorem ev_sc (c : Q) (ρ : Nat → Q) (s : Nat) : ∀ F : MP, (∀ t, t ∈ F → t.2.length = s) → evP (fun v => ratR.mul c (ρ v)) F = ratR.mul (p ratR c s) (evP ρ F)
  | [], _ => by
    show ratR.zero = ratR.mul _ ratR.zero
    lib_ring
  | (d, m) :: r, h => by
    show ratR.add (ratR.mul d (evMono _ m)) (evP _ r) = ratR.mul _ (ratR.add (ratR.mul d (evMono ρ m)) (evP ρ r))
    rw [mono_sc, ev_sc c ρ s r (fun t ht => h t (List.Mem.tail _ ht)), show m.length = s from h _ (List.Mem.head _)]
    lib_ring

theorem mono_v4 (ρ : Nat → Q) : ∀ m : List Nat, V4 m → evMono ρ m = evMono (pt4 (ρ 0) (ρ 1) (ρ 2) (ρ 3)) m
  | [], _ => rfl
  | v :: m, h => by
    show ratR.mul (ρ v) (evMono ρ m) = ratR.mul (pt4 (ρ 0) (ρ 1) (ρ 2) (ρ 3) v) (evMono _ m)
    rw [mono_v4 ρ m (fun w hw => h w (List.Mem.tail _ hw))]
    refine congrArg (fun x => ratR.mul x _) ?_
    rcases GaussQuat.lt4 v (h v (List.Mem.head _)) with e | e | e | e <;> subst e <;> rfl

theorem ev_v4 (ρ : Nat → Q) : ∀ F : MP, (∀ t, t ∈ F → V4 t.2) → evP ρ F = evP (pt4 (ρ 0) (ρ 1) (ρ 2) (ρ 3)) F
  | [], _ => rfl
  | (d, m) :: r, h => by
    show ratR.add (ratR.mul d (evMono ρ m)) (evP ρ r) = ratR.add (ratR.mul d (evMono _ m)) (evP _ r)
    rw [ev_v4 ρ r (fun t ht => h t (List.Mem.tail _ ht)), mono_v4 ρ m (h _ (List.Mem.head _))]

/-- **a polynomial that is ≥ 0 at every rational unit quaternion has moment ≥ 0** -/
theorem sph_pos (P : MP) (hv : ∀ t, t ∈ P → V4 t.2) (h : ∀ ρ, n4 ρ = ratR.one → ratO.le ratR.zero (evP ρ P)) : ratO.le ratR.zero (momP P) := by
  obtain ⟨M, hM⟩ := deg_bd P
  obtain ⟨F, hF, mF, eF⟩ := homog M P hv hM
  rw [← mF]
  -- F ≥ 0 at unit points
  have u1 : ∀ ρ, n4 ρ = ratR.one → ratO.le ratR.zero (evP ρ F) := fun ρ hρ => by
    have h2 : n4 (ngp ρ) = ratR.one := by
      rw [← hρ]
      unfold n4 ngp
      lib_ring
    have s := UVRec.nn_add ratR ratO _ _ (h ρ hρ) (h (ngp ρ) h2)
    rw [← eF ρ hρ] at s
    cases ratO.le_total ratR.zero (evP ρ F) with
    | inl a => exact a
    | inr a => exact ratO.le_trans _ _ _ s (UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ a) (by lib_ring))
  -- at points of rational length
  have u2 : ∀ (z : Nat → Q) (r : Q), YMChain.Pos ratR ratO r → n4 z = ratR.mul r r → ratO.le ratR.zero (evP z F) := fun z r hr hz => by
    have i : ratR.mul r (invQ r) = ratR.one := mul_invQ r hr.2
    have e : ∀ v, z v = ratR.mul r (ratR.mul (invQ r) (z v)) := fun v => by
      refine Eq.trans (b := ratR.mul (ratR.mul r (invQ r)) (z v)) ?_ (by lib_ring)
      rw [i]
      lib_ring
    have n1 : n4 (fun v => ratR.mul (invQ r) (z v)) = ratR.one := by
      have a : n4 (fun v => ratR.mul (invQ r) (z v)) = ratR.mul (ratR.mul (invQ r) (invQ r)) (n4 z) := by
        show ratR.add (ratR.add (ratR.mul (ratR.mul (invQ r) (z 0)) (ratR.mul (invQ r) (z 0))) (ratR.mul (ratR.mul (invQ r) (z 1)) (ratR.mul (invQ r) (z 1))))
          (ratR.add (ratR.mul (ratR.mul (invQ r) (z 2)) (ratR.mul (invQ r) (z 2))) (ratR.mul (ratR.mul (invQ r) (z 3)) (ratR.mul (invQ r) (z 3)))) = _
        unfold n4
        lib_ring
      rw [a, hz]
      refine Eq.trans (b := ratR.mul (ratR.mul r (invQ r)) (ratR.mul r (invQ r))) (by lib_ring) ?_
      rw [i]
      lib_ring
    rw [Open.YangMillsC.HaarInv.evP_ext e F, ev_sc r (fun v => ratR.mul (invQ r) (z v)) (dd M) F hF.2]
    exact ratO.mul_nonneg _ _ (p_pos r hr _).1 (u1 _ n1)
  refine hom_pos M F hF.1 hF.2 (fun ρ => ?_)
  rw [ev_v4 ρ F hF.1]
  obtain ⟨C, hC, l⟩ := lip (pt4 (ρ 0) (ρ 1) (ρ 2) (ρ 3)) F
  refine small _ C hC (fun e he e1 => ?_)
  obtain ⟨z, r, hr, hz, nz⟩ := near (ρ 0) (ρ 1) (ρ 2) (ρ 3) e he
  have a := UVRec.to_sub ratR ratO _ _ (l z e he.1 e1 nz).1
  have b := u2 z r hr hz
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a b) (by lib_ring)

end SphPos

#print axioms SphPos.lip
#print axioms SphPos.small
#print axioms SphPos.sqrt_near
#print axioms SphPos.near
#print axioms SphPos.homog
#print axioms SphPos.sph_pos
