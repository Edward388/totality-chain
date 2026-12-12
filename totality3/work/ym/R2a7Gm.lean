/-
  ym/R2a7Gm — T45, G56e-4b5 [T1] (R2a-7g): the Gaussian moments Σ_{i<L·n} i^a·q^{i²} by blocks of length L
  (GaussMom.gmom), with h = q^{L²} ≤ h₀ ≤ 1, ρ = h¹⁰, ρ₀ = h₀¹⁰ and the geometric tail (R2a7Mom):
      bnd_cross 0 ≤ u₀ ≤ u, Cs ≥ 0  ⇒  u₀^{len}·bnd(u, Cs, a) ≤ u^{len}·bnd(u₀, Cs, a)
      tail_down (1 − ρ)^{a+1}T ≤ bnd(1 − ρ, Cs, 0), ρ ≤ ρ₀ < 1  ⇒  (1 − ρ₀)^{a+1}T ≤ bnd(1 − ρ₀, Cs, 0)
      momA     Σ_{i<L·n} i^a q^{i²} ≤ L^{a+1}·Σ_{j<n} (j+1)^a·h^{j²}
      momB     (1 − ρ₀)^{a+1}·Σ_{j<n} (j+1)^a h^{j²} ≤ (1 − ρ₀)^{a+1}·Σ_{j<10} (j+1)^a h₀^{j²} + h₀¹⁰⁰·Bc
               when (1 − ρ₀)^{a+1}·Σ_{k<N} ρ^k (k + 11)^a ≤ Bc for all N
  Lean 4 core only, no axioms.
-/
import ym.R2a7Gam
import ym.R2a7Mom
import ym.GaussMom
import ym.R2aAbs
import ym.HeatGoodL
import ym.PolyMono
import ym.N0Close
import ym.R2aPos
import ym.B2Box

namespace R2a7Gm

open YMChain LibRing LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_nn (f : Nat → R) (hf : ∀ i, O.le K.zero (f i)) : ∀ n, O.le K.zero (sumN K f n)
  | 0 => O.le_refl _
  | n + 1 => by
    have t := O.add_le_add _ _ _ _ (sum_nn f hf n) (hf n)
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) t

/-- u₀^{len}·bnd(u, Cs, a) ≤ u^{len}·bnd(u₀, Cs, a) for 0 ≤ u₀ ≤ u, Cs ≥ 0 -/
theorem bnd_nn (h1 : O.le K.zero K.one) (u : R) (hu : O.le K.zero u) :
    ∀ (Cs : List R) (a : Nat), R2aSum.allNN K O Cs → O.le K.zero (R2aSum.bnd K u Cs a)
  | [], _, _ => O.le_refl _
  | c :: r, a, h => HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ (BDom.cnn K O h1 _) (O.mul_nonneg _ _ h.1 (AreaLower.pw_nn K O u hu h1 _)))
      (bnd_nn h1 u hu r (a + 1) h.2)

set_option maxHeartbeats 0 in
theorem bnd_cross (h1 : O.le K.zero K.one) (u0 u : R) (h0 : O.le K.zero u0) (h01 : O.le u0 u) :
    ∀ (Cs : List R) (a : Nat), R2aSum.allNN K O Cs →
      O.le (K.mul (pwR K u0 Cs.length) (R2aSum.bnd K u Cs a)) (K.mul (pwR K u Cs.length) (R2aSum.bnd K u0 Cs a))
  | [], _, _ => by
    show O.le (K.mul K.one K.zero) (K.mul K.one K.zero)
    exact O.le_refl _
  | c :: r, a, h => by
    have hu : O.le K.zero u := O.le_trans _ _ _ h0 h01
    have ih := bnd_cross h1 u0 u h0 h01 r (a + 1) h.2
    have bn := bnd_nn K O h1 u0 h0 r (a + 1) h.2
    show O.le (K.mul (K.mul (pwR K u0 r.length) u0) (K.add (K.mul (cN K (MomentI.fct a)) (K.mul c (pwR K u r.length)))
        (R2aSum.bnd K u r (a + 1))))
      (K.mul (K.mul (pwR K u r.length) u) (K.add (K.mul (cN K (MomentI.fct a)) (K.mul c (pwR K u0 r.length)))
        (R2aSum.bnd K u0 r (a + 1))))
    have pn0 := AreaLower.pw_nn K O u0 h0 h1 r.length
    have pn := AreaLower.pw_nn K O u hu h1 r.length
    have fc := O.mul_nonneg _ _ (BDom.cnn K O h1 (MomentI.fct a)) h.1
    -- first part: u0^{n+1}·u^n ≤ u^{n+1}·u0^n
    have p1 : O.le (K.mul (K.mul (pwR K u0 r.length) (pwR K u r.length)) u0)
        (K.mul (K.mul (pwR K u0 r.length) (pwR K u r.length)) u) :=
      PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ pn0 pn) h01
    have q1 := PolyMono.mul_le_left K O _ _ _ fc p1
    -- second part: u0·(u0^n bnd(u)) ≤ u0·(u^n bnd(u0)) ≤ u·(u^n bnd(u0))
    have q2 := PolyMono.mul_le_left K O u0 _ _ h0 ih
    have q3 := O.mul_le_mul_right _ _ (K.mul (pwR K u r.length) (R2aSum.bnd K u0 r (a + 1))) h01 (O.mul_nonneg _ _ pn bn)
    have s := O.add_le_add _ _ _ _ q1 (O.le_trans _ _ _ q2 q3)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize pwR K u0 r.length = A
      generalize pwR K u r.length = B
      generalize R2aSum.bnd K u r (a + 1) = C
      generalize cN K (MomentI.fct a) = f
      lib_ring
    · generalize pwR K u0 r.length = A
      generalize pwR K u r.length = B
      generalize R2aSum.bnd K u0 r (a + 1) = C
      generalize cN K (MomentI.fct a) = f
      lib_ring

/-- (1 − ρ)^{a+1}·T ≤ bnd(1 − ρ, Cs, 0), len Cs = a + 1, ρ ≤ ρ₀ < 1  ⇒  (1 − ρ₀)^{a+1}·T ≤ bnd(1 − ρ₀, Cs, 0) -/
theorem tail_down (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (ρ ρ0 T : R) (hr : O.le ρ ρ0) (hr0 : YMChain.Pos K O (K.add K.one (K.neg ρ0)))
    (Cs : List R) (a : Nat) (hl : Cs.length = a + 1) (hC : R2aSum.allNN K O Cs)
    (hT : O.le (K.mul (pwR K (K.add K.one (K.neg ρ)) (a + 1)) T) (R2aSum.bnd K (K.add K.one (K.neg ρ)) Cs 0)) :
    O.le (K.mul (pwR K (K.add K.one (K.neg ρ0)) (a + 1)) T) (R2aSum.bnd K (K.add K.one (K.neg ρ0)) Cs 0) := by
  have s01 : O.le (K.add K.one (K.neg ρ0)) (K.add K.one (K.neg ρ)) :=
    O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negle K O _ _ hr)
  have pos : YMChain.Pos K O (K.add K.one (K.neg ρ)) := by
    refine ⟨O.le_trans _ _ _ hr0.1 s01, fun e => hr0.2 ?_⟩
    rw [e] at s01
    exact O.le_antisymm _ _ s01 hr0.1
  have c := bnd_cross K O h1 _ _ hr0.1 s01 Cs 0 hC
  rw [hl] at c
  have f0 := AreaLower.pw_nn K O _ hr0.1 h1 (a + 1)
  have m1 := PolyMono.mul_le_left K O _ _ _ f0 hT
  have m2 := O.le_trans _ _ _ m1 c
  -- (1−ρ)^{a+1}·((1−ρ₀)^{a+1}T − bnd(1−ρ₀)) ≤ 0
  have d : O.le K.zero (K.mul (pwR K (K.add K.one (K.neg ρ)) (a + 1))
      (K.add (R2aSum.bnd K (K.add K.one (K.neg ρ0)) Cs 0) (K.neg (K.mul (pwR K (K.add K.one (K.neg ρ0)) (a + 1)) T)))) :=
    O.le_trans _ _ _ (BDom.subNN K O _ _ m2) (N0Close.le_eq K O _ _ (by
      generalize pwR K (K.add K.one (K.neg ρ)) (a + 1) = P
      generalize pwR K (K.add K.one (K.neg ρ0)) (a + 1) = P0
      generalize R2aSum.bnd K (K.add K.one (K.neg ρ0)) Cs 0 = B0
      lib_ring))
  have e := B2Box.nn_cancel K O _ _ (R2aPos.pw_pos K O h1 h10 _ pos (a + 1)) d
  have t := O.add_le_add _ _ _ _ (O.le_refl (K.mul (pwR K (K.add K.one (K.neg ρ0)) (a + 1)) T)) e
  exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring)))

set_option maxHeartbeats 0 in
theorem momA (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (L a n : Nat) :
    O.le (sumN K (fun i => K.mul (pwR K (cN K i) a) (pwR K q (i * i))) (L * n))
      (K.mul (pwR K (cN K L) (a + 1)) (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K (pwR K q (L * L)) (j * j))) n)) := by
  have g := GaussMom.gmom K O h1 q hq0 hq1 L a n
  refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
  rw [← QBinom.sumN_mul K (pwR K (cN K L) (a + 1))]
  refine sumN_ext K _ _ (fun j => ?_) n
  rw [R2a7Gam.blk_pow K L j a]
  show _ = K.mul (K.mul (pwR K (cN K L) a) (cN K L)) _
  generalize pwR K (cN K L) a = P
  generalize pwR K (cN K (j + 1)) a = Q
  generalize pwR K (pwR K q (L * L)) (j * j) = H
  generalize cN K L = c
  lib_ring

theorem cN11 (k : Nat) : cN K (10 + k + 1) = K.add (cN K k) (cN K 11) := by
  have e : 10 + k + 1 = k + 11 := by lib_nat
  rw [e, SU2Char.cN_add K k 11]

set_option maxHeartbeats 0 in
theorem momB (h1 : O.le K.zero K.one) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0) (h01 : O.le h0 K.one)
    (a n : Nat) (Bc : R)
    (htail : ∀ N, O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1))
      (sumN K (fun k => K.mul (pwR K (pwR K h 10) k) (pwR K (K.add (cN K k) (cN K 11)) a)) N)) Bc) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) Bc)) := by
  have h0nn : O.le K.zero h0 := O.le_trans _ _ _ hh hhh
  have h1' : O.le h K.one := O.le_trans _ _ _ hhh h01
  have fnn : ∀ j, O.le K.zero (K.mul (pwR K (cN K (j + 1)) a) (pwR K h (j * j))) := fun j =>
    O.mul_nonneg _ _ (AreaLower.pw_nn K O _ (BDom.cnn K O h1 _) h1 a) (AreaLower.pw_nn K O h hh h1 _)
  -- pad to 10 + n and split
  have p := R2a7Gam.pad_le K O _ fnn n (10 + n) (Nat.le_add_left n 10)
  rw [R2a7Gam.split K _ 10 n] at p
  -- head
  have hd : O.le (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h (j * j))) 10)
      (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h0 (j * j))) 10) :=
    GaussMom.sum_le_lt K O _ _ 10 (fun j _ => PolyMono.mul_le_left K O _ _ _
      (AreaLower.pw_nn K O _ (BDom.cnn K O h1 _) h1 a) (GaussMom.pw_le K O h1 h h0 hh hhh _))
  -- tail, termwise
  have tl : O.le (sumN K (fun k => K.mul (pwR K (cN K (10 + k + 1)) a) (pwR K h ((10 + k) * (10 + k)))) n)
      (K.mul (pwR K h (10 * 10)) (sumN K (fun k => K.mul (pwR K (pwR K h 10) k) (pwR K (K.add (cN K k) (cN K 11)) a)) n)) := by
    rw [← QBinom.sumN_mul K (pwR K h (10 * 10))]
    refine GaussMom.sum_le_lt K O _ _ n (fun k _ => ?_)
    rw [cN11 K k]
    have t := R2a7Gam.tail_pw K O h1 h hh h1' 10 k
    have cnn := AreaLower.pw_nn K O _ (HeatGoodL.add_nn K O _ _ (BDom.cnn K O h1 k) (BDom.cnn K O h1 11)) h1 a
    have t2 := PolyMono.mul_le_left K O _ _ _ cnn t
    refine O.le_trans _ _ _ t2 (N0Close.le_eq K O _ _ ?_)
    generalize pwR K (K.add (cN K k) (cN K 11)) a = C
    generalize pwR K h (10 * 10) = H
    generalize pwR K (pwR K h 10) k = P
    lib_ring
  -- the (1 − ρ₀) factor
  have r0 : O.le (pwR K h 10) (pwR K h0 10) := GaussMom.pw_le K O h1 h h0 hh hhh 10
  have r01 : O.le (pwR K h0 10) K.one :=
    O.le_trans _ _ _ (GaussMom.pw_le K O h1 h0 K.one h0nn h01 10) (N0Close.le_eq K O _ _ (LinkIntegral.pw_one' K 10))
  have s0 : O.le K.zero (K.add K.one (K.neg (pwR K h0 10))) := BDom.subNN K O _ _ r01
  have fnn0 := AreaLower.pw_nn K O _ s0 h1 (a + 1)
  have T := htail n
  have Bnn : O.le K.zero Bc := by
    have z := htail 0
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) z
    show K.zero = K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1)) K.zero
    generalize pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1) = f
    lib_ring
  have Tnn : O.le K.zero (sumN K (fun k => K.mul (pwR K (pwR K h 10) k) (pwR K (K.add (cN K k) (cN K 11)) a)) n) :=
    sum_nn K O _ (fun k => O.mul_nonneg _ _ (AreaLower.pw_nn K O _ (AreaLower.pw_nn K O h hh h1 10) h1 k)
      (AreaLower.pw_nn K O _ (HeatGoodL.add_nn K O _ _ (BDom.cnn K O h1 k) (BDom.cnn K O h1 11)) h1 a)) n
  have H100 : O.le (pwR K h (10 * 10)) (pwR K h0 (10 * 10)) := GaussMom.pw_le K O h1 h h0 hh hhh _
  have Hnn := AreaLower.pw_nn K O h hh h1 (10 * 10)
  -- assemble
  generalize sumN K (fun k => K.mul (pwR K (pwR K h 10) k) (pwR K (K.add (cN K k) (cN K 11)) a)) n = Tk at T Tnn tl
  generalize sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h (j * j))) 10 = Hh at p hd
  generalize sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h0 (j * j))) 10 = Hh0 at hd ⊢
  generalize sumN K (fun k => K.mul (pwR K (cN K (10 + k + 1)) a) (pwR K h ((10 + k) * (10 + k)))) n = Tl at p tl
  generalize sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h (j * j))) n = Sn at p ⊢
  generalize pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1) = f0 at fnn0 T ⊢
  generalize pwR K h (10 * 10) = H at tl H100 Hnn
  generalize pwR K h0 (10 * 10) = H0 at H100 ⊢
  -- f0·Sn ≤ f0·(Hh + Tl) ≤ f0·Hh0 + f0·H·Tk ≤ f0·Hh0 + H·(f·Tk) ≤ f0·Hh0 + H·Bc ≤ f0·Hh0 + H0·Bc
  have a1 := PolyMono.mul_le_left K O f0 _ _ fnn0 (O.le_trans _ _ _ p (O.add_le_add _ _ _ _ hd tl))
  have a2 : O.le (K.mul f0 (K.mul H Tk)) (K.mul H Bc) := by
    have b3 := PolyMono.mul_le_left K O H _ _ Hnn T
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) b3
  have a3 := O.mul_le_mul_right _ _ Bc H100 Bnn
  refine O.le_trans _ _ _ a1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring : K.mul f0 (K.add Hh0 (K.mul H Tk))
    = K.add (K.mul f0 Hh0) (K.mul f0 (K.mul H Tk)))) ?_)
  exact O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ a2 a3)

end R2a7Gm

#print axioms R2a7Gm.sum_nn
#print axioms R2a7Gm.bnd_nn
#print axioms R2a7Gm.bnd_cross
#print axioms R2a7Gm.tail_down
#print axioms R2a7Gm.momA
#print axioms R2a7Gm.cN11
#print axioms R2a7Gm.momB
