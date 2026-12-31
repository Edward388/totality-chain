/-
  ym/TwCube — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 14): the determinants of the box with all sides
  2^D and any phase in each of the four directions.
    Ph      the numbers 2 cos and 2 sin of one direction with the rules which are used, for a phase in [0, π]
    dt_big  dt m n ≤ 36 n² m for n = 2^k, k ≥ 2, n² m ≤ 32
    mode    the factor of the mode (0,0,0) is between z/6 and 36 z, z the sum of the squares of the four phases in lattice units
    rd      one phase turned off, the direction read as the chain
    cube    **z N and the whole determinant W agree up to constants which depend on ρ only**: N is the product with all phases 0 over the modes other
            than (0,0,0).  Here 2^(D−1) = ρ g with ρ ≥ 8, so ρ = 8 can be taken for every D ≥ 4, and the constants do not depend on the box.
  HYPOTHESES: the numbers of Ph for the four phases and for the phase 0, and the inverses of the sums z of the steps (the first phase is not 0).
  This is the scalar form with commuting phases; the link to the form of the slice is not made here.
  Over every ordered commutative ring with the inverses of the numbers j + 1 and of 64.  Lean 4 core only, no axioms.
-/
import ym.TwRead

namespace TwCube

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN)
open TwGroup (pw pw_nn mul2)
open TwShell (sh en2 ms Dir)
open TwRead (WW Cs)
open TwZero (yy f4 yy_nn)
open TwChain (Fc Rd La)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem p2 : ∀ D, 0 < 2 ^ D
  | 0 => Nat.lt_succ_self 0
  | D + 1 => by
    have e : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by
      show 2 ^ D * 2 = _
      lib_nat
    rw [e]
    exact Nat.lt_of_lt_of_le (p2 D) (Nat.le_add_right _ _)

/-- the mass of the lowest mode of one direction -/
def lo (c : Nat → Nat → R) (D : Nat) : R := K.add (tw K) (K.neg (c D 0))
/-- the square of the phase in lattice units -/
def yD (c : Nat → Nat → R) (D : Nat) : R := yy K (lo K c D) D

/-- one direction of side 2^D = 2h with a phase in [0, π] -/
structure Ph (D h : Nat) (c : Nat → Nat → R) (s : Nat → R) : Prop where
  cs : Cs K c
  sq : ∀ i, i < 2 ^ D → K.mul (s i) (s i) = K.add (tw K) (K.neg (c D i))
  dr : Dir K O h s
  hf : ∀ j, j + 1 ≤ D → O.le K.zero (c (j + 1) 0) ∧ O.le (c (j + 1) 0) (tw K)
  ten : O.le (yD K c D) (cN K 10)

/-! ## the factor of the lowest mode -/

def tt (s : R) : Nat → R
  | 0 => s
  | k + 1 => K.mul (tt s k) (K.add (fo K) (K.neg (tt s k)))

theorem tt_c (c : Nat → Nat → R) (h : Cs K c) (D : Nat) : ∀ k j, j + k = D → tt K (lo K c D) k = K.add (tw K) (K.neg (c j 0))
  | 0, j, e => by
    have e' : j = D := e
    rw [e']
    rfl
  | k + 1, j, e => by
    show K.mul (tt K (lo K c D) k) (K.add (fo K) (K.neg (tt K (lo K c D) k))) = _
    rw [tt_c c h D k (j + 1) ((by lib_nat : j + 1 + k = j + (k + 1)).trans e), h.sq j 0 (p2 j)]
    generalize c (j + 1) 0 = x
    unfold fo tw
    lib_ring

theorem yy_ad (a b : R) : ∀ k, yy K (K.add a b) k = K.add (yy K a k) (yy K b k)
  | 0 => rfl
  | k + 1 => by
    show K.mul (fo K) (yy K (K.add a b) k) = K.add (K.mul (fo K) (yy K a k)) (K.mul (fo K) (yy K b k))
    rw [yy_ad a b k]
    generalize fo K = f
    lib_ring

theorem yy_mo (h1 : O.le K.zero K.one) (s : R) (hs : O.le K.zero s) (j : Nat) : ∀ i, O.le (yy K s j) (yy K s (j + i))
  | 0 => O.le_refl _
  | i + 1 => by
    have n := yy_nn K O h1 s hs (j + i)
    refine O.le_trans _ _ _ (yy_mo h1 s hs j i) (of_cert K O _ _ _ (nn_add K O _ _ n (nn_add K O _ _ n n)) ?_)
    show K.add (K.mul (fo K) (yy K s (j + i))) (K.neg (yy K s (j + i))) = _
    unfold fo tw
    lib_ring

/-- 32 -/
def th : R := K.mul (tw K) (K.mul (fo K) (fo K))
/-- 36 -/
def vv : R := K.add (th K) (fo K)

theorem tw_1 (h1 : O.le K.zero K.one) : O.le K.one (tw K) := of_cert K O _ _ _ h1 (by
  unfold tw
  lib_ring)

theorem fo_1 (h1 : O.le K.zero K.one) : O.le K.one (fo K) := of_cert K O _ _ _ (nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)) (by
  unfold fo tw
  lib_ring)

/-- d ≤ 2 x for x ≤ 2 -/
theorem d2 (h1 : O.le K.zero K.one) (x d : R) (x2 : O.le x (tw K)) (d0 : O.le K.zero d) (b : O.le (K.mul (K.add (fo K) (K.neg x)) d) (f4 K x)) :
    O.le d (K.mul (tw K) x) :=
  TwistDet.can K O (tw K) _ _ (tw_1 K O h1) (of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ b) (O.mul_nonneg _ _ (to_sub K O _ _ x2) d0)) (by
    unfold f4 fo tw
    lib_ring))

/-- two doublings: x ≤ 2, d ≤ 2 x, e = d (d + 4), then e (e + 4) ≤ 36 (16 x) -/
theorem two_up (h1 : O.le K.zero K.one) (x d : R) (x2 : O.le x (tw K)) (d0 : O.le K.zero d) (u : O.le d (K.mul (tw K) x)) :
    O.le (K.mul (K.mul d (K.add d (fo K))) (K.add (K.mul d (K.add d (fo K))) (fo K))) (K.mul (vv K) (f4 K (f4 K x))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have e2 : fo K = K.mul (tw K) (tw K) := by
    unfold fo tw
    lib_ring
  have d4 : O.le d (fo K) := O.le_trans _ _ _ u (of_cert K O _ _ _ (O.mul_nonneg _ _ t0 (to_sub K O _ _ x2)) (by
    rw [e2]
    generalize tw K = w
    lib_ring))
  -- e ≤ 8 d ≤ 16 x
  have g0 := O.mul_nonneg _ _ d0 (nn_add K O _ _ d0 f0)
  have g1 : O.le (K.mul d (K.add d (fo K))) (f4 K (f4 K x)) := of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ d0 (to_sub K O _ _ d4))
      (O.mul_nonneg _ _ (nn_add K O _ _ f0 f0) (to_sub K O _ _ u))) (by
    unfold f4
    have e3 : K.mul (fo K) (K.mul (fo K) x) = K.mul (K.add (fo K) (fo K)) (K.mul (tw K) x) := by
      unfold fo tw
      lib_ring
    rw [e3]
    generalize fo K = f
    generalize K.mul (tw K) x = z
    lib_ring)
  have g2 : O.le (K.mul d (K.add d (fo K))) (th K) := O.le_trans _ _ _ g1 (of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 f0) (to_sub K O _ _ x2)) (by
    unfold th f4
    generalize fo K = f
    generalize tw K = w
    lib_ring))
  have v0 : O.le K.zero (vv K) := nn_add K O _ _ (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ f0 f0)) f0
  have q := nn_add K O _ _ (O.mul_nonneg _ _ g0 (to_sub K O _ _ g2)) (O.mul_nonneg _ _ v0 (to_sub K O _ _ g1))
  refine of_cert K O _ _ _ q ?_
  unfold vv
  generalize th K = t
  generalize f4 K (f4 K x) = y
  generalize K.mul d (K.add d (fo K)) = e
  generalize fo K = f
  lib_ring

/-- **dt from above for larger masses** -/
theorem dt_big (h1 : O.le K.zero K.one) (m : R) (hm : O.le K.zero m) (k : Nat) (h : O.le (yy K m (k + 2)) (th K)) :
    O.le (dt K m (2 ^ (k + 2))) (K.mul (vv K) (yy K m (k + 2))) := by
  have x2 : O.le (yy K m k) (tw K) := by
    have f1 := fo_1 K O h1
    refine TwistDet.can K O (fo K) _ _ f1 (TwistDet.can K O (fo K) _ _ f1 (O.le_trans _ _ _ h (R2aAbs.leq K O _ _ ?_)))
    unfold th
    generalize fo K = f
    generalize tw K = w
    lib_ring
  have t4 : O.le (tw K) (fo K) := of_cert K O _ _ _ (nn_add K O _ _ h1 h1) (by
    unfold fo tw
    lib_ring)
  have d0 := dt_nn K O h1 m hm (2 ^ k)
  have u := d2 K O h1 _ _ x2 d0 (TwZero.up K O h1 m hm k (O.le_trans _ _ _ x2 t4)).2
  have e : dt K m (2 ^ (k + 2)) = K.mul (K.mul (dt K m (2 ^ k)) (K.add (dt K m (2 ^ k)) (fo K))) (K.add (K.mul (dt K m (2 ^ k)) (K.add (dt K m (2 ^ k)) (fo K))) (fo K)) := by
    rw [TwZero.dt_pw K m (k + 1), TwZero.dt_pw K m k]
  rw [e]
  exact two_up K O h1 _ _ x2 d0 u

theorem lower (h1 : O.le K.zero K.one) (x d y t : R) (x0 : O.le K.zero x) (y0 : O.le K.zero y) (y2 : O.le y (cN K 10)) (a : O.le x d)
    (e : O.le (K.add (K.mul (cN K 12) y) (K.neg (K.mul y y))) (K.mul (cN K 12) t)) : O.le (K.add x y) (K.mul (cN K 6) (K.add d t)) := by
  refine TwistDet.can K O (tw K) _ _ (tw_1 K O h1) ?_
  have e6 : K.mul (tw K) (K.mul (cN K 6) (K.add d t)) = K.mul (cN K 12) (K.add d t) := by
    have k : cN K 12 = K.add (cN K 6) (cN K 6) := by
      show cN K (6 + 6) = _
      rw [SU2Char.cN_add]
    rw [k]
    generalize cN K 6 = w
    unfold tw
    lib_ring
  rw [e6]
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 12) (to_sub K O _ _ a)) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 10) x0))
    (nn_add K O _ _ (to_sub K O _ _ e) (O.mul_nonneg _ _ y0 (to_sub K O _ _ y2)))) ?_
  have e12 : cN K 12 = K.add (tw K) (cN K 10) := by
    show K.add K.one (K.add K.one (cN K 10)) = _
    generalize cN K 10 = w
    unfold tw
    lib_ring
  rw [e12]
  generalize cN K 10 = w
  generalize tw K = v
  lib_ring

section
variable (D h : Nat)

theorem lo_nn (c : Nat → Nat → R) (s : Nat → R) (P : Ph K O D h c s) : O.le K.zero (lo K c D) := by
  have q := TwistGap.sq0 K O (s 0)
  rw [P.sq 0 (p2 D)] at q
  exact q

/-- the term of the phase round the chain -/
theorem ph_t (h1 : O.le K.zero K.one) (c : Nat → Nat → R) (s : Nat → R) (P : Ph K O D h c s) :
    O.le (K.add (tw K) (K.neg (c 0 0))) (yD K c D) ∧
    O.le (K.add (K.mul (cN K 12) (yD K c D)) (K.neg (K.mul (yD K c D) (yD K c D)))) (K.mul (cN K 12) (K.add (tw K) (K.neg (c 0 0)))) := by
  have l0 := lo_nn K O D h c s P
  have H := TwZero.down K O (lo K c D) (tt K (lo K c D)) rfl (fun _ => rfl) h1 l0 D (fun j hj => by
      obtain ⟨i, hi⟩ := BoxModes.exi (j + 1) D hj
      rw [tt_c K c P.cs D j (i + 1) ((by lib_nat : i + 1 + j = j + 1 + i).trans hi)]
      obtain ⟨a, b⟩ := P.hf i (Nat.le_trans (Nat.le_trans (Nat.le_add_left (i + 1) j) (Nat.le_of_eq (by lib_nat))) (Nat.le_of_eq hi))
      exact ⟨to_sub K O _ _ b, of_cert K O _ _ _ a (by lib_ring)⟩)
    (fun j hj => by
      obtain ⟨i, hi⟩ := BoxModes.exi j D (Nat.le_of_lt hj)
      have q := yy_mo K O h1 (lo K c D) l0 j i
      have q' : O.le (yy K (lo K c D) j) (yD K c D) := by
        unfold yD
        rw [hi] at q
        exact q
      refine O.le_trans _ _ _ q' (O.le_trans _ _ _ P.ten (of_cert K O _ _ _ (nn_add K O _ _ h1 h1) ?_))
      show K.add (K.add K.one (K.add K.one (cN K 10))) (K.neg (cN K 10)) = _
      lib_ring)
  rw [tt_c K c P.cs D D 0 (Nat.zero_add D)] at H
  exact H

theorem ph_4 (hD : 1 ≤ D) (c : Nat → Nat → R) (s : Nat → R) (P : Ph K O D h c s) :
    O.le K.zero (K.add (tw K) (K.neg (c 0 0))) ∧ O.le (K.add (tw K) (K.neg (c 0 0))) (fo K) := by
  obtain ⟨a, b⟩ := P.hf 0 hD
  rw [P.cs.sq 0 0 (Nat.lt_succ_self 0)]
  refine ⟨of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ b) (nn_add K O _ _ (to_sub K O _ _ b) (nn_add K O _ _ a a))) ?_, of_cert K O _ _ _ (TwistGap.sq0 K O (c (0 + 1) 0)) ?_⟩
  · generalize c (0 + 1) 0 = x
    unfold tw
    lib_ring
  · generalize c (0 + 1) 0 = x
    unfold fo
    generalize tw K = w
    lib_ring

/-- the sum of the squares of the phases -/
def zz (c1 c2 c3 c4 : Nat → Nat → R) (D : Nat) : R := K.add (K.add (yD K c1 D) (K.add (yD K c2 D) (yD K c3 D))) (yD K c4 D)

/-- **the factor of the mode (0,0,0)** -/
theorem mode (h1 : O.le K.zero K.one) (q : Nat) (hD : D = q + 2) (c1 c2 c3 c4 : Nat → Nat → R) (A B C E : Nat → R)
    (P1 : Ph K O D h c1 A) (P2 : Ph K O D h c2 B) (P3 : Ph K O D h c3 C) (P4 : Ph K O D h c4 E) :
    Fc K O (cN K 6) (vv K) (zz K c1 c2 c3 c4 D) (K.add (dt K (ms K A B C 0 0 0) (2 ^ D)) (K.add (tw K) (K.neg (c4 0 0)))) := by
  have em : ms K A B C 0 0 0 = K.add (lo K c1 D) (K.add (lo K c2 D) (lo K c3 D)) := by
    unfold ms
    rw [P1.sq 0 (p2 D), P2.sq 0 (p2 D), P3.sq 0 (p2 D)]
    rfl
  have ey : yy K (ms K A B C 0 0 0) D = K.add (yD K c1 D) (K.add (yD K c2 D) (yD K c3 D)) := by
    rw [em, yy_ad, yy_ad]
    rfl
  have m0 : O.le K.zero (ms K A B C 0 0 0) := TwShell.ms_nn K O A B C 0 0 0
  have x0 := yy_nn K O h1 _ m0 D
  have y0 : O.le K.zero (yD K c4 D) := yy_nn K O h1 _ (lo_nn K O D h c4 E P4) D
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
  have x3 : O.le (yy K (ms K A B C 0 0 0) D) (th K) := by
    rw [ey]
    refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ P1.ten) (nn_add K O _ _ (to_sub K O _ _ P2.ten) (to_sub K O _ _ P3.ten))) t0) ?_
    have e : th K = K.add (K.add (cN K 10) (K.add (cN K 10) (cN K 10))) (tw K) := by
      show _ = K.add (K.add (cN K 10) (K.add (cN K 10) (cN K 10))) (tw K)
      have e10 : cN K 10 = K.add (fo K) (K.add (fo K) (tw K)) := by
        show K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))))))) = _
        unfold fo tw
        lib_ring
      rw [e10]
      unfold th fo tw
      lib_ring
    rw [e]
    generalize cN K 10 = x
    generalize tw K = w
    lib_ring
  have lw : O.le (yy K (ms K A B C 0 0 0) D) (dt K (ms K A B C 0 0 0) (2 ^ D)) := by
    rw [TwZero.yy_sq]
    exact dt_low K O h1 _ m0 (2 ^ D)
  have upp : O.le (dt K (ms K A B C 0 0 0) (2 ^ D)) (K.mul (vv K) (yy K (ms K A B C 0 0 0) D)) := by
    rw [hD] at x3 ⊢
    exact dt_big K O h1 _ m0 q x3
  obtain ⟨ta, tb⟩ := ph_t K O D h h1 c4 E P4
  have z0 := (ph_4 K O D h (by rw [hD]; exact Nat.succ_le_succ (Nat.zero_le _)) c4 E P4).1
  have ez : zz K c1 c2 c3 c4 D = K.add (yy K (ms K A B C 0 0 0) D) (yD K c4 D) := by
    rw [ey]
    rfl
  rw [ez]
  refine ⟨nn_add K O _ _ x0 y0, nn_add K O _ _ (O.le_trans _ _ _ x0 lw) z0, lower K O h1 _ _ _ _ x0 y0 P4.ten lw tb, ?_⟩
  have v1 : O.le K.zero (K.add (vv K) (K.neg K.one)) := by
    refine O.le_trans _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ f0 f0)) (to_sub K O _ _ (fo_1 K O h1))) (R2aAbs.leq K O _ _ ?_)
    unfold vv th
    generalize fo K = f
    generalize tw K = w
    lib_ring
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ upp) (nn_add K O _ _ (to_sub K O _ _ ta) (O.mul_nonneg _ _ v1 y0))) ?_
  generalize vv K = v
  lib_ring

theorem sh_nn (A B C : Nat → R) (e : Nat → List Nat) (J : Nat) (m : R) (hm : m ∈ flat (sh e (ms K A B C)) J) : O.le K.zero m :=
  mem_flat (sh e (ms K A B C)) (fun m => O.le K.zero m) (fun j m hm => by
    have t := fun X Y Z => BoxModes.mem_tri (ms K A B C) (fun m => O.le K.zero m) X Y Z (fun a _ b _ c _ => TwShell.ms_nn K O A B C a b c)
    exact Or.elim (TorusComb.mem_ap m _ _ hm) (t _ _ _ m) (fun x => Or.elim (TorusComb.mem_ap m _ _ x) (t _ _ _ m) (t _ _ _ m))) J m hm
end

section
variable (D q k p g : Nat) (hD : D = q + 2) (e : k + 1 + (k + 1) = 2 ^ D) (hg : (p + 1) * g = k + 1) (h8 : 4 * g + 4 * g ≤ k + 1)

/-- the constants of ym/TwBox -/
def ca (p : Nat) : R := pw K (cN K 3) ((p + 1) * (4 * ((p + 1) * (p + 1))))
def cb (p : Nat) : R := K.mul (pw K (cN K 16) ((p + 1) * (4 * ((p + 1) * (p + 1))))) (pw K (K.add K.one (K.mul (cN K (p + 1)) (cN K (p + 1)))) ((p + 1) * (26 * ((p + 1) * (p + 1)))))

/-- the product over the modes other than (0,0,0), no phase round the chain -/
def NN (A B C : Nat → R) (D k : Nat) : R := pr K (fun m => dt K m (2 ^ D)) (flat (sh (en2 (k + 1)) (ms K A B C)) (k + 1))

include e hg h8 hD in
/-- **the box with and without the phase of the chain** -/
theorem pair (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (w : R)
    (hw : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) w = K.one) (w0 : O.le K.zero w) (c1 c2 c3 c4 : Nat → Nat → R) (A B C E : Nat → R)
    (P1 : Ph K O D (k + 1) c1 A) (P2 : Ph K O D (k + 1) c2 B) (P3 : Ph K O D (k + 1) c3 C) (P4 : Ph K O D (k + 1) c4 E) :
    ∃ f P, WW K (K.add (fo K) (fo K)) c1 c2 c3 c4 D = K.mul f P ∧ Fc K O (cN K 6) (vv K) (zz K c1 c2 c3 c4 D) f ∧
      O.le K.zero (NN K A B C D k) ∧ O.le (NN K A B C D k) P ∧ O.le (K.mul (ca K p) P) (K.mul (cb K p) (NN K A B C D k)) := by
  obtain ⟨t0, t4⟩ := ph_4 K O D (k + 1) (by rw [hD]; exact Nat.succ_le_succ (Nat.zero_le _)) c4 E P4
  have b := TwBox.ratio K O h1 r hr r0 w hw w0 p g (k + 1) h8 A B C (by rw [hg]; exact P1.dr) (by rw [hg]; exact P2.dr) (by rw [hg]; exact P3.dr)
    (fun _ => K.add (tw K) (K.neg (c4 0 0))) (fun _ => t0) (fun _ => t4)
  rw [hg, e] at b
  refine ⟨_, _, TwRead.box K c1 c2 c3 c4 D A B C P1.sq P2.sq P3.sq k e, mode K O D (k + 1) h1 q hD c1 c2 c3 c4 A B C E P1 P2 P3 P4, ?_, b.1, b.2⟩
  exact pr_nn K O h1 _ _ (fun m hm => dt_nn K O h1 m (sh_nn K O A B C _ _ m hm) (2 ^ D))

variable (c0 : Nat → Nat → R) (Z : Nat → R) (z00 : c0 0 0 = tw K)

include z00 e in
theorem off (c1 c2 c3 : Nat → Nat → R) (A B C : Nat → R) (P1 : Ph K O D (k + 1) c1 A) (P2 : Ph K O D (k + 1) c2 B) (P3 : Ph K O D (k + 1) c3 C) :
    WW K (K.add (fo K) (fo K)) c1 c2 c3 c0 D = K.mul (K.add (dt K (ms K A B C 0 0 0) (2 ^ D)) (K.add (tw K) (K.neg (c0 0 0)))) (NN K A B C D k) := by
  rw [TwRead.box K c1 c2 c3 c0 D A B C P1.sq P2.sq P3.sq k e]
  refine congrArg (K.mul _) (TwRead.pr_cg K _ _ (fun m => ?_) _)
  rw [z00]
  generalize dt K m (2 ^ D) = x
  generalize tw K = y
  lib_ring

include e hg h8 hD z00 in
/-- **one phase turned off** -/
theorem rd (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (w : R)
    (hw : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) w = K.one) (w0 : O.le K.zero w) (c1 c2 c3 c4 : Nat → Nat → R) (A B C E : Nat → R)
    (P0 : Ph K O D (k + 1) c0 Z)
    (P1 : Ph K O D (k + 1) c1 A) (P2 : Ph K O D (k + 1) c2 B) (P3 : Ph K O D (k + 1) c3 C) (P4 : Ph K O D (k + 1) c4 E) :
    Rd K O (cN K 6) (vv K) (ca K p) (cb K p) (zz K c1 c2 c3 c4 D) (WW K (K.add (fo K) (fo K)) c1 c2 c3 c4 D)
      (zz K c1 c2 c3 c0 D) (WW K (K.add (fo K) (fo K)) c1 c2 c3 c0 D) := by
  obtain ⟨f, P, a, F, n0, l, u⟩ := pair K O D q k p g hD e hg h8 h1 r hr r0 w hw w0 c1 c2 c3 c4 A B C E P1 P2 P3 P4
  exact ⟨f, P, _, _, a, off K O D k e c0 z00 c1 c2 c3 A B C P1 P2 P3, F, mode K O D (k + 1) h1 q hD c1 c2 c3 c0 A B C Z P1 P2 P3 P0, n0, l, u⟩

include e hg h8 hD z00 in
/-- **the determinant of the box with any four phases** -/
theorem cube (h1 : O.le K.zero K.one) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (w : R)
    (hw : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) w = K.one) (w0 : O.le K.zero w) (c1 c2 c3 c4 : Nat → Nat → R) (A B C E : Nat → R)
    (P0 : Ph K O D (k + 1) c0 Z)
    (P1 : Ph K O D (k + 1) c1 A) (P2 : Ph K O D (k + 1) c2 B) (P3 : Ph K O D (k + 1) c3 C) (P4 : Ph K O D (k + 1) c4 E)
    (w2 w3 w4 : R) (i2 : K.mul (zz K c1 c2 c3 c0 D) w2 = K.one) (i3 : K.mul (zz K c1 c2 c0 c0 D) w3 = K.one) (i4 : K.mul (zz K c1 c0 c0 c0 D) w4 = K.one)
    (w20 : O.le K.zero w2) (w30 : O.le K.zero w3) (w40 : O.le K.zero w4) :
    La K O (K.mul (K.mul (cN K 6) (vv K)) (K.mul (K.mul (cN K 6) (vv K)) (K.mul (K.mul (cN K 6) (vv K)) (cN K 6))))
      (K.mul (ca K p) (K.mul (ca K p) (K.mul (ca K p) (ca K p))))
      (K.mul (K.mul (K.mul (cN K 6) (vv K)) (cb K p)) (K.mul (K.mul (K.mul (cN K 6) (vv K)) (cb K p)) (K.mul (K.mul (K.mul (cN K 6) (vv K)) (cb K p)) (K.mul (vv K) (cb K p)))))
      (zz K c1 c2 c3 c4 D) (WW K (K.add (fo K) (fo K)) c1 c2 c3 c4 D) (NN K Z Z Z D k) := by
  have R1 := rd K O D q k p g hD e hg h8 c0 Z z00 h1 r hr r0 w hw w0 c1 c2 c3 c4 A B C E P0 P1 P2 P3 P4
  have R2 := rd K O D q k p g hD e hg h8 c0 Z z00 h1 r hr r0 w hw w0 c1 c2 c0 c3 A B Z C P0 P1 P2 P0 P3
  have R3 := rd K O D q k p g hD e hg h8 c0 Z z00 h1 r hr r0 w hw w0 c1 c0 c0 c2 A Z Z B P0 P1 P0 P0 P2
  obtain ⟨f, P, a, F, n0, l, u⟩ := pair K O D q k p g hD e hg h8 h1 r hr r0 w hw w0 c0 c0 c0 c1 Z Z Z A P0 P0 P0 P1
  have z3 : zz K c1 c2 c0 c3 D = zz K c1 c2 c3 c0 D := by
    unfold zz
    lib_ring
  have z2 : zz K c1 c0 c0 c2 D = zz K c1 c2 c0 c0 D := by
    unfold zz
    lib_ring
  have z1 : zz K c0 c0 c0 c1 D = zz K c1 c0 c0 c0 D := by
    unfold zz
    lib_ring
  rw [z3, ← TwRead.rd3 K _ c1 c2 c3 c0 D P3.cs P0.cs] at R2
  rw [z2, ← TwRead.rd2 K _ c1 c2 c0 c0 D P2.cs P0.cs] at R3
  rw [← TwRead.rd1 K _ c1 c0 c0 c0 D P1.cs P0.cs] at a
  rw [z1] at F
  rw [a] at R3
  have v0 : O.le K.zero (vv K) := by
    have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
    have f0 : O.le K.zero (fo K) := nn_add K O _ _ t0 t0
    exact nn_add K O _ _ (O.mul_nonneg _ _ t0 (O.mul_nonneg _ _ f0 f0)) f0
  have cn := SU2CharExp.cN_nn K O h1
  have a0 : O.le K.zero (ca K p) := pw_nn K O h1 _ (cn 3) _
  have b0 : O.le K.zero (cb K p) := O.mul_nonneg _ _ (pw_nn K O h1 _ (cn 16) _) (pw_nn K O h1 _ (nn_add K O _ _ h1 (O.mul_nonneg _ _ (cn (p + 1)) (cn (p + 1)))) _)
  have y0 : ∀ c s, Ph K O D (k + 1) c s → O.le K.zero (yD K c D) := fun c s P => yy_nn K O h1 _ (lo_nn K O D (k + 1) c s P) D
  have s0 : ∀ a b c d, O.le K.zero (yD K a D) → O.le K.zero (yD K b D) → O.le K.zero (yD K c D) → O.le K.zero (yD K d D) → O.le K.zero (zz K a b c d D) :=
    fun a b c d x y z t => nn_add K O _ _ (nn_add K O _ _ x (nn_add K O _ _ y z)) t
  have n1 := y0 c1 A P1
  have n2 := y0 c2 B P2
  have n3 := y0 c3 C P3
  have nz := y0 c0 Z P0
  exact TwChain.four K O (cN K 6) (vv K) (ca K p) (cb K p) (cn 6) v0 a0 b0 _ _ _ _ _ _ _ f P _ w2 w3 w4 (s0 _ _ _ _ n1 n2 n3 (y0 c4 E P4))
    (s0 _ _ _ _ n1 n2 n3 nz) (s0 _ _ _ _ n1 n2 nz nz) i2 i3 i4 w20 w30 w40 R1 R2 R3 F n0 l u
end

end TwCube
#print axioms TwCube.p2
#print axioms TwCube.tt_c
#print axioms TwCube.yy_ad
#print axioms TwCube.yy_mo
#print axioms TwCube.tw_1
#print axioms TwCube.fo_1
#print axioms TwCube.d2
#print axioms TwCube.two_up
#print axioms TwCube.dt_big
#print axioms TwCube.lower
#print axioms TwCube.lo_nn
#print axioms TwCube.ph_t
#print axioms TwCube.ph_4
#print axioms TwCube.mode
#print axioms TwCube.sh_nn
#print axioms TwCube.pair
#print axioms TwCube.off
#print axioms TwCube.rd
#print axioms TwCube.cube
