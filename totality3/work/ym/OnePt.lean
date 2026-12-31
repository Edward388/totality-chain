/-
  ym/OnePt — T45, CL1-b3 (Band0, region of BandP, step 47m-15ac): the numbers of ym/NearDir from the powers of one point.
  g is a rational point of the unit circle, 2^L is its number of steps to near − 1.  a = g^m and b = g^N with N = 2 M, m ≤ M, 2 h N = 2^L.
    pos      if Re g^(2^i) > 0 for i < L then A Re g^n + B Im g^n ≥ 0 for all n ≤ 2^L as soon as it is so at n = 0 and n = 2^L: by halving
    drn      **the numbers s_k = 2 Im (a b^k) satisfy ym/NearDir.Drn**, if moreover Im g^(2^(L−1)) ≥ 3/4
  So the masses of the modes of ym/PowTree have the lower bounds of ym/TwMass.  That such a point g exists is not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PowTree
import ym.NearDir
import ym.ArcHalf
import ym.ActLog

namespace OnePt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open PowTree
open NumSys (nj)

def uu (A B : Q) (z : Q × Q) : Q := ratR.add (ratR.mul A z.1) (ratR.mul B z.2)

theorem par : ∀ n : Nat, ∃ k, n = k + k ∨ n = k + k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => by
    obtain ⟨k, e⟩ := par n
    cases e with
    | inl e => exact ⟨k, Or.inr (congrArg Nat.succ e)⟩
    | inr e => exact ⟨k + 1, Or.inl (by
        rw [e]
        lib_nat)⟩

theorem stp (g z : Q × Q) (h : C1 g) (A B : Q) : ratR.mul (ratR.add g.1 g.1) (uu A B (cm g z)) = ratR.add (uu A B z) (uu A B (cm g (cm g z))) := by
  unfold C1 at h
  have q : ratR.add (ratR.mul (ratR.add g.1 g.1) (uu A B (cm g z))) (ratR.neg (ratR.add (uu A B z) (uu A B (cm g (cm g z))))) =
      ratR.mul (ratR.add (ratR.add (ratR.mul g.1 g.1) (ratR.mul g.2 g.2)) (ratR.neg ratR.one)) (uu A B z) := by
    unfold uu cm
    dsimp only
    lib_ring
  rw [h] at q
  exact TwCirc.eq_of_sub _ _ (q.trans (by lib_ring))

/-- **the sign of a combination on the whole arc** -/
theorem pos (A B : Q) (A0 : ratO.le ratR.zero A) : ∀ (L : Nat) (g : Q × Q), C1 g → (∀ i, i < L → YMChain.Pos ratR ratO (dq i g).1) → ratO.le ratR.zero (uu A B (dq L g)) →
    ∀ n, n ≤ nj L 1 → ratO.le ratR.zero (uu A B (cp g n))
  | 0, g, _, _, hL, n, hn => by
    cases n with
    | zero =>
      show ratO.le ratR.zero (ratR.add (ratR.mul A ratR.one) (ratR.mul B ratR.zero))
      rw [show ratR.add (ratR.mul A ratR.one) (ratR.mul B ratR.zero) = A from by lib_ring]
      exact A0
    | succ n =>
      have e : n = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ hn) (Nat.zero_le n)
      rw [e]
      show ratO.le ratR.zero (uu A B (cm g (ratR.one, ratR.zero)))
      rw [cm_1]
      exact hL
  | L + 1, g, hg, hp, hL, n, hn => by
    have i := pos A B A0 L (sq g) (c1_s g hg) (fun i hi => by
      rw [dq_s]
      exact hp (i + 1) (Nat.succ_lt_succ hi)) (by
      rw [dq_s]
      exact hL)
    have ev : ∀ k, k ≤ nj L 1 → ratO.le ratR.zero (uu A B (cp g (k + k))) := fun k hk => by
      rw [← cp_s]
      exact i k hk
    have hn' : n ≤ nj L 1 + nj L 1 := hn
    obtain ⟨k, e⟩ := par n
    cases e with
    | inl e =>
      rw [e] at hn' ⊢
      exact ev k (ArcHalf.half_le _ _ hn')
    | inr e =>
      rw [e] at hn' ⊢
      have k1 := ArcHalf.half_lt _ _ hn'
      have a := ev k (Nat.le_of_succ_le k1)
      have b := ev (k + 1) k1
      have e2 : k + 1 + (k + 1) = k + k + 1 + 1 := by lib_nat
      rw [e2] at b
      have s := stp g (cp g (k + k)) hg A B
      have p : YMChain.Pos ratR ratO (dq 0 g).1 := hp 0 (Nat.succ_pos L)
      have p2 : YMChain.Pos ratR ratO (ratR.add g.1 g.1) := ⟨nn_add ratR ratO _ _ p.1 p.1, fun z => p.2 (ratO.le_antisymm _ _ (of_cert ratR ratO _ _ _ p.1 (by
        show ratR.add ratR.zero (ratR.neg g.1) = g.1
        have w : ratR.add ratR.zero (ratR.neg g.1) = ratR.add g.1 (ratR.neg (ratR.add g.1 g.1)) := by lib_ring
        rw [w, z]
        lib_ring)) p.1)⟩
      refine B3Box.cancelN ratR ratO (ratR.add g.1 g.1) _ _ p2 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_)
      show _ = ratR.add (uu A B (cp g (k + k))) (uu A B (cm g (cm g (cp g (k + k)))))
      rw [← s]
      show _ = ratR.mul (ratR.add g.1 g.1) (uu A B (cp g (k + k + 1)))
      generalize uu A B (cp g (k + k + 1)) = x
      lib_ring

/-! ## powers -/

theorem dq_cp (g : Q × Q) : ∀ L, dq L g = cp g (nj L 1)
  | 0 => (cm_1 g).symm
  | L + 1 => by
    show sq (dq L g) = cp g (nj L 1 + nj L 1)
    rw [dq_cp g L, cp_a, sq_cm]

theorem cp_mul (g : Q × Q) (N : Nat) : ∀ k, cp (cp g N) k = cp g (k * N)
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | k + 1 => by
    have e : (k + 1) * N = N + k * N := by lib_nat
    rw [e]
    show cm (cp g N) (cp (cp g N) k) = cp g (N + k * N)
    rw [cp_mul g N k, cp_a g (k * N) N]

theorem nj_mul : ∀ (j V : Nat), nj j V = nj j 1 * V
  | 0, V => by
    show V = 1 * V
    lib_nat
  | j + 1, V => by
    show nj j V + nj j V = (nj j 1 + nj j 1) * V
    rw [nj_mul j V]
    lib_nat

theorem nj_nj : ∀ (i j : Nat), nj i (nj j 1) = nj (i + j) 1
  | 0, j => by
    rw [Nat.zero_add]
    rfl
  | i + 1, j => by
    have e : i + 1 + j = (i + j) + 1 := by lib_nat
    rw [e]
    show nj i (nj j 1) + nj i (nj j 1) = nj (i + j) 1 + nj (i + j) 1
    rw [nj_nj i j]

theorem nj_1 : ∀ j, 1 ≤ nj j 1
  | 0 => Nat.le_refl 1
  | j + 1 => Nat.le_trans (nj_1 j) (Nat.le_add_right _ _)

/-- the point g for L + 1 halvings -/
def Good (L : Nat) (g : Q × Q) : Prop := C1 g ∧ (∀ i, i < L + 1 → YMChain.Pos ratR ratO (dq i g).1) ∧ ratO.le ratR.zero (dq L g).2 ∧ ratO.le (SU2Char.cN ratR 3) (ratR.mul (SU2Char.cN ratR 4) (dq L g).2)

theorem im0 (L : Nat) (g : Q × Q) (h : Good L g) (n : Nat) (hn : n ≤ nj (L + 1) 1) : ratO.le ratR.zero (cp g n).2 := by
  have o1 := GaussPos.one_nn ratR ratO
  have e : ∀ z : Q × Q, uu ratR.zero ratR.one z = z.2 := fun z => by
    unfold uu
    lib_ring
  have a := pos ratR.zero ratR.one (ratO.le_refl _) (L + 1) g h.1 h.2.1 (by
    rw [e]
    exact ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 o1) (ratO.mul_nonneg _ _ (h.2.1 L (Nat.lt_succ_self L)).1 h.2.2.1)) n hn
  rw [e] at a
  exact a

theorem re0 (L : Nat) (g : Q × Q) (h : Good L g) (n : Nat) (hn : n ≤ nj L 1) : ratO.le ratR.zero (cp g n).1 := by
  have e : ∀ z : Q × Q, uu ratR.one ratR.zero z = z.1 := fun z => by
    unfold uu
    lib_ring
  have a := pos ratR.one ratR.zero (GaussPos.one_nn ratR ratO) L g h.1 (fun i hi => h.2.1 i (Nat.lt_succ_of_lt hi)) (by
    rw [e]
    exact (h.2.1 L (Nat.lt_succ_self L)).1) n hn
  rw [e] at a
  exact a

/-- 1 ≤ x if 1 ≤ x² and x ≥ 0 -/
theorem ge1 (x : Q) (h : ratO.le ratR.zero x) (h2 : ratO.le ratR.one (ratR.mul x x)) : ratO.le ratR.one x := by
  cases ratO.le_total ratR.one x with
  | inl a => exact a
  | inr a =>
    have b := ratO.mul_nonneg _ _ h (to_sub ratR ratO _ _ a)
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h2) b) (by lib_ring)

set_option maxHeartbeats 1000000 in
/-- **the numbers of a direction** -/
theorem drn (j e m : Nat) (g : Q × Q) (h : Good (j + (e + 1)) g) (hm : m ≤ nj e 1) :
    NearDir.Drn ratR ratO (nj j 1) (sk (cp g m) (cp g (nj (e + 1) 1))) := by
  have o1 := GaussPos.one_nn ratR ratO
  have t0 := nn_add ratR ratO _ _ o1 o1
  have es : ∀ k, sk (cp g m) (cp g (nj (e + 1) 1)) k = ratR.mul (ratR.add ratR.one ratR.one) (cp g (m + k * nj (e + 1) 1)).2 := fun k => by
    unfold sk
    rw [cp_mul, ← cp_a]
  have hP : nj j 1 * nj (e + 1) 1 = nj (j + (e + 1)) 1 := by rw [← nj_mul, nj_nj]
  have hN : nj (e + 1) 1 = nj e 1 + nj e 1 := rfl
  have hPP : nj (j + (e + 1) + 1) 1 = nj j 1 * nj (e + 1) 1 + nj j 1 * nj (e + 1) 1 := by
    rw [hP]
    rfl
  have c1b := c1_p g h.1 (nj (e + 1) 1)
  have NP : nj (e + 1) 1 ≤ nj (j + (e + 1)) 1 := by
    rw [← hP]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ (nj_1 j))
    lib_nat
  -- the index of k < 2h, with half a step more
  have ix : ∀ k, k < nj j 1 + nj j 1 → m + k * nj (e + 1) 1 + nj e 1 ≤ nj (j + (e + 1) + 1) 1 := fun k hk => by
    have a : (k + 1) * nj (e + 1) 1 ≤ (nj j 1 + nj j 1) * nj (e + 1) 1 := Nat.mul_le_mul_right _ hk
    have b : (nj j 1 + nj j 1) * nj (e + 1) 1 = nj (j + (e + 1) + 1) 1 := by
      rw [hPP]
      lib_nat
    rw [← b]
    refine Nat.le_trans ?_ a
    have c : (k + 1) * nj (e + 1) 1 = nj e 1 + k * nj (e + 1) 1 + nj e 1 := by
      rw [show (k + 1) * nj (e + 1) 1 = nj (e + 1) 1 + k * nj (e + 1) 1 from by lib_nat]
      show nj e 1 + nj e 1 + k * nj (e + 1) 1 = _
      lib_nat
    rw [c]
    exact Nat.add_le_add_right (Nat.add_le_add_right hm _) _
  refine ⟨⟨ratR.mul (ratR.add ratR.one ratR.one) (cp g (nj (e + 1) 1)).1, ?_, fun k => PowTree.rec _ _ c1b k⟩, fun k hk => ?_, fun c hc => ?_, ?_⟩
  · have a := (co1 _ _ c1b).1
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ a)) ?_
    unfold GaussLoss.tw
    lib_ring
  · rw [es]
    exact ratO.mul_nonneg _ _ t0 (im0 _ g h _ (Nat.le_trans (Nat.le_add_right _ _) (ix k hk)))
  · have lt : nj j 1 + c < nj j 1 + nj j 1 := Nat.add_lt_add_left (by
      rw [← hc]
      exact Nat.lt_succ_self c) _
    have i1 := im0 _ g h _ (ix (nj j 1 + c) lt)
    have r1 := re0 _ g h (nj e 1) (Nat.le_trans (Nat.le_add_right _ _) NP)
    rw [es, es]
    have e2 : m + (nj j 1 + nj j 1) * nj (e + 1) 1 = nj e 1 + (nj e 1 + (m + (nj j 1 + c) * nj (e + 1) 1)) := by
      have x : nj j 1 + nj j 1 = nj j 1 + c + 1 := by
        rw [← hc]
        lib_nat
      rw [x, show (nj j 1 + c + 1) * nj (e + 1) 1 = nj (e + 1) 1 + (nj j 1 + c) * nj (e + 1) 1 from by lib_nat]
      show m + (nj e 1 + nj e 1 + (nj j 1 + c) * nj (e + 1) 1) = _
      lib_nat
    rw [Nat.add_comm (m + (nj j 1 + c) * nj (e + 1) 1) (nj e 1)] at i1
    rw [e2]
    generalize m + (nj j 1 + c) * nj (e + 1) 1 = n at i1 ⊢
    rw [cp_a g (nj e 1 + n) (nj e 1), cp_a g n (nj e 1)]
    rw [cp_a g n (nj e 1)] at i1
    have s := stp (cp g (nj e 1)) (cp g n) (c1_p g h.1 _) ratR.zero ratR.one
    have u : ∀ z : Q × Q, uu ratR.zero ratR.one z = z.2 := fun z => by
      unfold uu
      lib_ring
    rw [u, u, u] at s
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ t0 (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ r1 r1) i1)) ?_
    rw [s]
    lib_ring
  · -- s_h ≥ 1
    have a0 := im0 _ g h (m + nj j 1 * nj (e + 1) 1) (Nat.le_trans (Nat.le_add_right _ _) (ix (nj j 1) (Nat.lt_add_of_pos_right (nj_1 j))))
    have m1 : m ≤ nj (j + (e + 1)) 1 := Nat.le_trans hm (Nat.le_trans (Nat.le_add_right _ _) NP)
    have r1 := re0 _ g h m m1
    have r2 := re0 _ g h (m + m) (Nat.le_trans (Nat.add_le_add hm hm) NP)
    have i1 := im0 _ g h m (Nat.le_trans m1 (Nat.le_add_right _ _))
    have q0 := (h.2.1 (j + (e + 1)) (Nat.lt_succ_self _)).1
    have q1 := h.2.2.1
    have q2 := h.2.2.2
    have cm1 := c1_p g h.1 m
    rw [cp_a, ← sq_cm] at r2
    rw [es]
    have x : cp g (m + nj j 1 * nj (e + 1) 1) = cm (cp g m) (dq (j + (e + 1)) g) := by rw [cp_a, hP, dq_cp]
    rw [x] at a0 ⊢
    refine ge1 _ (ratO.mul_nonneg _ _ t0 a0) ?_
    generalize dq (j + (e + 1)) g = y at q0 q1 q2 a0 ⊢
    generalize cp g m = z at r1 r2 i1 cm1 a0 ⊢
    -- 2 Re z² ≥ 1
    have w : ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul z.1 z.1)) := by
      unfold C1 at cm1
      have r2' : ratO.le ratR.zero (ratR.add (ratR.mul z.1 z.1) (ratR.neg (ratR.mul z.2 z.2))) := r2
      have q : ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul z.1 z.1)) (ratR.neg (ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2))) = ratR.add (ratR.mul z.1 z.1) (ratR.neg (ratR.mul z.2 z.2)) := by lib_ring
      rw [cm1] at q
      exact of_cert ratR ratO _ _ _ r2' q
    -- 2 (Im y)² ≥ 1
    have q3 : ratO.le ratR.zero (ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) y.2) (ratR.neg (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) := to_sub ratR ratO _ _ q2
    have w2 : ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul y.2 y.2)) := by
      have n8 := ActLog.cN_pos 8 (Nat.succ_le_succ (Nat.zero_le 7))
      have d := nn_add ratR ratO _ _ q3 q3
      have d6 := nn_add ratR ratO _ _ d (nn_add ratR ratO _ _ d d)
      refine B3Box.cancelN ratR ratO (SU2Char.cN ratR 8) _ _ n8 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ q3 q3) (nn_add ratR ratO _ _ d6 o1)) ?_)
      show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul y.2 y.2)))
        (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))) ratR.one)) = _
      generalize y.2 = t
      lib_ring
    have u0 := ratO.mul_nonneg _ _ r1 q1
    have v0 := ratO.mul_nonneg _ _ i1 q0
    have p1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 (TwistGap.sq0 ratR ratO y.2)) (to_sub ratR ratO _ _ w)
    have p2 := ratO.mul_nonneg _ _ v0 v0
    have p3 := ratO.mul_nonneg _ _ u0 v0
    have p4 := nn_add ratR ratO _ _ p2 (nn_add ratR ratO _ _ p3 p3)
    have p5 := nn_add ratR ratO _ _ p4 p4
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p5 p5) (nn_add ratR ratO _ _ p1 (to_sub ratR ratO _ _ w2))) ?_
    show ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul z.1 y.2) (ratR.mul z.2 y.1))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul z.1 y.2) (ratR.mul z.2 y.1)))) (ratR.neg ratR.one) = _
    lib_ring

end OnePt
#print axioms OnePt.par
#print axioms OnePt.stp
#print axioms OnePt.pos
#print axioms OnePt.dq_cp
#print axioms OnePt.cp_mul
#print axioms OnePt.nj_mul
#print axioms OnePt.nj_nj
#print axioms OnePt.nj_1
#print axioms OnePt.im0
#print axioms OnePt.re0
#print axioms OnePt.ge1
#print axioms OnePt.drn
