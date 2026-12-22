/-
  ym/VGoodMul — T45, MK-dec D3': the class of v-good lists is stable under multiplication by 1 + t·chi_1, 0 < t ≤ 1.
  With x' = x + t·y, y = chi_1 x, and the pair minors D(u,v) = x_u y_v - x_v y_u ≥ 0 (VGoodPair) the VV expression of x' is
    (1 - t²) D(m,m+1) + t [D(m-1,m+1) + D(m,m+2)] + t² [D(m-1,m+2) + D(m-1,m) + D(m+1,m+2)].
    dp_nn      D(u, u+k+1) ≥ 0 at every index (also beyond the length)
    good_mul   mulT t X is v-good, one entry longer than X
    anon_mul   a_n = x_n/(n+1) nonincreasing is kept as well
    lr_mul     X ≼_LR mulT t X at every level
    good_pow   both properties for (1 + t·chi_1)^N X, every N
  So every list (1 + t·chi_1)^N X with X v-good can serve as a reference in FlowCmp.mk_cmp.
  Lean 4 core only, no axioms.
-/
import ym.VGoodPair
import ym.FlowAll

namespace VGoodMul

open YMChain SU2Char HeatPair MigdalCone LinkIntegral VGoodPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_of (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl a)
  rw [show K.add K.zero a = a by lib_ring, show K.add (K.add b (K.neg a)) a = b by lib_ring] at s
  exact s

theorem yv_nn (X : List R) (hg : L1Full.Good K O X) : ∀ u, O.le K.zero (yv K X u)
  | 0 => hg.1 1
  | u + 1 => TopLC.add_nn K O _ _ (hg.1 u) (hg.1 (u + 2))

/-- **pair minors at every index** -/
theorem dp_nn (X : List R) (hg : L1Full.Good K O X) (u k : Nat) : O.le K.zero (dp K X u (u + k + 1)) := by
  cases Nat.lt_or_ge X.length (u + k + 1) with
  | inl h =>
    have e : dp K X u (u + k + 1) = K.mul (co K X u) (yv K X (u + k + 1)) := by
      unfold dp
      rw [HeatLR.co_out K X (u + k + 1) (Nat.le_of_lt h)]
      lib_ring
    rw [e]
    exact O.mul_nonneg _ _ (hg.1 u) (yv_nn K O X hg _)
  | inr h => exact pair_nn K O X hg k u h

/-- the coefficient of (1 + t·chi_1) x -/
def mc (t : R) (X : List R) (n : Nat) : R := K.add (co K X n) (K.mul t (yv K X n))

/-- the list of (1 + t·chi_1) x -/
def mulT (t : R) (X : List R) : List R := ListRow.listF (mc K t X) 0 (X.length + 1)

theorem len_mulT (t : R) (X : List R) : (mulT K t X).length = X.length + 1 := OneStep.len_listF _ _ _

theorem co_mulT (t : R) (X : List R) (j : Nat) : co K (mulT K t X) j = mc K t X j := by
  cases Nat.lt_or_ge j (X.length + 1) with
  | inl h => unfold mulT; rw [ListRow.co_listF K _ _ 0 j h, Nat.zero_add]
  | inr h =>
    rw [HeatLR.co_out K (mulT K t X) j (by rw [len_mulT]; exact h)]
    cases j with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ i =>
      have hi : X.length ≤ i := Nat.le_of_succ_le_succ h
      show K.zero = K.add (co K X (i + 1)) (K.mul t (K.add (co K X i) (co K X (i + 2))))
      rw [HeatLR.co_out K X i hi, HeatLR.co_out K X (i + 1) (Nat.le_succ_of_le hi),
        HeatLR.co_out K X (i + 2) (Nat.le_succ_of_le (Nat.le_succ_of_le hi))]
      lib_ring

theorem mc_nn (X : List R) (hg : L1Full.Good K O X) (t : R) (ht : O.le K.zero t) (n : Nat) : O.le K.zero (mc K t X n) :=
  TopLC.add_nn K O _ _ (hg.1 n) (O.mul_nonneg _ _ ht (yv_nn K O X hg n))

/-- 0 ≤ 1 - t² for 0 ≤ t ≤ 1 -/
theorem one_sub_sq (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (ht1 : O.le K.zero (K.add K.one (K.neg t))) :
    O.le K.zero (K.add K.one (K.neg (K.mul t t))) := by
  have h := O.mul_nonneg _ _ ht1 (TopLC.add_nn K O _ _ h1 ht)
  rw [show K.mul (K.add K.one (K.neg t)) (K.add K.one t) = K.add K.one (K.neg (K.mul t t)) by lib_ring] at h
  exact h

/-- the VV inequality of x', written with x_{m-1}, ..., x_{m+3} = a, b, c, d, e and y_{m-1} = z -/
theorem vv_core (h1 : O.le K.zero K.one) (z a b c d e t : R) (ht : O.le K.zero t) (ht1 : O.le K.zero (K.add K.one (K.neg t)))
    (d01 : O.le K.zero (K.add (K.mul b (K.add b d)) (K.neg (K.mul c (K.add a c)))))
    (dm1 : O.le K.zero (K.add (K.mul a (K.add b d)) (K.neg (K.mul c z))))
    (d02 : O.le K.zero (K.add (K.mul b (K.add c e)) (K.neg (K.mul d (K.add a c)))))
    (dm2 : O.le K.zero (K.add (K.mul a (K.add c e)) (K.neg (K.mul d z))))
    (dm0 : O.le K.zero (K.add (K.mul a (K.add a c)) (K.neg (K.mul b z))))
    (d12 : O.le K.zero (K.add (K.mul c (K.add c e)) (K.neg (K.mul d (K.add b d))))) :
    O.le (K.mul (K.add (K.add a (K.mul t z)) (K.add c (K.mul t (K.add b d)))) (K.add c (K.mul t (K.add b d))))
      (K.mul (K.add (K.add b (K.mul t (K.add a c))) (K.add d (K.mul t (K.add c e)))) (K.add b (K.mul t (K.add a c)))) := by
  apply le_of K O
  have p0 := O.mul_nonneg _ _ (one_sub_sq K O h1 t ht ht1) d01
  have p1 := O.mul_nonneg _ _ ht (TopLC.add_nn K O _ _ dm1 d02)
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ht ht) (TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ dm2 dm0) d12)
  refine O.le_trans _ _ _ (TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ p0 p1) p2) (TripleE.le_of_eq' K O _ _ ?_)
  lib_ring

/-- the base condition of x', with x_0, ..., x_3 = b, c, d, e -/
theorem base_core (h1 : O.le K.zero K.one) (b c d e t : R) (ht : O.le K.zero t) (ht1 : O.le K.zero (K.add K.one (K.neg t)))
    (d01 : O.le K.zero (K.add (K.mul b (K.add b d)) (K.neg (K.mul c c))))
    (d02 : O.le K.zero (K.add (K.mul b (K.add c e)) (K.neg (K.mul d c))))
    (d12 : O.le K.zero (K.add (K.mul c (K.add c e)) (K.neg (K.mul d (K.add b d))))) :
    O.le (K.mul (K.add c (K.mul t (K.add b d))) (K.add c (K.mul t (K.add b d))))
      (K.mul (K.add (K.add b (K.mul t c)) (K.add d (K.mul t (K.add c e)))) (K.add b (K.mul t c))) := by
  apply le_of K O
  have p0 := O.mul_nonneg _ _ (one_sub_sq K O h1 t ht ht1) d01
  have p1 := O.mul_nonneg _ _ ht d02
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ht ht) d12
  refine O.le_trans _ _ _ (TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ p0 p1) p2) (TripleE.le_of_eq' K O _ _ ?_)
  lib_ring

theorem mc_ne (X : List R) (hg : L1Full.Good K O X) (hl : 0 < X.length) (t : R) (ht : YMChain.Pos K O t) (j : Nat)
    (hj : j < X.length + 1) : mc K t X j ≠ K.zero := by
  cases Nat.lt_or_ge j X.length with
  | inl h =>
    intro e
    refine DiagRho.add_ne K O (K.mul t (yv K X j)) (co K X j) (O.mul_nonneg _ _ ht.1 (yv_nn K O X hg j)) (hg.1 j) (hg.2.1 j h) ?_
    exact Eq.trans (by unfold mc; lib_ring) e
  | inr h =>
    cases j with
    | zero => exact absurd hl (Nat.not_lt.mpr h)
    | succ i =>
      have hi : i < X.length := Nat.lt_of_succ_lt_succ hj
      have yp : YMChain.Pos K O (K.add (co K X (i + 2)) (co K X i)) :=
        ⟨TopLC.add_nn K O _ _ (hg.1 _) (hg.1 _), DiagRho.add_ne K O _ _ (hg.1 _) (hg.1 _) (hg.2.1 i hi)⟩
      have q := B2Box.pos_mul K O _ _ ht yp
      intro e
      refine DiagRho.add_ne K O (co K X (i + 1)) _ (hg.1 _) q.1 q.2 ?_
      refine Eq.trans ?_ e
      show _ = K.add (co K X (i + 1)) (K.mul t (K.add (co K X i) (co K X (i + 2))))
      lib_ring

/-- **(1 + t·chi_1) X is v-good** when X is (0 < t ≤ 1) -/
theorem good_mul (h1 : O.le K.zero K.one) (X : List R) (hg : L1Full.Good K O X) (hl : 0 < X.length) (t : R)
    (ht : YMChain.Pos K O t) (ht1 : O.le K.zero (K.add K.one (K.neg t))) : L1Full.Good K O (mulT K t X) := by
  refine ⟨fun j => ?_, fun j hj => ?_, fun m => ?_, ?_⟩
  · rw [co_mulT]; exact mc_nn K O X hg t ht.1 j
  · rw [co_mulT]; exact mc_ne K O X hg hl t ht j (by rw [len_mulT] at hj; exact hj)
  · unfold HalfRatio.VV
    rw [co_mulT, co_mulT, co_mulT, co_mulT]
    exact vv_core K O h1 (yv K X m) (co K X m) (co K X (m + 1)) (co K X (m + 2)) (co K X (m + 3)) (co K X (m + 4)) t ht.1 ht1
      (dp_nn K O X hg (m + 1) 0) (dp_nn K O X hg m 1) (dp_nn K O X hg (m + 1) 1) (dp_nn K O X hg m 2) (dp_nn K O X hg m 0)
      (dp_nn K O X hg (m + 2) 0)
  · rw [co_mulT, co_mulT, co_mulT]
    exact base_core K O h1 (co K X 0) (co K X 1) (co K X 2) (co K X 3) t ht.1 ht1
      (dp_nn K O X hg 0 0) (dp_nn K O X hg 0 1) (dp_nn K O X hg 1 0)

/-- **X ≼_LR (1 + t·chi_1) X** at every level -/
theorem lr_mul (X : List R) (hg : L1Full.Good K O X) (t : R) (ht : O.le K.zero t) (n : Nat) :
    O.le (K.mul (co K X (n + 1)) (co K (mulT K t X) n)) (K.mul (co K X n) (co K (mulT K t X) (n + 1))) := by
  rw [co_mulT, co_mulT]
  apply le_of K O
  have p : O.le K.zero (K.mul t (dp K X n (n + 1))) := O.mul_nonneg _ _ ht (dp_nn K O X hg n 0)
  refine O.le_trans _ _ _ p (TripleE.le_of_eq' K O _ _ ?_)
  unfold dp mc
  lib_ring

/-- the step for a_n = x_n/(n+1), with x_{k-1}, ..., x_{k+2} = a, b, c, d and n = k -/
theorem anon_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n a b c d t : R) (hn : O.le K.zero n) (ht : O.le K.zero t)
    (ht1 : O.le K.zero (K.add K.one (K.neg t)))
    (am : O.le (K.mul b n) (K.mul a (K.add n K.one)))
    (a0 : O.le (K.mul c (K.add n K.one)) (K.mul b (K.add (K.add n K.one) K.one)))
    (ap : O.le (K.mul d (K.add (K.add n K.one) K.one)) (K.mul c (K.add (K.add (K.add n K.one) K.one) K.one))) :
    O.le (K.mul (K.add c (K.mul t (K.add b d))) (K.add n K.one))
      (K.mul (K.add b (K.mul t (K.add a c))) (K.add (K.add n K.one) K.one)) := by
  have sm := HeatV.sub_nn K O _ _ am
  have s0 := HeatV.sub_nn K O _ _ a0
  have sp := HeatV.sub_nn K O _ _ ap
  have n1 : YMChain.Pos K O (K.add n K.one) := ⟨TopLC.add_nn K O _ _ hn h1, DiagRho.add_ne K O _ _ hn h1 h10⟩
  have n2 : YMChain.Pos K O (K.add (K.add n K.one) K.one) := ⟨TopLC.add_nn K O _ _ n1.1 h1, DiagRho.add_ne K O _ _ n1.1 h1 h10⟩
  have D := B2Box.pos_mul K O _ _ n1 n2
  have w : O.le K.zero (K.add (K.add (K.mul n n) (K.add (K.add n n) n)) (K.add K.one (K.neg t))) :=
    TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ (O.mul_nonneg _ _ hn hn) (TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ hn hn) hn)) ht1
  have p0 := O.mul_nonneg _ _ (TopLC.add_nn K O _ _ w h1) s0
  have p1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ht (O.mul_nonneg _ _ n2.1 n2.1)) sm
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ht (O.mul_nonneg _ _ n1.1 n1.1)) sp
  have rhs := TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ p0 p1) p2
  apply le_of K O
  apply O.pos_cancel _ _ _ D.1 D.2
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ rhs (TripleE.le_of_eq' K O _ _ ?_))
  lib_ring

/-- **a_n nonincreasing is kept** -/
theorem anon_mul (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (ha : FlowStep.ANoninc K O X) (t : R)
    (ht : O.le K.zero t) (ht1 : O.le K.zero (K.add K.one (K.neg t))) : FlowStep.ANoninc K O (mulT K t X) := by
  intro k
  rw [co_mulT, co_mulT]
  have s1 : cN K (k + 1) = K.add (cN K k) K.one := BinAlt.cN_succ K k
  have s2 : cN K (k + 2) = K.add (K.add (cN K k) K.one) K.one := by rw [← s1]; exact BinAlt.cN_succ K (k + 1)
  have s3 : cN K (k + 3) = K.add (K.add (K.add (cN K k) K.one) K.one) K.one := by rw [← s2]; exact BinAlt.cN_succ K (k + 2)
  have a0 := ha k
  have ap := ha (k + 1)
  rw [s1, s2] at a0
  rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl, s2, s3] at ap
  rw [s1, s2]
  cases k with
  | zero =>
    have am : O.le (K.mul (co K X 0) (cN K 0)) (K.mul K.zero (K.add (cN K 0) K.one)) := by
      rw [show cN K 0 = K.zero from rfl]
      exact TripleE.le_of_eq' K O _ _ (by lib_ring)
    have h := anon_core K O h1 h10 (cN K 0) K.zero (co K X 0) (co K X 1) (co K X 2) t (SU2CharExp.cN_nn K O h1 0) ht ht1 am a0 ap
    rw [K.zero_add] at h
    exact h
  | succ i =>
    have am := ha i
    rw [show cN K (i + 2) = K.add (cN K (i + 1)) K.one from BinAlt.cN_succ K (i + 1)] at am
    exact anon_core K O h1 h10 (cN K (i + 1)) (co K X i) (co K X (i + 1)) (co K X (i + 2)) (co K X (i + 3)) t
      (SU2CharExp.cN_nn K O h1 (i + 1)) ht ht1 am a0 ap

/-- (1 + t·chi_1)^N X -/
def powT (t : R) (X : List R) : Nat → List R
  | 0 => X
  | N + 1 => mulT K t (powT t X N)

theorem len_powT (t : R) (X : List R) : ∀ N, (powT K t X N).length = X.length + N
  | 0 => rfl
  | N + 1 => by show (mulT K t (powT K t X N)).length = _; rw [len_mulT, len_powT t X N]; rfl

/-- **(1 + t·chi_1)^N X is v-good with a_n nonincreasing**, for every N -/
theorem good_pow (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hg : L1Full.Good K O X)
    (ha : FlowStep.ANoninc K O X) (hl : 0 < X.length) (t : R) (ht : YMChain.Pos K O t)
    (ht1 : O.le K.zero (K.add K.one (K.neg t))) :
    ∀ N, L1Full.Good K O (powT K t X N) ∧ FlowStep.ANoninc K O (powT K t X N)
  | 0 => ⟨hg, ha⟩
  | N + 1 => by
    have ih := good_pow h1 h10 X hg ha hl t ht ht1 N
    exact ⟨good_mul K O h1 _ ih.1 (by rw [len_powT]; exact Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _)) t ht ht1,
      anon_mul K O h1 h10 _ ih.2 t ht.1 ht1⟩

end VGoodMul

#print axioms VGoodMul.yv_nn
#print axioms VGoodMul.dp_nn
#print axioms VGoodMul.co_mulT
#print axioms VGoodMul.vv_core
#print axioms VGoodMul.base_core
#print axioms VGoodMul.mc_ne
#print axioms VGoodMul.good_mul
#print axioms VGoodMul.lr_mul
#print axioms VGoodMul.anon_core
#print axioms VGoodMul.anon_mul
#print axioms VGoodMul.len_powT
#print axioms VGoodMul.good_pow
