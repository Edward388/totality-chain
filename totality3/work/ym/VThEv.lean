/-
  ym/VThEv — T45, G78m 6f-A′-2c: the alternating theta sums are small on every large box (the instance of VTh4x for the box sums).
  x = 1 − Q², 10x ≤ 1, A_N = Σ_{|c| ≤ N} Q^(c²), t_N, T'_N the sums of (−1)^c Q^(c²) and (−1)^c c² Q^(c²):
    tS_abs   |Σ (−1)^c g(c)| ≤ Σ g(c)   for g ≥ 0
    lv       the hypotheses VTh4x.Lv for the levels Q, Q², Q⁴, …, Q³²
    th_ev    **∃ M, ∀ N ≥ M:  3 ≤ A_N²·x,  729·|A_N·t_N| ≤ x⁴,  4·|A_N·T'_N| ≤ 3x²**
  Lean 4 core only, no axioms.
-/
import ym.VTailEv
import ym.DiagRho

namespace VThEv

open YMChain LinkIntegral SU2Char VTh4x ThetaBound3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- Q^(2^i) -/
def ys (Q : R) : Nat → R
  | 0 => Q
  | i + 1 => K.mul (ys Q i) (ys Q i)

def zs (Q : R) (i : Nat) : R := cond (Nat.beq i 4) K.one (K.add K.one (K.neg (K.mul (ys K Q i) (ys K Q i))))

theorem yu (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) : ∀ i, O.le K.zero (ys K Q i) ∧ O.le (ys K Q i) K.one
  | 0 => ⟨hQ, hQ1⟩
  | i + 1 => sq_unit K O _ (yu Q hQ hQ1 i).1 (yu Q hQ hQ1 i).2

theorem ydec (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (i : Nat) : O.le (ys K Q (i + 1)) (ys K Q i) := by
  have u := yu K O Q hQ hQ1 i
  have m := O.mul_le_mul_right _ _ _ u.2 u.1
  rw [K.one_mul] at m
  exact m

theorem yle (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (i : Nat) : ∀ d, O.le (ys K Q (i + d)) (ys K Q i)
  | 0 => O.le_refl _
  | d + 1 => O.le_trans _ _ _ (ydec K O Q hQ hQ1 (i + d)) (yle Q hQ hQ1 i d)

/-- 1 − y² ≤ 2(1 − y) -/
theorem dd (y : R) : O.le (K.add K.one (K.neg (K.mul y y))) (K.mul (cN K 2) (K.add K.one (K.neg y))) := by
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (QuatUnit.sq_nn K O (K.add K.one (K.neg y))) (R2aAbs.leq K O _ _ ?_)
  show _ = K.add (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.neg y))) (K.neg (K.add K.one (K.neg (K.mul y y))))
  lib_ring

theorem conv (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b c d : Nat) (y : R) (h : c * (b + 1) ≤ d * a)
    (hy : O.le (cN K a) (K.mul (cN K (b + 1)) y)) : O.le (cN K c) (K.mul (cN K d) y) := by
  have p := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 d) (VHPart.le_sub K O _ _ hy)
  have q := VHPart.le_sub K O _ _ (GaussMom.cN_mono K O h1 _ _ h)
  rw [SU2CharExp.cN_mul K c, SU2CharExp.cN_mul K d a] at q
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 b)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ p q) (R2aAbs.leq K O _ _ ?_)
  generalize cN K (b + 1) = B
  generalize cN K a = A
  generalize cN K c = C
  generalize cN K d = D
  lib_ring

theorem lowsq (h1 : O.le K.zero K.one) (a b : Nat) (y : R) (hy : O.le (cN K a) (K.mul (cN K b) y)) :
    O.le (cN K (a * a)) (K.mul (cN K (b * b)) (K.mul y y)) := by
  have s := VTh3Lo.sq_mono K O _ _ (B2Box.cN_nn K O h1 a) hy
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul K b b]
  refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
  generalize cN K b = B
  lib_ring

theorem sg_cases : ∀ n, AltDiff.sg K n = K.one ∨ AltDiff.sg K n = K.neg K.one
  | 0 => Or.inl rfl
  | n + 1 => by
    show K.neg (AltDiff.sg K n) = K.one ∨ K.neg (AltDiff.sg K n) = K.neg K.one
    cases sg_cases n with
    | inl h => exact Or.inr (by rw [h])
    | inr h => exact Or.inl (by rw [h]; lib_ring)

theorem tS_abs (h1 : O.le K.zero K.one) (g : Nat → R) (hg : ∀ c, O.le K.zero (g c)) : ∀ N, B K O (AltDiff.tU K g N) (AltDiff.tS K g N)
  | 0 => ⟨O.le_trans _ _ _ (VOneCut.np_of_nn K O _ _ (hg 0) rfl) (hg 0), O.le_refl _⟩
  | N + 1 => by
    refine ThetaDBound.add_bnd K O _ _ _ _ (tS_abs h1 g hg N) (ThetaDErr2.mul_bnd K O _ _ _ (ThetaDup5.two_nn K O h1) ?_)
    have n := hg (N + 1)
    have m := VOneCut.np_of_nn K O _ _ n rfl
    cases sg_cases K (N + 1) with
    | inl h => rw [h, K.one_mul]; exact ⟨O.le_trans _ _ _ m n, O.le_refl _⟩
    | inr h =>
      rw [h, show K.mul (K.neg K.one) (g (N + 1)) = K.neg (g (N + 1)) by lib_ring]
      exact ⟨O.le_refl _, O.le_trans _ _ _ m n⟩

theorem tS_smul (g h : Nat → R) (a : R) (e : ∀ c, h c = K.mul a (g c)) : ∀ N, AltDiff.tS K h N = K.mul a (AltDiff.tS K g N)
  | 0 => e 0
  | N + 1 => by
    show K.add (AltDiff.tS K h N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (h (N + 1))))
      = K.mul a (K.add (AltDiff.tS K g N) (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (N + 1)) (g (N + 1)))))
    rw [tS_smul g h a e N, e (N + 1)]
    generalize AltDiff.tS K g N = t
    generalize AltDiff.sg K (N + 1) = s
    generalize g (N + 1) = y
    generalize AltDiff.two K = w
    lib_ring

/-- c²·y^(c²) -/
def g2 (y : R) (c : Nat) : R := K.mul (cN K (c * c)) (pwR K y (c * c))

theorem g2_V (y : R) : ∀ N, AltDiff.tU K (g2 K y) N = GaussVar.V K y N
  | 0 => by
    show K.mul K.zero (pwR K y (0 * 0)) = K.zero
    generalize pwR K y (0 * 0) = p
    lib_ring
  | N + 1 => by
    show K.add (AltDiff.tU K (g2 K y) N) (K.mul (AltDiff.two K) (K.mul (cN K ((N + 1) * (N + 1))) (pwR K y ((N + 1) * (N + 1)))))
      = K.add (GaussVar.V K y N) (K.mul (AltDiff.two K) (K.mul (K.mul (cN K (N + 1)) (cN K (N + 1))) (pwR K y ((N + 1) * (N + 1)))))
    rw [g2_V y N, SU2CharExp.cN_mul]

theorem g2_nn (h1 : O.le K.zero K.one) (y : R) (hy : O.le K.zero y) (c : Nat) : O.le K.zero (g2 K y c) :=
  O.mul_nonneg _ _ (B2Box.cN_nn K O h1 _) (ThetaDup5.pw_nn K O y hy h1 _)

theorem var_le' (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    O.le (K.mul (K.add K.one (K.neg (K.mul y y))) (AltDiff.tU K (g2 K y) N)) (th3 K y N) := by
  rw [g2_V]
  refine O.le_trans _ _ _ ?_ (GaussVar.var_le K O h1 y hy0 hy1 N)
  have p := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (N + 1)) (ThetaDup5.pw_nn K O y hy0 h1 (N * N)))
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 N) (ThetaDup5.pw_nn K O y hy0 h1 ((N + 1) * (N + 1))))
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ p (R2aAbs.leq K O _ _ ?_)
  generalize K.mul (K.add K.one (K.neg (K.mul y y))) (GaussVar.V K y N) = a
  lib_ring

/-! ## the sizes of the box errors -/

theorem nat_pow (N : Nat) : N + 1 ≤ (N + 1) * (N + 1) ∧ (N + 1) * (N + 1) ≤ (N + 1) * ((N + 1) * (N + 1))
    ∧ (N + 1) * ((N + 1) * (N + 1)) ≤ (N + 1) * (N + 1) * ((N + 1) * (N + 1)) := by
  have m1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have a := Nat.mul_le_mul (Nat.le_refl (N + 1)) m1
  rw [Nat.mul_one] at a
  have b := Nat.mul_le_mul (Nat.le_refl (N + 1)) a
  have c := Nat.mul_le_mul (Nat.le_refl (N + 1)) b
  refine ⟨a, b, ?_⟩
  rw [show (N + 1) * (N + 1) * ((N + 1) * (N + 1)) = (N + 1) * ((N + 1) * ((N + 1) * (N + 1))) by lib_nat]
  exact c

theorem nat_a (N : Nat) : (2 * N + 1) * 2 ≤ 4 * (N + 1) := by
  rw [show 4 * (N + 1) = (2 * N + 1) * 2 + 2 by lib_nat]
  exact Nat.le_add_right _ _

theorem nat_b (N : Nat) : ThetaDErr2.Mn N ≤ 4 * ((N + 1) * ((N + 1) * (N + 1))) := by
  have p := nat_pow N
  have q : N * N ≤ (N + 1) * ((N + 1) * (N + 1)) := Nat.le_trans (Nat.mul_le_mul (Nat.le_succ N) (Nat.le_succ N)) p.2.1
  have r := Nat.add_le_add (Nat.le_refl (2 * ((N + 1) * ((N + 1) * (N + 1))))) (Nat.mul_le_mul (Nat.le_refl 2) q)
  unfold ThetaDErr2.Mn
  rw [show (N + 1) * (2 * ((N + 1) * (N + 1))) = 2 * ((N + 1) * ((N + 1) * (N + 1))) by lib_nat,
    show 4 * ((N + 1) * ((N + 1) * (N + 1))) = 2 * ((N + 1) * ((N + 1) * (N + 1))) + 2 * ((N + 1) * ((N + 1) * (N + 1))) by lib_nat]
  exact r

theorem n1 (N : Nat) : (2 * N + 1) * 2 ≤ 256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) := by
  have p := nat_pow N
  exact Nat.le_trans (nat_a N) (Nat.mul_le_mul (by decide) (Nat.le_trans p.1 (Nat.le_trans p.2.1 p.2.2)))

theorem n2 (N : Nat) : (2 * N + 1) * 2 * ThetaDErr2.Mn N ≤ 256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) := by
  have a := Nat.mul_le_mul (nat_a N) (nat_b N)
  rw [show 4 * (N + 1) * (4 * ((N + 1) * ((N + 1) * (N + 1)))) = 16 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) by lib_nat] at a
  exact Nat.le_trans a (Nat.mul_le_mul (by decide) (Nat.le_refl _))

theorem two_cN : AltDiff.two K = cN K 2 := by
  show K.add K.one K.one = K.add K.one (K.add K.one K.zero)
  lib_ring

/-- a constant sum is below the tail bound -/
theorem err_le (h1 : O.le K.zero K.one) (Q y δ : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (hy : O.le K.zero y) (hyQ : O.le y Q) (N a : Nat)
    (ha : (2 * N + 1) * 2 * a ≤ 256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))))
    (hT : O.le (K.mul (cN K (256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))))) (pwR K Q (N * N))) δ) :
    O.le (K.mul (cN K (2 * N + 1)) (K.mul (AltDiff.two K) (K.mul (cN K a) (pwR K y ((N + 1) * (N + 1)))))) δ := by
  have c := VTailEv.cap K O h1 Q hQ hQ1 N _ ((N + 1) * (N + 1)) ha (Nat.mul_le_mul (Nat.le_succ N) (Nat.le_succ N))
  have m := O.mul_le_mul_right _ _ _ (VTh3Lo.mono K O h1 y Q hy hyQ ((N + 1) * (N + 1))) (B2Box.cN_nn K O h1 ((2 * N + 1) * 2 * a))
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ m (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ c hT)))
  rw [SU2CharExp.cN_mul K ((2 * N + 1) * 2) a, SU2CharExp.cN_mul K (2 * N + 1) 2, two_cN]
  generalize cN K (2 * N + 1) = u
  generalize cN K 2 = v
  generalize cN K a = w
  generalize pwR K y ((N + 1) * (N + 1)) = p
  lib_ring

section main
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)

include h1 hQ hQ1 in
/-- one duplication on the box, with the error below δ -/
theorem dupE (δ : R) (N : Nat) (hT : O.le (K.mul (cN K (256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))))) (pwR K Q (N * N))) δ) (i : Nat) :
    B K O δ (K.add (K.mul (th3 K (ys K Q i) N) (th4 K (ys K Q i) N)) (K.neg (K.mul (th4 K (ys K Q (i + 1)) N) (th4 K (ys K Q (i + 1)) N)))) := by
  have u := yu K O Q hQ hQ1 i
  have yq : O.le (ys K Q i) Q := by
    have l := yle K O Q hQ hQ1 0 i
    rw [Nat.zero_add] at l
    exact l
  obtain ⟨E, e, l, r⟩ := ThetaDup5.dup_err K O h1 (ys K Q i) u.1 u.2 N
  have hb2 : AltDiff.tS K (ThetaDup5.f2 K (ys K Q i)) N = th4 K (ys K Q (i + 1)) N :=
    ThetaBound.tS_ext K _ _ (fun c => (ThetaBound.pw_sq K (ys K Q i) (c * c)).symm) N
  rw [hb2] at e
  change K.mul (th3 K (ys K Q i) N) (th4 K (ys K Q i) N) = _ at e
  have ee : K.add (K.mul (th3 K (ys K Q i) N) (th4 K (ys K Q i) N)) (K.neg (K.mul (th4 K (ys K Q (i + 1)) N) (th4 K (ys K Q (i + 1)) N))) = E := by
    rw [e]
    generalize K.mul (th4 K (ys K Q (i + 1)) N) (th4 K (ys K Q (i + 1)) N) = a
    lib_ring
  rw [ee]
  refine b_mono K O _ _ _ ⟨l, r⟩ ?_
  rw [N0CellC.sumN_const]
  have b := err_le K O h1 Q (ys K Q i) δ hQ hQ1 u.1 yq N 1 (by rw [Nat.mul_one]; exact n1 N) hT
  rw [show K.mul (cN K 1) (pwR K (ys K Q i) ((N + 1) * (N + 1))) = pwR K (ys K Q i) ((N + 1) * (N + 1)) by
    show K.mul (K.add K.one K.zero) _ = _
    generalize pwR K (ys K Q i) ((N + 1) * (N + 1)) = p
    lib_ring] at b
  exact b

include h1 h10 hQ hQ1 in
/-- **the hypotheses of VTh4x on a box** -/
theorem lv (hx1 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one) (δ : R) (hd0 : O.le K.zero δ)
    (hd1 : O.le (K.mul (cN K 1000) δ) (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))))
    (N : Nat) (hN : 1 ≤ N) (hT : O.le (K.mul (cN K (256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))))) (pwR K Q (N * N))) δ)
    (A1 : O.le (cN K 3) (K.mul (K.mul (th3 K (ys K Q 1) N) (th3 K (ys K Q 1) N)) (K.add K.one (K.neg (K.mul (ys K Q 1) (ys K Q 1))))))
    (A2 : O.le (cN K 3) (K.mul (K.mul (th3 K (ys K Q 2) N) (th3 K (ys K Q 2) N)) (K.add K.one (K.neg (K.mul (ys K Q 2) (ys K Q 2))))))
    (A3 : O.le (cN K 3) (K.mul (K.mul (th3 K (ys K Q 3) N) (th3 K (ys K Q 3) N)) (K.add K.one (K.neg (K.mul (ys K Q 3) (ys K Q 3))))))
    (y4 : O.le (cN K 4) (K.mul (cN K 10) (ys K Q 4))) :
    Lv K O (K.add K.one (K.neg (K.mul Q Q))) δ (fun i => th3 K (ys K Q i) N) (fun i => th4 K (ys K Q i) N) (zs K Q)
      (fun i => K.add (K.mul (th3 K (ys K Q i) N) (th4 K (ys K Q i) N)) (K.neg (K.mul (th4 K (ys K Q (i + 1)) N) (th4 K (ys K Q (i + 1)) N)))) := by
  have u := yu K O Q hQ hQ1
  have z1 : O.le (zs K Q 1) (K.mul (cN K 2) (K.add K.one (K.neg (K.mul Q Q)))) := dd K O (ys K Q 1)
  have mul2 : ∀ a X Y, O.le X (K.mul (cN K a) Y) → O.le (K.mul (cN K 2) X) (K.mul (cN K (2 * a)) Y) := fun a X Y h => by
    have m := O.mul_le_mul_right _ _ _ h (B2Box.cN_nn K O h1 2)
    rw [SU2CharExp.cN_mul K 2 a]
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_))
    generalize cN K 2 = p
    generalize cN K a = q
    lib_ring
  have z2 : O.le (zs K Q 2) (K.mul (cN K 4) (K.add K.one (K.neg (K.mul Q Q)))) :=
    O.le_trans _ _ _ (dd K O (ys K Q 2)) (mul2 2 _ _ z1)
  have z3 : O.le (zs K Q 3) (K.mul (cN K 8) (K.add K.one (K.neg (K.mul Q Q)))) :=
    O.le_trans _ _ _ (dd K O (ys K Q 3)) (mul2 4 _ _ z2)
  have A4 : O.le (cN K 3) (K.mul (K.mul (th3 K (ys K Q 4) N) (th3 K (ys K Q 4) N)) K.one) := by
    obtain ⟨m, hm⟩ := VQChunk.le_ex hN
    have t := ThetaLow.tU_mono K O h1 (fun c => pwR K (ys K Q 4) (c * c)) (fun c => ThetaDup5.pw_nn K O _ (u 4).1 h1 _) 1 m
    rw [← hm] at t
    have t' : O.le (K.add K.one (K.mul (cN K 2) (ys K Q 4))) (th3 K (ys K Q 4) N) := by
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) t
      show _ = K.add K.one (K.mul (K.add K.one K.one) (K.mul K.one (ys K Q 4)))
      show K.add K.one (K.mul (K.add K.one (K.add K.one K.zero)) (ys K Q 4)) = _
      generalize ys K Q 4 = y
      lib_ring
    have s : O.le (cN K 18) (K.mul (cN K 10) (th3 K (ys K Q 4) N)) := by
      have p := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) (VHPart.le_sub K O _ _ t')
      have q := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (VHPart.le_sub K O _ _ y4)
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ p q) (R2aAbs.leq K O _ _ ?_)
      have e : cN K 18 = K.add (cN K 10) (K.mul (cN K 2) (cN K 4)) := by rw [← SU2CharExp.cN_mul, ← SU2Char.cN_add]
      rw [e]
      generalize cN K 10 = a
      generalize cN K 2 = b
      generalize cN K 4 = c
      lib_ring
    have q := conv K O h1 h10 (18 * 18) 99 3 1 _ (by decide) (lowsq K O h1 18 10 _ s)
    refine O.le_trans _ _ _ q (R2aAbs.leq K O _ _ ?_)
    show K.mul (K.add K.one K.zero) _ = _
    lib_ring
  refine ⟨VHPart.le_sub K O _ _ (u 1).2, hx1, hd0, hd1, ?_, z1, z2, z3, O.le_refl _, ?_, ?_, ?_, fun i _ => dupE K O h1 Q hQ hQ1 δ N hT i⟩
  · intro i
    unfold zs
    cases Nat.beq i 4 with
    | true => exact h1
    | false => exact VHPart.le_sub K O _ _ (u (i + 1)).2
  · intro i hi hi4
    cases i with
    | zero => exact absurd hi (Nat.not_succ_le_zero 0)
    | succ i => cases i with
      | zero => exact A1
      | succ i => cases i with
        | zero => exact A2
        | succ i => cases i with
          | zero => exact A3
          | succ i => cases i with
            | zero => exact A4
            | succ i => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi4)))) (Nat.not_succ_le_zero i)
  · have a := ThetaBound.th4_unit K O h1 (fun c => pwR K (ys K Q 5) (c * c))
      (fun c => ConeBound.pw_anti K O h1 _ (u 5).1 (u 5).2 _ _ (Nat.mul_le_mul (Nat.le_succ c) (Nat.le_succ c)))
      (fun c => ThetaDup5.pw_nn K O _ (u 5).1 h1 _) rfl N
    have s := ThetaBound.sq_le K O _ _ a
    rw [K.one_mul] at s
    exact s
  · intro i
    show K.mul (th3 K (ys K Q i) N) (th4 K (ys K Q i) N) = K.add _ (K.add _ _)
    generalize K.mul (th3 K (ys K Q i) N) (th4 K (ys K Q i) N) = a
    generalize K.mul (th4 K (ys K Q (i + 1)) N) (th4 K (ys K Q (i + 1)) N) = b
    lib_ring

include h1 h10 hQ in
/-- **the alternating sums are small on every large box** -/
theorem th_ev (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (F : OField.OF K O)
    (hd : YMChain.Pos K O (K.add K.one (K.neg Q))) (hx1 : O.le (K.mul (cN K 10) (K.add K.one (K.neg (K.mul Q Q)))) K.one) :
    ∃ M, 5 ≤ M ∧ ∀ N, M ≤ N →
      O.le (cN K 3) (K.mul (K.mul (th3 K Q N) (th3 K Q N)) (K.add K.one (K.neg (K.mul Q Q))))
      ∧ B K O (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 729) (K.mul (th3 K Q N) (th4 K Q N)))
      ∧ B K O (K.mul (cN K 3) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))))
          (K.mul (cN K 4) (K.mul (th3 K Q N) (AltDiff.tS K (g2 K Q) N))) := by
  have hQ1 : O.le Q K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have u := yu K O Q hQ hQ1
  have hx : YMChain.Pos K O (K.add K.one (K.neg (K.mul Q Q))) := by
    have e : K.add K.one (K.neg (K.mul Q Q)) = K.add (K.mul Q (K.add K.one (K.neg Q))) (K.add K.one (K.neg Q)) := by lib_ring
    have p := O.mul_nonneg _ _ hQ hd.1
    rw [e]
    exact ⟨HeatGoodL.add_nn K O _ _ p hd.1, DiagRho.add_ne K O _ _ p hd.1 hd.2⟩
  -- lower bounds of the levels
  have l1 : O.le (cN K 9) (K.mul (cN K 10) (ys K Q 1)) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hx1) (R2aAbs.leq K O _ _ ?_)
    show K.add K.one (K.neg (K.mul (K.add K.one (cN K 9)) (K.add K.one (K.neg (K.mul Q Q))))) = K.add (K.mul (K.add K.one (cN K 9)) (K.mul Q Q)) (K.neg (cN K 9))
    generalize cN K 9 = c
    lib_ring
  have l2 : O.le (cN K 81) (K.mul (cN K 100) (ys K Q 2)) := lowsq K O h1 9 10 _ l1
  have l3 : O.le (cN K 6561) (K.mul (cN K 10000) (ys K Q 3)) := lowsq K O h1 81 100 _ l2
  have l3' : O.le (cN K 656) (K.mul (cN K 1000) (ys K Q 3)) := conv K O h1 h10 6561 9999 656 1000 _ (by decide) l3
  have l4 : O.le (cN K 4) (K.mul (cN K 10) (ys K Q 4)) := by
    have a : O.le (cN K 65) (K.mul (cN K 100) (ys K Q 3)) := conv K O h1 h10 6561 9999 65 100 _ (by decide) l3
    exact conv K O h1 h10 (65 * 65) 9999 4 10 _ (by decide) (lowsq K O h1 65 100 _ a)
  have up : ∀ i j, i ≤ j → O.le (K.mul (cN K 1000) (ys K Q j)) (K.mul (cN K 1000) (ys K Q i)) := by
    intro i j h
    obtain ⟨d, e⟩ := VQChunk.le_ex h
    rw [e, K.mul_comm, K.mul_comm (cN K 1000)]
    exact O.mul_le_mul_right _ _ _ (yle K O Q hQ hQ1 i d) (B2Box.cN_nn K O h1 1000)
  have lo : ∀ i, i ≤ 3 → O.le (cN K 656) (K.mul (cN K 1000) (ys K Q i)) := fun i h => O.le_trans _ _ _ l3' (up i 3 h)
  have ps : ∀ d, YMChain.Pos K O (K.add K.one (K.neg (ys K Q (1 + d)))) := by
    intro d
    have p := VHPart.le_sub K O _ _ (yle K O Q hQ hQ1 1 d)
    have e : K.add K.one (K.neg (ys K Q (1 + d))) = K.add (K.add (ys K Q 1) (K.neg (ys K Q (1 + d)))) (K.add K.one (K.neg (K.mul Q Q))) := by
      show _ = K.add (K.add (K.mul Q Q) _) _
      generalize ys K Q (1 + d) = a
      lib_ring
    rw [e]
    exact ⟨HeatGoodL.add_nn K O _ _ p hx.1, DiagRho.add_ne K O _ _ p hx.1 hx.2⟩
  obtain ⟨M0, H0⟩ := VTh3Lo.th3_lo K O h1 h10 harch Q (lo 0 (Nat.zero_le 3)) hd
  obtain ⟨M1, H1⟩ := VTh3Lo.th3_lo K O h1 h10 harch (ys K Q 1) (lo 1 (by decide)) (ps 0)
  obtain ⟨M2, H2⟩ := VTh3Lo.th3_lo K O h1 h10 harch (ys K Q 2) (lo 2 (by decide)) (ps 1)
  obtain ⟨M3, H3⟩ := VTh3Lo.th3_lo K O h1 h10 harch (ys K Q 3) (lo 3 (by decide)) (ps 2)
  -- δ = x⁴/1000
  have g1000 := B2Box.pos_succ K O h1 h10 999
  have px4 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hx hx) (B2Box.pos_mul K O _ _ hx hx)
  have pinv : YMChain.Pos K O (F.inv (cN K 1000)) := ⟨F.inv_pos _ g1000.1 g1000.2, OField.inv_ne K O F _ g1000.2 h10⟩
  have pδ := B2Box.pos_mul K O _ _ pinv px4
  have eδ : K.mul (cN K 1000) (K.mul (F.inv (cN K 1000)) (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))))
      = K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) := by
    have i := F.mul_inv _ g1000.2
    generalize K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) = y
    generalize F.inv (cN K 1000) = v at i ⊢
    generalize cN K 1000 = c at i ⊢
    rw [show K.mul c (K.mul v y) = K.mul (K.mul c v) y by lib_ring, i, K.one_mul]
  obtain ⟨MT, h5, HT⟩ := VTailEv.tail_ev K O h1 h10 harch Q hQ hd _ pδ
  refine ⟨MT + (M0 + (M1 + (M2 + M3))), Nat.le_trans h5 (Nat.le_add_right _ _), fun N hN => ?_⟩
  have kT : MT ≤ N := Nat.le_trans (Nat.le_add_right _ _) hN
  have k' : M0 + (M1 + (M2 + M3)) ≤ N := Nat.le_trans (Nat.le_add_left _ _) hN
  have k0 : M0 ≤ N := Nat.le_trans (Nat.le_add_right _ _) k'
  have k'' : M1 + (M2 + M3) ≤ N := Nat.le_trans (Nat.le_add_left _ _) k'
  have k1 : M1 ≤ N := Nat.le_trans (Nat.le_add_right _ _) k''
  have k3' : M2 + M3 ≤ N := Nat.le_trans (Nat.le_add_left _ _) k''
  have k2 : M2 ≤ N := Nat.le_trans (Nat.le_add_right _ _) k3'
  have k3 : M3 ≤ N := Nat.le_trans (Nat.le_add_left _ _) k3'
  have N1 : 1 ≤ N := Nat.le_trans (Nat.le_trans (by decide) h5) kT
  have hT := HT N kT
  have L := lv K O h1 h10 Q hQ hQ1 hx1 _ pδ.1 (R2aAbs.leq K O _ _ eδ) N N1 hT (H1 N k1) (H2 N k2) (H3 N k3) l4
  have C := chain K O h1 h10 _ _ _ _ _ _ L
  refine ⟨H0 N k0, C.2, ?_⟩
  -- the derivative
  have D := ThetaDeriv.dup_deriv K Q N
  have f2e : AltDiff.tS K (ThetaDup5.f2 K Q) N = th4 K (ys K Q 1) N :=
    ThetaBound.tS_ext K _ _ (fun c => (ThetaBound.pw_sq K Q (c * c)).symm) N
  have f2d : AltDiff.tS K (fun c => K.mul (cN K (2 * (c * c))) (pwR K Q (2 * (c * c)))) N = K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N) :=
    tS_smul K (g2 K (ys K Q 1)) _ _ (fun c => by
      show K.mul (cN K (2 * (c * c))) (pwR K Q (2 * (c * c))) = K.mul (cN K 2) (K.mul (cN K (c * c)) (pwR K (K.mul Q Q) (c * c)))
      rw [ThetaBound.pw_sq, SU2CharExp.cN_mul K 2 (c * c)]
      generalize cN K 2 = a
      generalize cN K (c * c) = b
      generalize pwR K Q (2 * (c * c)) = d
      lib_ring) N
  rw [f2e, f2d] at D
  have e : K.add (K.mul (th3 K Q N) (AltDiff.tS K (g2 K Q) N)) (K.mul (AltDiff.tU K (g2 K Q) N) (th4 K Q N))
      = K.add (K.mul (cN K 2) (K.mul (th4 K (ys K Q 1) N) (K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N)))) (ThetaDeriv.errD K Q N).2 := by
    refine D.trans ?_
    rw [show ∀ a b c : R, K.add (K.add (K.mul a b) (K.mul b a)) c = K.add (K.mul (cN K 2) (K.mul a b)) c from fun a b c => by
      show _ = K.add (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul a b)) c
      lib_ring]
  have V1n := ThetaDBound.tU_nn K O h1 (g2 K (ys K Q 1)) (g2_nn K O h1 _ (u 1).1) N
  have hD : B K O (K.mul (cN K 2) (AltDiff.tU K (g2 K (ys K Q 1)) N)) (K.mul (cN K 2) (AltDiff.tS K (g2 K (ys K Q 1)) N)) :=
    b_smul K O _ _ _ (B2Box.cN_nn K O h1 2) (tS_abs K O h1 _ (g2_nn K O h1 _ (u 1).1) N)
  have hE : B K O (K.mul (F.inv (cN K 1000)) (K.mul (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q)))) (K.mul (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul Q Q))))))
      (ThetaDeriv.errD K Q N).2 := by
    refine b_mono K O _ _ _ (ThetaDErr3.derr K O h1 Q hQ hQ1 N) ?_
    rw [N0CellC.sumN_const]
    exact err_le K O h1 Q Q _ hQ hQ1 hQ (O.le_refl _) N _ (n2 N) hT
  have hz : O.le (K.add K.one (K.neg (K.mul Q Q))) (K.add K.one (K.neg (K.mul (ys K Q 1) (ys K Q 1)))) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ (ydec K O Q hQ hQ1 1)) (R2aAbs.leq K O _ _ ?_)
    show K.add (K.mul Q Q) (K.neg (K.mul (ys K Q 1) (ys K Q 1))) = _
    generalize K.mul (ys K Q 1) (ys K Q 1) = a
    lib_ring
  exact deriv K O h1 h10 _ _ _ _ _ _ _ _ _ _ _ _ hx hx1 pδ.1 (R2aAbs.leq K O _ _ eδ) hz (dd K O (ys K Q 1))
    (ThetaDBound.tU_nn K O h1 _ (g2_nn K O h1 Q hQ) N) V1n (var_le' K O h1 Q hQ hQ1 N) (var_le' K O h1 (ys K Q 1) (u 1).1 (u 1).2 N)
    hD hE e C.1 C.2 F

end main

end VThEv

#print axioms VThEv.tS_abs
#print axioms VThEv.tS_smul
#print axioms VThEv.var_le'
#print axioms VThEv.err_le
#print axioms VThEv.dupE
#print axioms VThEv.lv
#print axioms VThEv.th_ev
