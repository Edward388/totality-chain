/-
  lib/acc/AccD2Pand.lean — T46 shared library, P vs NP cell 5' (round 921). **Quadratic wire bound for the
  half-parity AND by degree-2 MOD_6 gates with weights in {0, 1, 2, 4, 5}.** If every gate of an XOR-of-MOD_6
  circuit computing pandF n hh has F_2-degree at most 2 (AccD2Gate.Deg2) and weights in {0, 1, 2, 4, 5}, then the
  number of cross pairs (x < hh <= y < n) is at most 5 times the number of wires (d2_pand). Steps: the pair
  coefficient of the XOR is the XOR of the gates' pair coefficients (sub_xs), so every cross pair has a gate with
  nonzero pair coefficient (gate_of_pair); such a gate reads both inputs (pc_zero_l/r) and, by AccD2All.d2_all, has
  at most five inputs (small_of_pc, via picking four further inputs, pick4); a gate with s <= 5 inputs wins at most
  s * s <= 5 s pairs (AccPartQ.partQ, AccAsgBound.prod_sum). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccD2All
import lib.acc.AccWires2Q
import lib.acc.AccPrivBlock
namespace LibAccD2Pand
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (upd)
open LibAccBlockRule (wt)
open LibAccBlockGen (sw_one sw_zero)
open LibAccD2Gate (Deg2 pc)
open LibAccD2All (d2_all)
open LibAccSubXorTop (xsF)
open LibAccFacetList (subXL subXL_xor)
open LibAccPandCoef (pandF pand_pair)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (gsum_mul)
open LibAccHashCnt (ind)
open LibAccPartQ (aGQ partQ gsum_mono ind_le)
open LibAccAsgBound (prod_sum)
open LibAccAssign (win win_spec)
open LibAccWires2Q (cross)

theorem subXL_f : ∀ (L : List Nat) (x : Nat → Bool), subXL L (fun _ => false) x = false
  | [], _ => rfl
  | i :: L, x => by
    show xor (subXL L (fun _ => false) (upd x i false)) (subXL L (fun _ => false) (upd x i true)) = false
    rw [subXL_f L, subXL_f L]; rfl

/-- The pair coefficient of an XOR of gates is the XOR of their pair coefficients. -/
theorem sub_xs (F : Nat → (Nat → Bool) → Bool) (L : List Nat) (z : Nat → Bool) :
    ∀ r, subXL L (xsF F r) z = xsF (fun g _ => subXL L (F g) z) r z
  | 0 => subXL_f L z
  | r + 1 => by
    show subXL L (fun y => xor (xsF F r y) (F r y)) z = xor (xsF (fun g _ => subXL L (F g) z) r z) (subXL L (F r) z)
    rw [subXL_xor, sub_xs F L z r]

/-- An XOR that is true has a true term. -/
theorem xs_true (c : Nat → Bool) : ∀ r, xsF (fun g _ => c g) r (fun _ => false) = true → ∃ g, g < r ∧ c g = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | r + 1, h => by
    have h' : xor (xsF (fun g _ => c g) r (fun _ => false)) (c r) = true := h
    cases e : c r
    · rw [e] at h'
      have h'' : xsF (fun g _ => c g) r (fun _ => false) = true := by
        cases e2 : xsF (fun g _ => c g) r (fun _ => false)
        · rw [e2] at h'; exact absurd h' (fun x => Bool.noConfusion x)
        · rfl
      match xs_true c r h'' with
      | ⟨g, hg, cg⟩ => exact ⟨g, Nat.lt_succ_of_lt hg, cg⟩
    · exact ⟨r, Nat.lt_succ_self r, e⟩

/-- The pair coefficient of one gate, from the zero point. -/
theorem gate_sub (h : Nat → Bool) (a : Nat → Nat) (n x y : Nat) (hx : x < n) (hy : y < n) (ne : y ≠ x) :
    subXL [x, y] (fun v => h (md 6 (sw a v n))) (fun _ => false)
      = xor (xor (h (md 6 0)) (h (md 6 (a y)))) (xor (h (md 6 (a x))) (h (md 6 (a x + a y)))) := by
  have k : ∀ bx by_ : Bool, sw a (upd (upd (fun _ => false) x bx) y by_) n = 0 + cond bx (a x) 0 + cond by_ (a y) 0 :=
    fun bx by_ => by
      rw [sw_one a _ y by_ n hy (LibAccW3Pair.upd_off _ x y bx ne), sw_one a _ x bx n hx rfl, sw_zero]
  show xor (xor (h (md 6 (sw a (upd (upd (fun _ => false) x false) y false) n)))
      (h (md 6 (sw a (upd (upd (fun _ => false) x false) y true) n))))
    (xor (h (md 6 (sw a (upd (upd (fun _ => false) x true) y false) n)))
      (h (md 6 (sw a (upd (upd (fun _ => false) x true) y true) n)))) = _
  rw [k, k, k, k]
  show xor (xor (h (md 6 0)) (h (md 6 (0 + a y)))) (xor (h (md 6 (0 + a x))) (h (md 6 (0 + a x + a y)))) = _
  rw [Nat.zero_add, Nat.zero_add]

theorem pc_swap (h : Nat → Bool) (a : Nat → Nat) (x y : Nat) :
    xor (xor (h (md 6 0)) (h (md 6 (a y)))) (xor (h (md 6 (a x))) (h (md 6 (a x + a y)))) = pc h a x y := by
  unfold pc
  generalize h (md 6 0) = p; generalize h (md 6 (a y)) = q; generalize h (md 6 (a x)) = s
  generalize h (md 6 (a x + a y)) = t
  cases p <;> cases q <;> cases s <;> cases t <;> rfl

theorem pc_zero_l (h : Nat → Bool) (a : Nat → Nat) (x y : Nat) (z : a x = 0) : pc h a x y = false := by
  unfold pc; rw [z, Nat.zero_add]
  generalize h (md 6 0) = p; generalize h (md 6 (a y)) = q
  cases p <;> cases q <;> rfl

theorem pc_zero_r (h : Nat → Bool) (a : Nat → Nat) (x y : Nat) (z : a y = 0) : pc h a x y = false := by
  unfold pc; rw [z, Nat.add_zero]
  generalize h (md 6 0) = p; generalize h (md 6 (a x)) = q
  cases p <;> cases q <;> rfl

/-- Support count. -/
def cntP (P : Nat → Bool) (n : Nat) : Nat := gsum (fun i => ind (P i)) n

theorem ex_pos (P : Nat → Bool) : ∀ n, 0 < cntP P n → ∃ i, i < n ∧ P i = true
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    cases e : P n
    · have h' : 0 < cntP P n + ind (P n) := h
      rw [e] at h'
      match ex_pos P n h' with
      | ⟨i, hi, pi⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, pi⟩
    · exact ⟨n, Nat.lt_succ_self n, e⟩

theorem cnt_rm' (P : Nat → Bool) (p : Nat) : ∀ n,
    cntP P n ≤ cntP (fun i => P i && !Nat.beq i p) n + ind (Nat.blt p n)
  | 0 => Nat.zero_le _
  | n + 1 => by
    show cntP P n + ind (P n) ≤ cntP (fun i => P i && !Nat.beq i p) n + ind (P n && !Nat.beq n p)
      + ind (Nat.blt p (n + 1))
    have ih := cnt_rm' P p n
    match Nat.decEq n p with
    | isTrue e =>
      subst e
      rw [LibAccPrivBlock.bltF (Nat.le_refl n)] at ih
      rw [LibMod.beq_self, LibAccPrivBlock.bltT (Nat.lt_succ_self n)]
      have i1 : ind (P n) ≤ 1 := by cases P n <;> decide
      have i2 : ind (P n && !true) = 0 := by cases P n <;> rfl
      rw [i2, Nat.add_zero]
      exact Nat.add_le_add ih i1
    | isFalse ne =>
      have bq : Nat.beq n p = false := LibAccMod2Affine.beq_ne ne
      have bb : Nat.blt p (n + 1) = Nat.blt p n := by
        match Nat.lt_or_ge p n with
        | Or.inl l => rw [LibAccPrivBlock.bltT l, LibAccPrivBlock.bltT (Nat.lt_succ_of_lt l)]
        | Or.inr ge =>
          have gt : n < p := Nat.lt_of_le_of_ne ge (fun e => ne e)
          rw [LibAccPrivBlock.bltF ge, LibAccPrivBlock.bltF (Nat.succ_le_of_lt gt)]
      rw [bq, bb]
      have i3 : ind (P n && !false) = ind (P n) := by cases P n <;> rfl
      rw [i3]
      generalize cntP P n = A at ih ⊢
      generalize cntP (fun i => P i && !Nat.beq i p) n = B at ih ⊢
      generalize ind (Nat.blt p n) = c at ih ⊢
      generalize ind (P n) = d
      exact Nat.le_trans (Nat.add_le_add_right ih d) (by rw [Nat.add_assoc, Nat.add_comm c d, ← Nat.add_assoc]; exact Nat.le_refl _)

theorem cnt_rm (P : Nat → Bool) (p : Nat) (n : Nat) : cntP P n ≤ cntP (fun i => P i && !Nat.beq i p) n + 1 :=
  Nat.le_trans (cnt_rm' P p n) (Nat.add_le_add_left (by cases Nat.blt p n <;> decide) _)

theorem andT {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h (fun e => Bool.noConfusion e)
  · exact ⟨rfl, h⟩

theorem ne_of_nbeq {i p : Nat} (h : (!Nat.beq i p) = true) : i ≠ p := fun e => by
  rw [e, LibMod.beq_self] at h; exact Bool.noConfusion h

theorem rm_le (P : Nat → Bool) (p n k : Nat) (h : k + 1 ≤ cntP P n) : k ≤ cntP (fun i => P i && !Nat.beq i p) n :=
  Nat.le_of_succ_le_succ (Nat.le_trans h (cnt_rm P p n))

theorem rm_mem {b : Bool} {i p : Nat} (h : (b && !Nat.beq i p) = true) : b = true ∧ i ≠ p :=
  ⟨(andT h).1, ne_of_nbeq (andT h).2⟩

/-- Four further members of a set with at least six members. -/
theorem pick4 (S : Nat → Bool) (n x y : Nat) (h6 : 6 ≤ cntP S n) :
    ∃ p1 p2 p3 p4, p1 < n ∧ p2 < n ∧ p3 < n ∧ p4 < n ∧ S p1 = true ∧ S p2 = true ∧ S p3 = true ∧ S p4 = true ∧
      p1 ≠ x ∧ p1 ≠ y ∧ p2 ≠ x ∧ p2 ≠ y ∧ p3 ≠ x ∧ p3 ≠ y ∧ p4 ≠ x ∧ p4 ≠ y ∧
      p2 ≠ p1 ∧ p3 ≠ p1 ∧ p4 ≠ p1 ∧ p3 ≠ p2 ∧ p4 ≠ p2 ∧ p4 ≠ p3 := by
  have c1 := rm_le S x n 5 h6
  have c2 := rm_le _ y n 4 c1
  obtain ⟨p1, h1, e1⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c2)
  have c3 := rm_le _ p1 n 3 c2
  obtain ⟨p2, h2, e2⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c3)
  have c4 := rm_le _ p2 n 2 c3
  obtain ⟨p3, h3, e3⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c4)
  have c5 := rm_le _ p3 n 1 c4
  obtain ⟨p4, h4, e4⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c5)
  have a1 := rm_mem e1; have b1 := rm_mem a1.1
  have a2 := rm_mem e2; have b2 := rm_mem a2.1; have d2 := rm_mem b2.1
  have a3 := rm_mem e3; have b3 := rm_mem a3.1; have d3 := rm_mem b3.1; have f3 := rm_mem d3.1
  have a4 := rm_mem e4; have b4 := rm_mem a4.1; have d4 := rm_mem b4.1; have f4 := rm_mem d4.1
  have g4 := rm_mem f4.1
  exact ⟨p1, p2, p3, p4, h1, h2, h3, h4, b1.1, d2.1, f3.1, g4.1, b1.2, a1.2, d2.2, b2.2, f3.2, d3.2, g4.2, f4.2,
    a2.2, b3.2, d4.2, a3.2, b4.2, a4.2⟩

/-- The inputs a gate reads. -/
def supp (a : Nat → Nat) (i : Nat) : Bool := !Nat.beq (a i) 0

theorem pc_supp_l (h : Nat → Bool) (a : Nat → Nat) (x y : Nat) (hp : pc h a x y = true) : supp a x = true := by
  unfold supp
  cases e : Nat.beq (a x) 0
  · rfl
  · rw [pc_zero_l h a x y (Nat.eq_of_beq_eq_true e)] at hp; exact Bool.noConfusion hp

theorem pc_supp_r (h : Nat → Bool) (a : Nat → Nat) (x y : Nat) (hp : pc h a x y = true) : supp a y = true := by
  unfold supp
  cases e : Nat.beq (a y) 0
  · rfl
  · rw [pc_zero_r h a x y (Nat.eq_of_beq_eq_true e)] at hp; exact Bool.noConfusion hp

theorem wk_of (a : Nat → Nat) (i : Nat) (hw : a i = 0 ∨ ∃ k, k < 4 ∧ a i = wt k) (hs : supp a i = true) :
    ∃ k, k < 4 ∧ a i = wt k :=
  match hw with
  | Or.inr e => e
  | Or.inl z => by unfold supp at hs; rw [z] at hs; exact Bool.noConfusion hs

/-- **A degree-2 gate with a nonzero pair coefficient reads at most five inputs.** -/
theorem small_of_pc (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hD : Deg2 h a n)
    (hw : ∀ i, i < n → a i = 0 ∨ ∃ k, k < 4 ∧ a i = wt k) (x y : Nat) (hx : x < n) (hy : y < n) (ne : y ≠ x)
    (hp : pc h a x y = true) : cntP (supp a) n ≤ 5 :=
  match Nat.lt_or_ge (cntP (supp a) n) 6 with
  | Or.inl l => Nat.le_of_lt_succ l
  | Or.inr g => by
    obtain ⟨p1, p2, p3, p4, h1, h2, h3, h4, s1, s2, s3, s4, q1x, q1y, q2x, q2y, q3x, q3y, q4x, q4y, r12, r13, r14,
      r23, r24, r34⟩ := pick4 (supp a) n x y g
    obtain ⟨ka, ca, wa⟩ := wk_of a x (hw x hx) (pc_supp_l h a x y hp)
    obtain ⟨kb, cb, wb⟩ := wk_of a y (hw y hy) (pc_supp_r h a x y hp)
    obtain ⟨k1, c1, w1⟩ := wk_of a p1 (hw p1 h1) s1
    obtain ⟨k2, c2, w2⟩ := wk_of a p2 (hw p2 h2) s2
    obtain ⟨k3, c3, w3⟩ := wk_of a p3 (hw p3 h3) s3
    obtain ⟨k4, c4, w4⟩ := wk_of a p4 (hw p4 h4) s4
    have z := d2_all h a n hD x y p1 p2 p3 p4 hx hy h1 h2 h3 h4 ne q1x q1y q2x q2y q3x q3y q4x q4y r12 r13 r14 r23
      r24 r34 ka kb k1 k2 k3 k4 ca cb c1 c2 c3 c4 wa wb w1 w2 w3 w4
    rw [z] at hp
    exact Bool.noConfusion hp

theorem cross_spec (hh x y : Nat) (hc : cross hh x y = true) : x < hh ∧ hh ≤ y := by
  have hc' : (Nat.blt x hh && !Nat.blt y hh) = true := hc
  have a := andT hc'
  refine ⟨Nat.le_of_ble_eq_true a.1, ?_⟩
  match Nat.lt_or_ge y hh with
  | Or.inl l =>
    have b : Nat.blt y hh = true := Nat.ble_eq_true_of_le l
    rw [b] at a; exact Bool.noConfusion a.2
  | Or.inr g => exact g

/-- The pair statistic charged to gate g. -/
def Pd (n : Nat) (a : Nat → Nat → Nat) : Nat → Nat → Nat → Bool :=
  fun x y g => (supp (a g) x && supp (a g) y) && Nat.ble (cntP (supp (a g)) n) 5

theorem gate_bound (n : Nat) (S : Nat → Bool) :
    gsum (fun x => gsum (fun y => ind ((S x && S y) && Nat.ble (cntP S n) 5)) n) n ≤ 5 * cntP S n := by
  cases ec : Nat.ble (cntP S n) 5
  · have z : gsum (fun x => gsum (fun y => ind ((S x && S y) && false)) n) n = gsum (fun _ => 0) n :=
      gsum_congr _ _ n (fun x _ => by
        rw [gsum_congr _ (fun _ => 0) n (fun y _ => by cases S x <;> cases S y <;> rfl)]
        rw [LibAccHashCnt.gsum_const, Nat.mul_zero])
    rw [z, LibAccHashCnt.gsum_const, Nat.mul_zero]
    exact Nat.zero_le _
  · have z : gsum (fun x => gsum (fun y => ind ((S x && S y) && true)) n) n
        = gsum (fun x => gsum (fun y => ind (S x) * ind (S y)) n) n :=
      gsum_congr _ _ n (fun x _ => gsum_congr _ _ n (fun y _ => by cases S x <;> cases S y <;> rfl))
    rw [z, prod_sum]
    exact Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true ec)

/-- **d2_pand: quadratic wires for the half-parity AND by degree-2 gates.** -/
theorem d2_pand (n hh r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hD : ∀ g, g < r → Deg2 (h g) (a g) n)
    (hw : ∀ g i, g < r → i < n → a g i = 0 ∨ ∃ k, k < 4 ∧ a g i = wt k)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = pandF n hh y) :
    gsum (fun x => gsum (fun y => ind (cross hh x y)) n) n ≤ 5 * gsum (fun g => cntP (supp (a g)) n) r := by
  have hcov : ∀ x y, x < n → y < n → cross hh x y = true → ∃ g, g < r ∧ Pd n a x y g = true := by
    intro x y hx hy hc
    have cs := cross_spec hh x y hc
    have ne : y ≠ x := fun e => by
      rw [e] at cs; exact absurd (Nat.lt_of_lt_of_le cs.1 cs.2) (Nat.lt_irrefl x)
    have p0 := pand_pair n hh x y cs.1 cs.2 hy
    have p1 : subXL [x, y] (xsF (fun g y => h g (md 6 (sw (a g) y n))) r) (fun _ => false) = true := by
      rw [LibAccFacetList.subXL_congr [x, y] _ (pandF n hh) _ (fun v _ => hC v)]
      exact p0
    rw [sub_xs] at p1
    obtain ⟨g, hg, cg⟩ := xs_true (fun g => subXL [x, y] (fun v => h g (md 6 (sw (a g) v n))) (fun _ => false)) r p1
    have cg' : subXL [x, y] (fun v => h g (md 6 (sw (a g) v n))) (fun _ => false) = true := cg
    rw [gate_sub (h g) (a g) n x y hx hy ne, pc_swap] at cg'
    refine ⟨g, hg, ?_⟩
    show ((supp (a g) x && supp (a g) y) && Nat.ble (cntP (supp (a g)) n) 5) = true
    rw [pc_supp_l _ _ x y cg', pc_supp_r _ _ x y cg',
      Nat.ble_eq_true_of_le (small_of_pc (h g) (a g) n (hD g hg) (fun i hi => hw g i hg hi) x y hx hy ne cg')]
    rfl
  rw [partQ n r (cross hh) (Pd n a) (fun _ => 0) hcov, ← gsum_mul]
  refine LibAccHashAvg.gsum_le _ _ r (fun g _ => Nat.le_trans ?_ (gate_bound n (supp (a g))))
  exact gsum_mono _ _ (fun x => gsum_mono _ _ (fun y => ind_le _ _ (fun hq =>
    (win_spec (Pd n a x y) (fun _ => 0) r g (andT hq).2).1)) n) n

/-- **d2_pand_h: h (n - h) <= 5 W in the form h n <= 5 W + h h.** -/
theorem d2_pand_h (n hh r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (hn : hh ≤ n)
    (hD : ∀ g, g < r → Deg2 (h g) (a g) n)
    (hw : ∀ g i, g < r → i < n → a g i = 0 ∨ ∃ k, k < 4 ∧ a g i = wt k)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = pandF n hh y) :
    hh * n ≤ 5 * gsum (fun g => cntP (supp (a g)) n) r + hh * hh := by
  rw [← LibAccWires2Q.cross_count n hh hn]
  exact Nat.add_le_add_right (d2_pand n hh r h a hD hw hC) _

end LibAccD2Pand

#print axioms LibAccD2Pand.subXL_f
#print axioms LibAccD2Pand.sub_xs
#print axioms LibAccD2Pand.xs_true
#print axioms LibAccD2Pand.gate_sub
#print axioms LibAccD2Pand.pc_swap
#print axioms LibAccD2Pand.pc_zero_l
#print axioms LibAccD2Pand.pc_zero_r
#print axioms LibAccD2Pand.cntP
#print axioms LibAccD2Pand.ex_pos
#print axioms LibAccD2Pand.cnt_rm'
#print axioms LibAccD2Pand.cnt_rm
#print axioms LibAccD2Pand.andT
#print axioms LibAccD2Pand.ne_of_nbeq
#print axioms LibAccD2Pand.rm_le
#print axioms LibAccD2Pand.rm_mem
#print axioms LibAccD2Pand.pick4
#print axioms LibAccD2Pand.supp
#print axioms LibAccD2Pand.pc_supp_l
#print axioms LibAccD2Pand.pc_supp_r
#print axioms LibAccD2Pand.wk_of
#print axioms LibAccD2Pand.small_of_pc
#print axioms LibAccD2Pand.cross_spec
#print axioms LibAccD2Pand.Pd
#print axioms LibAccD2Pand.gate_bound
#print axioms LibAccD2Pand.d2_pand
#print axioms LibAccD2Pand.d2_pand_h
