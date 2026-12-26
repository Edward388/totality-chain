/-
  lib/acc/AccD2PandAll.lean — T46 shared library, P vs NP cell 5' (round 926). **Quadratic wire bound for the
  half-parity AND by degree-2 MOD_6 gates with any weights.** If every gate of an XOR-of-MOD_6 circuit computing
  pandF n hh has F_2-degree at most 2 (AccD2Gate.Deg2) and weights below 6, then the number of cross pairs is at most
  10 times the number of wires (d2_pand_all), i.e. hh n <= 10 W + hh hh (d2_pand_all_h). A gate with a nonzero pair
  coefficient at (x, y) has at most five inputs of weight in {1, 2, 4, 5} (small_all: AccD2All.d2_all when neither
  weight is 3, AccD2Gate3.d2_gate3 when one is, AccD2Gate3.pc_33 excludes two), and one of x, y has such a weight
  (pc_non3), so it wins at most 2 * 5 * s pairs (gate_bound2). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccD2Gate3
import lib.acc.AccD2Pand
namespace LibAccD2PandAll
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccBlockRule (wt)
open LibAccD2Gate (Deg2 pc)
open LibAccD2All (d2_all)
open LibAccD2Gate3 (pc_33 pc_symm d2_gate3)
open LibAccSubXorTop (xsF)
open LibAccFacetList (subXL)
open LibAccPandCoef (pandF pand_pair)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashAvg (gsum_mul)
open LibAccHashSum (gsum_add)
open LibAccHashCnt (ind)
open LibAccPartQ (partQ gsum_mono ind_le)
open LibAccAsgBound (prod_sum)
open LibAccAssign (win_spec)
open LibAccWires2Q (cross)
open LibAccD2Pand (sub_xs xs_true gate_sub pc_swap pc_zero_l pc_zero_r cntP ex_pos andT rm_le rm_mem pick4 supp
  pc_supp_l pc_supp_r cross_spec)

/-- Inputs of weight in {1, 2, 4, 5} (weights below 6). -/
def non3 (a : Nat → Nat) (i : Nat) : Bool := supp a i && !Nat.beq (a i) 3

theorem classify : ∀ w : Nat, w < 6 → w = 0 ∨ w = 3 ∨ ∃ k, k < 4 ∧ w = wt k
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inr ⟨0, by decide, rfl⟩)
  | 2, _ => Or.inr (Or.inr ⟨1, by decide, rfl⟩)
  | 3, _ => Or.inr (Or.inl rfl)
  | 4, _ => Or.inr (Or.inr ⟨2, by decide, rfl⟩)
  | 5, _ => Or.inr (Or.inr ⟨3, by decide, rfl⟩)
  | w + 6, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 w))

theorem wk3 (a : Nat → Nat) (i : Nat) (h6 : a i < 6) (hs : non3 a i = true) : ∃ k, k < 4 ∧ a i = wt k := by
  have p := andT hs
  match classify (a i) h6 with
  | Or.inl z => exfalso; have q := p.1; unfold supp at q; rw [z] at q; exact Bool.noConfusion q
  | Or.inr (Or.inl t) => exfalso; have q := p.2; rw [t] at q; exact Bool.noConfusion q
  | Or.inr (Or.inr e) => exact e

theorem non3_ne (a : Nat → Nat) (i : Nat) (h3 : a i = 3) : non3 a i = false := by
  unfold non3; rw [h3]; cases supp a i <;> rfl

/-- Four members other than x of a set with at least five members. -/
theorem pick4_1 (S : Nat → Bool) (n x : Nat) (h5 : 5 ≤ cntP S n) :
    ∃ p1 p2 p3 p4, p1 < n ∧ p2 < n ∧ p3 < n ∧ p4 < n ∧ S p1 = true ∧ S p2 = true ∧ S p3 = true ∧ S p4 = true ∧
      p1 ≠ x ∧ p2 ≠ x ∧ p3 ≠ x ∧ p4 ≠ x ∧ p2 ≠ p1 ∧ p3 ≠ p1 ∧ p4 ≠ p1 ∧ p3 ≠ p2 ∧ p4 ≠ p2 ∧ p4 ≠ p3 := by
  have c2 := rm_le S x n 4 h5
  obtain ⟨p1, h1, e1⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c2)
  have c3 := rm_le _ p1 n 3 c2
  obtain ⟨p2, h2, e2⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c3)
  have c4 := rm_le _ p2 n 2 c3
  obtain ⟨p3, h3, e3⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c4)
  have c5 := rm_le _ p3 n 1 c4
  obtain ⟨p4, h4, e4⟩ := ex_pos _ n (Nat.lt_of_lt_of_le (by decide) c5)
  have a1 := rm_mem e1
  have a2 := rm_mem e2; have b2 := rm_mem a2.1
  have a3 := rm_mem e3; have b3 := rm_mem a3.1; have d3 := rm_mem b3.1
  have a4 := rm_mem e4; have b4 := rm_mem a4.1; have d4 := rm_mem b4.1; have f4 := rm_mem d4.1
  exact ⟨p1, p2, p3, p4, h1, h2, h3, h4, a1.1, b2.1, d3.1, f4.1, a1.2, b2.2, d3.2, f4.2, a2.2, b3.2, d4.2, a3.2,
    b4.2, a4.2⟩

theorem ne_of_S {S : Nat → Bool} {p x : Nat} (hp : S p = true) (hx : S x = false) : p ≠ x := fun e => by
  rw [e, hx] at hp; exact Bool.noConfusion hp

/-- Case (weight 3, other) of the fan-in bound. -/
theorem small3 (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hD : Deg2 h a n) (hw : ∀ i, i < n → a i < 6)
    (x y : Nat) (hx : x < n) (hy : y < n) (ne : y ≠ x) (h3 : a x = 3) (kb : Nat) (cb : kb < 4) (wb : a y = wt kb)
    (hp : pc h a x y = true) : cntP (non3 a) n ≤ 5 :=
  match Nat.lt_or_ge (cntP (non3 a) n) 5 with
  | Or.inl l => Nat.le_of_lt l
  | Or.inr g => by
    obtain ⟨p1, p2, p3, p4, h1, h2, h3', h4, s1, s2, s3, s4, q1, q2, q3, q4, r12, r13, r14, r23, r24, r34⟩ :=
      pick4_1 (non3 a) n y g
    have nx := non3_ne a x h3
    obtain ⟨k1, c1, w1⟩ := wk3 a p1 (hw p1 h1) s1
    obtain ⟨k2, c2, w2⟩ := wk3 a p2 (hw p2 h2) s2
    obtain ⟨k3, c3, w3⟩ := wk3 a p3 (hw p3 h3') s3
    obtain ⟨k4, c4, w4⟩ := wk3 a p4 (hw p4 h4) s4
    have z := d2_gate3 h a n hD x y p1 p2 p3 p4 hx hy h1 h2 h3' h4 ne (ne_of_S s1 nx) q1 r23 r24 r34
      (Ne.symm (ne_of_S s2 nx)) (Ne.symm (ne_of_S s3 nx)) (Ne.symm (ne_of_S s4 nx)) (Ne.symm q2) (Ne.symm q3)
      (Ne.symm q4) (Ne.symm r12) (Ne.symm r13) (Ne.symm r14) kb k1 k2 k3 k4 cb c1 c2 c3 c4 h3 wb w1 w2 w3 w4
    rw [z] at hp
    exact Bool.noConfusion hp

/-- Case (other, other) of the fan-in bound. -/
theorem small_nn (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hD : Deg2 h a n) (hw : ∀ i, i < n → a i < 6)
    (x y : Nat) (hx : x < n) (hy : y < n) (ne : y ≠ x) (ka kb : Nat) (ca : ka < 4) (cb : kb < 4) (wa : a x = wt ka)
    (wb : a y = wt kb) (hp : pc h a x y = true) : cntP (non3 a) n ≤ 5 :=
  match Nat.lt_or_ge (cntP (non3 a) n) 6 with
  | Or.inl l => Nat.le_of_lt_succ l
  | Or.inr g => by
    obtain ⟨p1, p2, p3, p4, h1, h2, h3, h4, s1, s2, s3, s4, q1x, q1y, q2x, q2y, q3x, q3y, q4x, q4y, r12, r13, r14,
      r23, r24, r34⟩ := pick4 (non3 a) n x y g
    obtain ⟨k1, c1, w1⟩ := wk3 a p1 (hw p1 h1) s1
    obtain ⟨k2, c2, w2⟩ := wk3 a p2 (hw p2 h2) s2
    obtain ⟨k3, c3, w3⟩ := wk3 a p3 (hw p3 h3) s3
    obtain ⟨k4, c4, w4⟩ := wk3 a p4 (hw p4 h4) s4
    have z := d2_all h a n hD x y p1 p2 p3 p4 hx hy h1 h2 h3 h4 ne q1x q1y q2x q2y q3x q3y q4x q4y r12 r13 r14 r23
      r24 r34 ka kb k1 k2 k3 k4 ca cb c1 c2 c3 c4 wa wb w1 w2 w3 w4
    rw [z] at hp
    exact Bool.noConfusion hp

/-- **small_all: a degree-2 gate with weights below 6 and a nonzero pair coefficient has at most five inputs of
    weight in {1, 2, 4, 5}.** -/
theorem small_all (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hD : Deg2 h a n) (hw : ∀ i, i < n → a i < 6)
    (x y : Nat) (hx : x < n) (hy : y < n) (ne : y ≠ x) (hp : pc h a x y = true) : cntP (non3 a) n ≤ 5 := by
  match classify (a x) (hw x hx), classify (a y) (hw y hy) with
  | Or.inl z, _ => rw [pc_zero_l h a x y z] at hp; exact absurd hp (fun e => Bool.noConfusion e)
  | _, Or.inl z => rw [pc_zero_r h a x y z] at hp; exact absurd hp (fun e => Bool.noConfusion e)
  | Or.inr (Or.inl t1), Or.inr (Or.inl t2) =>
    rw [pc_33 h a x y t1 t2] at hp; exact absurd hp (fun e => Bool.noConfusion e)
  | Or.inr (Or.inl t1), Or.inr (Or.inr ⟨kb, cb, wb⟩) => exact small3 h a n hD hw x y hx hy ne t1 kb cb wb hp
  | Or.inr (Or.inr ⟨ka, ca, wa⟩), Or.inr (Or.inl t2) =>
    rw [pc_symm] at hp
    exact small3 h a n hD hw y x hy hx (Ne.symm ne) t2 ka ca wa hp
  | Or.inr (Or.inr ⟨ka, ca, wa⟩), Or.inr (Or.inr ⟨kb, cb, wb⟩) =>
    exact small_nn h a n hD hw x y hx hy ne ka kb ca cb wa wb hp

/-- A nonzero pair coefficient meets a weight in {1, 2, 4, 5}. -/
theorem pc_non3 (h : Nat → Bool) (a : Nat → Nat) (x y : Nat) (hp : pc h a x y = true) :
    (non3 a x || non3 a y) = true := by
  have sx := pc_supp_l h a x y hp
  have sy := pc_supp_r h a x y hp
  unfold non3
  rw [sx, sy]
  cases e1 : Nat.beq (a x) 3
  · rfl
  · cases e2 : Nat.beq (a y) 3
    · rfl
    · rw [pc_33 h a x y (Nat.eq_of_beq_eq_true e1) (Nat.eq_of_beq_eq_true e2)] at hp
      exact absurd hp (fun e => Bool.noConfusion e)

/-- The pair statistic charged to gate g. -/
def Pd2 (n : Nat) (a : Nat → Nat → Nat) : Nat → Nat → Nat → Bool :=
  fun x y g => ((supp (a g) x && supp (a g) y) && (non3 (a g) x || non3 (a g) y)) && Nat.ble (cntP (non3 (a g)) n) 5

theorem ind_split (sx sy tx ty : Bool) :
    ind ((sx && sy) && (tx || ty)) ≤ ind tx * ind sy + ind sx * ind ty := by
  cases sx <;> cases sy <;> cases tx <;> cases ty <;> decide

theorem gate_bound2 (n : Nat) (S T : Nat → Bool) :
    gsum (fun x => gsum (fun y => ind (((S x && S y) && (T x || T y)) && Nat.ble (cntP T n) 5)) n) n
      ≤ 10 * cntP S n := by
  cases ec : Nat.ble (cntP T n) 5
  · have z : gsum (fun x => gsum (fun y => ind (((S x && S y) && (T x || T y)) && false)) n) n = gsum (fun _ => 0) n :=
      gsum_congr _ _ n (fun x _ => by
        rw [gsum_congr _ (fun _ => 0) n (fun y _ => by
          cases S x <;> cases S y <;> cases T x <;> cases T y <;> rfl)]
        rw [LibAccHashCnt.gsum_const, Nat.mul_zero])
    rw [z, LibAccHashCnt.gsum_const, Nat.mul_zero]
    exact Nat.zero_le _
  · have le5 : cntP T n ≤ 5 := Nat.le_of_ble_eq_true ec
    have s1 : gsum (fun x => gsum (fun y => ind (((S x && S y) && (T x || T y)) && true)) n) n
        ≤ gsum (fun x => gsum (fun y => ind (T x) * ind (S y) + ind (S x) * ind (T y)) n) n :=
      gsum_mono _ _ (fun x => gsum_mono _ _ (fun y => by
        have := ind_split (S x) (S y) (T x) (T y)
        cases e : ((S x && S y) && (T x || T y))
        · exact Nat.zero_le _
        · rw [e] at this; exact this) n) n
    have s2 : gsum (fun x => gsum (fun y => ind (T x) * ind (S y) + ind (S x) * ind (T y)) n) n
        = cntP T n * cntP S n + cntP S n * cntP T n := by
      rw [gsum_congr _ (fun x => gsum (fun y => ind (T x) * ind (S y)) n + gsum (fun y => ind (S x) * ind (T y)) n) n
        (fun x _ => gsum_add _ _ n), gsum_add, prod_sum, prod_sum]
      rfl
    refine Nat.le_trans s1 ?_
    rw [s2]
    have m1 : cntP T n * cntP S n ≤ 5 * cntP S n := Nat.mul_le_mul_right _ le5
    have m2 : cntP S n * cntP T n ≤ 5 * cntP S n := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ le5
    have e10 : 10 * cntP S n = 5 * cntP S n + 5 * cntP S n := by
      generalize cntP S n = A; lib_nat
    rw [e10]
    exact Nat.add_le_add m1 m2

/-- **d2_pand_all: quadratic wires for the half-parity AND by degree-2 gates with any weights below 6.** -/
theorem d2_pand_all (n hh r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat)
    (hD : ∀ g, g < r → Deg2 (h g) (a g) n)
    (hw : ∀ g i, g < r → i < n → a g i < 6)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = pandF n hh y) :
    gsum (fun x => gsum (fun y => ind (cross hh x y)) n) n ≤ 10 * gsum (fun g => cntP (supp (a g)) n) r := by
  have hcov : ∀ x y, x < n → y < n → cross hh x y = true → ∃ g, g < r ∧ Pd2 n a x y g = true := by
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
    show (((supp (a g) x && supp (a g) y) && (non3 (a g) x || non3 (a g) y))
      && Nat.ble (cntP (non3 (a g)) n) 5) = true
    rw [pc_supp_l _ _ x y cg', pc_supp_r _ _ x y cg', pc_non3 _ _ x y cg',
      Nat.ble_eq_true_of_le (small_all (h g) (a g) n (hD g hg) (fun i hi => hw g i hg hi) x y hx hy ne cg')]
    rfl
  rw [partQ n r (cross hh) (Pd2 n a) (fun _ => 0) hcov, ← gsum_mul]
  refine LibAccHashAvg.gsum_le _ _ r (fun g _ => Nat.le_trans ?_ (gate_bound2 n (supp (a g)) (non3 (a g))))
  exact gsum_mono _ _ (fun x => gsum_mono _ _ (fun y => ind_le _ _ (fun hq =>
    (win_spec (Pd2 n a x y) (fun _ => 0) r g (andT hq).2).1)) n) n

/-- **d2_pand_all_h: hh n <= 10 W + hh hh.** -/
theorem d2_pand_all_h (n hh r : Nat) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (hn : hh ≤ n)
    (hD : ∀ g, g < r → Deg2 (h g) (a g) n)
    (hw : ∀ g i, g < r → i < n → a g i < 6)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = pandF n hh y) :
    hh * n ≤ 10 * gsum (fun g => cntP (supp (a g)) n) r + hh * hh := by
  rw [← LibAccWires2Q.cross_count n hh hn]
  exact Nat.add_le_add_right (d2_pand_all n hh r h a hD hw hC) _

end LibAccD2PandAll

#print axioms LibAccD2PandAll.non3
#print axioms LibAccD2PandAll.classify
#print axioms LibAccD2PandAll.wk3
#print axioms LibAccD2PandAll.non3_ne
#print axioms LibAccD2PandAll.pick4_1
#print axioms LibAccD2PandAll.ne_of_S
#print axioms LibAccD2PandAll.small3
#print axioms LibAccD2PandAll.small_nn
#print axioms LibAccD2PandAll.small_all
#print axioms LibAccD2PandAll.pc_non3
#print axioms LibAccD2PandAll.Pd2
#print axioms LibAccD2PandAll.ind_split
#print axioms LibAccD2PandAll.gate_bound2
#print axioms LibAccD2PandAll.d2_pand_all
#print axioms LibAccD2PandAll.d2_pand_all_h
