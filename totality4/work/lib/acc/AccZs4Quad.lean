/-
  lib/acc/AccZs4Quad.lean — T46 shared library, P vs NP cell 5' (round 1357, zs4_hard quadratic: the theorem).
  zs4_quad: any n >= (28 B + 11)(10 B + 1) vectors g 0, ..., g (n-1) of Z_6^B have a 0/1 selection x that sums to 0 mod 6
  in every coordinate and has size 2 or 3 mod 4 (so its second count bit is 1): the hard point that
  AccSepLH.sepL_hard needs. Proof (round 1352): AccZs4B.blocks gives a zero-sum block in each of 28 B + 11 segments of
  length 10 B + 1; a block of size 2 or 3 mod 4 is the answer; two blocks of size 1 mod 4 together are the answer;
  otherwise every block but at most one (i0) has size 0 mod 4 and AccZs4C.compose2 with AccZ6Jzs.jzs4 on the chosen
  members gives the answer.
    blk (definition); cm, blk_le, blk_sum, in_seg, dlt_blk, pick_blk, blk_zs, blk_size, four_cases, srch1, srch2,
    one_zero, beq_t, cond_le1, or_t, or_f, ne_of_beq_f, rdist, quad_core, zs4_quad
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZs4G
import lib.acc.AccZs4B
import lib.acc.AccJzsLin
namespace LibAccZs4Quad
set_option autoImplicit false
open LibMod (md md_lt md_add md_add_l md_add_r md_add_mul md_mul_r)
open LibAccCoverB (sumN sum_add sum_le)
open LibAccTernPar (sum_congr sub_rt)
open LibAccZs4Q (dlt beq_ne beq_self sum_dlt sum_md)
open LibAccZs4C (dlt_self dlt_ne)
open LibAccZs4G (inS ble_t and_l seg_sum seg_uniq seg_one pick_split)

/-- the 0/1 indicator of a block: segment i of length L, local set Y. -/
def blk (L i : Nat) (Y : Nat → Bool) (j : Nat) : Nat := cond (inS L i j) (cond (Y (j - i * L)) 1 0) 0

theorem cm (c : Bool) (a x : Nat) : cond c a 0 * x = cond c (a * x) 0 := by
  cases c
  · exact Nat.zero_mul x
  · rfl

theorem blk_le (L i : Nat) (Y : Nat → Bool) (j : Nat) : blk L i Y j ≤ cond (inS L i j) 1 0 := by
  unfold blk
  cases inS L i j
  · exact Nat.le_refl 0
  · cases Y (j - i * L)
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1

theorem blk_sum (L i n : Nat) (Y : Nat → Bool) (G : Nat → Nat) (hn : (i + 1) * L ≤ n) :
    sumN (fun j => blk L i Y j * G j) n = sumN (fun k => cond (Y k) 1 0 * G (i * L + k)) L := by
  rw [sum_congr _ (fun j => cond (inS L i j) (cond (Y (j - i * L)) 1 0 * G j) 0) n (fun j _ => by unfold blk; exact cm _ _ _),
    seg_sum L i n _ hn]
  exact sum_congr _ _ L (fun k _ => by rw [sub_rt])

theorem in_seg (L i o : Nat) (ho : o < L) : inS L i (i * L + o) = true := by
  show (Nat.ble (i * L) (i * L + o) && Nat.ble (i * L + o + 1) (i * L + L)) = true
  rw [ble_t (Nat.le_add_right _ _), ble_t (show i * L + o + 1 ≤ i * L + L from Nat.add_le_add_left ho _)]
  rfl

theorem dlt_blk (L i o j : Nat) (ho : o < L) : dlt j (i * L + o) = blk L i (fun k => Nat.beq k o) j := by
  unfold blk
  cases h : inS L i j
  · match Nat.decEq j (i * L + o) with
    | isTrue q =>
      rw [q, in_seg L i o ho] at h
      exact absurd h (by decide)
    | isFalse q => exact dlt_ne j _ q
  · have a1 : i * L ≤ j := Nat.le_of_ble_eq_true (and_l h)
    obtain ⟨k, hk⟩ := Nat.le.dest a1
    subst hk
    show dlt (i * L + k) (i * L + o) = cond (Nat.beq (i * L + k - i * L) o) 1 0
    rw [sub_rt]
    match Nat.decEq k o with
    | isTrue q => rw [q, dlt_self, beq_self]; rfl
    | isFalse q =>
      have hne : i * L + k ≠ i * L + o := fun e =>
        q ((sub_rt (i * L) k).symm.trans ((congrArg (fun z => z - i * L) e).trans (sub_rt (i * L) o)))
      rw [dlt_ne _ _ hne, beq_ne k o q]
      rfl

theorem pick_blk (L i o j : Nat) (Y : Nat → Bool) (ho : o < L) (hY : Y o = true) :
    blk L i (fun k => Y k && !Nat.beq k o) j + dlt j (i * L + o) = blk L i Y j := by
  rw [dlt_blk L i o j ho]
  unfold blk
  cases inS L i j
  · rfl
  · exact pick_split Y o hY (j - i * L)

/-- a block's weighted sum is the local sum. -/
theorem blk_zs (L i n t : Nat) (Y : Nat → Bool) (g : Nat → Nat → Nat) (hn : (i + 1) * L ≤ n)
    (h : md 6 (LibAccDavCover.sumG (fun k => g (i * L + k)) Y t L) = 0) :
    md 6 (sumN (fun j => blk L i Y j * g j t) n) = 0 := by
  rw [blk_sum L i n Y (fun j => g j t) hn, ← LibAccZs4B.sumG_sumN (fun k => g (i * L + k)) Y t L]
  exact h

theorem blk_size (L i n : Nat) (Y : Nat → Bool) (hn : (i + 1) * L ≤ n) :
    sumN (fun j => blk L i Y j) n = sumN (fun k => cond (Y k) 1 0) L := by
  have e := blk_sum L i n Y (fun _ => 1) hn
  rw [sum_congr _ (fun j => blk L i Y j) n (fun j _ => Nat.mul_one _),
    sum_congr (fun k => cond (Y k) 1 0 * 1) _ L (fun k _ => Nat.mul_one _)] at e
  exact e

theorem four_cases : ∀ v : Nat, v < 4 → v ≠ 1 → v ≠ 2 → v ≠ 3 → v = 0
  | 0, _, _, _, _ => rfl
  | 1, _, h, _, _ => absurd rfl h
  | 2, _, _, h, _ => absurd rfl h
  | 3, _, _, _, h => absurd rfl h
  | k + 4, h, _, _, _ => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ h)))) (Nat.not_succ_le_zero k)

/-- search: some i < m has q i, or none. -/
theorem srch1 (q : Nat → Bool) : ∀ m, (∃ i, i < m ∧ q i = true) ∨ (∀ i, i < m → q i = false)
  | 0 => .inr (fun i hi => absurd hi (Nat.not_lt_zero i))
  | k + 1 => by
    cases e : q k
    · match srch1 q k with
      | .inl ⟨i, hi, qi⟩ => exact .inl ⟨i, Nat.lt_succ_of_lt hi, qi⟩
      | .inr h => exact .inr (fun i hi => match Nat.lt_or_ge i k with
          | .inl l => h i l
          | .inr g => (Nat.le_antisymm (Nat.le_of_lt_succ hi) g) ▸ e)
    · exact .inl ⟨k, Nat.lt_succ_self k, e⟩

/-- search: two distinct indices with q, or all indices with q equal one index i0. -/
theorem srch2 (q : Nat → Bool) : ∀ m, (∃ i i', i < m ∧ i' < m ∧ i ≠ i' ∧ q i = true ∧ q i' = true) ∨
    (∃ i0, ∀ i, i < m → q i = true → i = i0)
  | 0 => .inr ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1 => by
    match srch2 q k with
    | .inl ⟨i, i', hi, hi', hne, qi, qi'⟩ => exact .inl ⟨i, i', Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hi', hne, qi, qi'⟩
    | .inr ⟨i0, h0⟩ =>
      cases e : q k
      · refine .inr ⟨i0, fun i hi qi => ?_⟩
        match Nat.lt_or_ge i k with
        | .inl l => exact h0 i l qi
        | .inr g =>
          have : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
          rw [this, e] at qi
          exact absurd qi (by decide)
      · match srch1 q k with
        | .inl ⟨i, hi, qi⟩ =>
          exact .inl ⟨i, k, Nat.lt_succ_of_lt hi, Nat.lt_succ_self k, fun h => Nat.lt_irrefl k (h ▸ hi), qi, e⟩
        | .inr h =>
          refine .inr ⟨k, fun i hi qi => ?_⟩
          match Nat.lt_or_ge i k with
          | .inl l => rw [h i l] at qi; exact absurd qi (by decide)
          | .inr g => exact Nat.le_antisymm (Nat.le_of_lt_succ hi) g

theorem one_zero (S : Nat) (h : md 4 (S + 1) = 1) : md 4 S = 0 := by
  have e1 : md 4 (S + 4 * 1) = md 4 S := md_add_mul (by decide) S 1
  rw [show S + 4 * 1 = (S + 1) + 3 by lib_nat, ← md_add_l (by decide), h] at e1
  exact e1.symm

theorem beq_t {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem rdist (a b c : Nat) : (a + b) * c = a * c + b * c := by lib_nat

theorem cond_le1 (c : Bool) : cond c 1 0 ≤ 1 := by cases c <;> decide

theorem or_t {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact .inr h
  · exact .inl rfl

theorem or_f {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a
  · exact ⟨rfl, h⟩
  · exact absurd (show true = false from h) (by decide)

theorem ne_of_beq_f {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun e => by
  rw [e, beq_self] at h
  exact absurd h (by decide)

/-- **The quadratic zero-sum theorem, from blocks.** -/
theorem quad_core (n B L m : Nat) (g : Nat → Nat → Nat) (Y : Nat → Nat → Bool) (o : Nat → Nat)
    (hb : ∀ i, i < m → o i < L ∧ Y i (o i) = true ∧
      ∀ b, b < B → md 6 (LibAccDavCover.sumG (fun k => g (i * L + k)) (Y i) b L) = 0)
    (hn : m * L ≤ n) (hN : 2 * 6 ^ B * 15 ^ m < 4 ^ m * (2 ^ m * 2 ^ m)) :
    ∃ x : Nat → Nat, (∀ j, j < n → x j ≤ 1) ∧ (∀ t, t < B → md 6 (sumN (fun j => x j * g j t) n) = 0) ∧
      (md 4 (sumN x n) = 2 ∨ md 4 (sumN x n) = 3) := by
  have hL : ∀ i, i < m → (i + 1) * L ≤ n := fun i hi => Nat.le_trans (Nat.mul_le_mul_right L hi) hn
  have he : ∀ i, i < m → i * L + o i < n := fun i hi => by
    have h1 := hL i hi
    rw [show (i + 1) * L = i * L + L by lib_nat] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hb i hi).1 _) h1
  match srch1 (fun i => Nat.beq (md 4 (sumN (fun k => cond (Y i k) 1 0) L)) 2 ||
      Nat.beq (md 4 (sumN (fun k => cond (Y i k) 1 0) L)) 3) m with
  | .inl ⟨i, hi, qi⟩ =>
    refine ⟨blk L i (Y i), fun j _ => Nat.le_trans (blk_le L i (Y i) j) (cond_le1 _),
      fun t ht => blk_zs L i n t (Y i) g (hL i hi) ((hb i hi).2.2 t ht), ?_⟩
    rw [blk_size L i n (Y i) (hL i hi)]
    match or_t qi with
    | .inl h => exact .inl (beq_t h)
    | .inr h => exact .inr (beq_t h)
  | .inr hno =>
    match srch2 (fun i => Nat.beq (md 4 (sumN (fun k => cond (Y i k) 1 0) L)) 1) m with
    | .inl ⟨i, i', hi, hi', hne, qi, qi'⟩ =>
      refine ⟨fun j => blk L i (Y i) j + blk L i' (Y i') j, fun j _ => ?_, fun t ht => ?_, ?_⟩
      · refine Nat.le_trans (Nat.add_le_add (blk_le L i (Y i) j) (blk_le L i' (Y i') j)) ?_
        cases h1 : inS L i j
        · cases inS L i' j <;> decide
        · cases h2 : inS L i' j
          · decide
          · exact absurd (seg_uniq L i i' j h1 h2) hne
      · rw [sum_congr _ (fun j => blk L i (Y i) j * g j t + blk L i' (Y i') j * g j t) n
          (fun j _ => rdist (blk L i (Y i) j) (blk L i' (Y i') j) (g j t)),
          sum_add, ← md_add_l (by decide), ← md_add_r (by decide),
          blk_zs L i n t (Y i) g (hL i hi) ((hb i hi).2.2 t ht),
          blk_zs L i' n t (Y i') g (hL i' hi') ((hb i' hi').2.2 t ht)]
        rfl
      · left
        rw [sum_add, blk_size L i n (Y i) (hL i hi), blk_size L i' n (Y i') (hL i' hi'),
          ← md_add_l (by decide), ← md_add_r (by decide), beq_t qi, beq_t qi']
        rfl
    | .inr ⟨i0, h0⟩ =>
      have hsel : ∃ i1, (i1 < m → md 4 (sumN (fun k => cond (Y i1 k) 1 0) L) = 1) ∧
          ∀ i, i < m → i ≠ i1 → md 4 (sumN (fun k => cond (Y i k) 1 0) L) ≠ 1 := by
        cases e : Nat.beq (md 4 (sumN (fun k => cond (Y i0 k) 1 0) L)) 1
        · refine ⟨m, fun h => absurd h (Nat.lt_irrefl m), fun i hi _ h1 => ?_⟩
          have qi : Nat.beq (md 4 (sumN (fun k => cond (Y i k) 1 0) L)) 1 = true := by rw [h1]; exact beq_self 1
          rw [h0 i hi qi] at qi
          rw [qi] at e
          exact absurd e (by decide)
        · refine ⟨i0, fun _ => beq_t e, fun i hi hne h1 => hne (h0 i hi ?_)⟩
          rw [h1]; exact beq_self 1
      obtain ⟨i1, hi1, hz1⟩ := hsel
      have hsz0 : ∀ i, i < m → i ≠ i1 → md 4 (sumN (fun k => cond (Y i k) 1 0) L) = 0 := fun i hi hne => by
        have f1 := or_f (hno i hi)
        exact four_cases _ (md_lt (by decide) _) (hz1 i hi hne) (ne_of_beq_f f1.1) (ne_of_beq_f f1.2)
      obtain ⟨P, M, hPM, hP, hQ⟩ := LibAccZ6Jzs.jzs4 B (fun i t => g (i * L + o i) t) m hN
      have key : ∀ i, i < m → ∀ j, blk L i (fun k => Y i k && !Nat.beq k (o i)) j + dlt j (i * L + o i) =
          blk L i (Y i) j := fun i hi j => pick_blk L i (o i) j (Y i) (hb i hi).1 (hb i hi).2.1
      have sizeR : ∀ i, i < m → sumN (fun j => blk L i (fun k => Y i k && !Nat.beq k (o i)) j) n + 1 =
          sumN (fun k => cond (Y i k) 1 0) L := fun i hi => by
        have d1 := sum_dlt (i * L + o i) (fun _ => 1) n (he i hi)
        have s1 : sumN (fun j => blk L i (fun k => Y i k && !Nat.beq k (o i)) j) n + 1 =
            sumN (fun j => blk L i (fun k => Y i k && !Nat.beq k (o i)) j + dlt j (i * L + o i) * 1) n := by
          rw [sum_add, d1]
        rw [s1, sum_congr _ (fun j => blk L i (Y i) j) n (fun j _ => by rw [Nat.mul_one]; exact key i hi j)]
        exact blk_size L i n (Y i) (hL i hi)
      have hdis : ∀ j, j < n → sumN (fun i => dlt j (i * L + o i) + blk L i (fun k => Y i k && !Nat.beq k (o i)) j) m ≤ 1 :=
        fun j _ => by
          rw [sum_congr _ (fun i => blk L i (Y i) j) m (fun i hi => by rw [Nat.add_comm]; exact key i hi j)]
          exact Nat.le_trans (sum_le _ _ m (fun i _ => blk_le L i (Y i) j)) (seg_one L j m)
      have hz : ∀ i, i < m → ∀ t, t < B →
          md 6 (sumN (fun j => blk L i (fun k => Y i k && !Nat.beq k (o i)) j * g j t) n + g (i * L + o i) t) = 0 :=
        fun i hi t ht => by
          have d := sum_dlt (i * L + o i) (fun j => g j t) n (he i hi)
          rw [← d, ← sum_add, sum_congr _ (fun j => blk L i (Y i) j * g j t) n (fun j _ => by rw [← key i hi j]; lib_nat)]
          exact blk_zs L i n t (Y i) g (hL i hi) ((hb i hi).2.2 t ht)
      have hs : ∀ i, i < m → i ≠ i1 → md 4 (sumN (fun j => blk L i (fun k => Y i k && !Nat.beq k (o i)) j) n + 1) = 0 :=
        fun i hi hne => by rw [sizeR i hi]; exact hsz0 i hi hne
      have hs0 : i1 < m → md 4 (sumN (fun j => blk L i1 (fun k => Y i1 k && !Nat.beq k (o i1)) j) n) = 0 :=
        fun h => one_zero _ (by rw [sizeR i1 h]; exact hi1 h)
      obtain ⟨c1, c2, c3⟩ := LibAccZs4C.compose2 n m B i1 g (fun i => i * L + o i)
        (fun i j => blk L i (fun k => Y i k && !Nat.beq k (o i)) j) P M hPM hdis he hz hs hs0 hP hQ
      exact ⟨fun j => sumN (fun i => P i * dlt j (i * L + o i) + M i * blk L i (fun k => Y i k && !Nat.beq k (o i)) j) m,
        c1, c2, c3⟩

/-- **zs4_hard, quadratic version.** Any (28 B + 11)(10 B + 1) vectors of Z_6^B contain a 0/1 selection that sums to
  0 mod 6 in every coordinate and has size 2 or 3 mod 4. -/
theorem zs4_quad (n B : Nat) (g : Nat → Nat → Nat) (hn : (28 * B + 11) * (10 * B + 1) ≤ n) :
    ∃ x : Nat → Nat, (∀ j, j < n → x j ≤ 1) ∧ (∀ t, t < B → md 6 (sumN (fun j => x j * g j t) n) = 0) ∧
      (md 4 (sumN x n) = 2 ∨ md 4 (sumN x n) = 3) := by
  obtain ⟨Y, o, h⟩ := LibAccZs4B.blocks B g (28 * B + 11)
  refine quad_core n B (10 * B + 1) (28 * B + 11) g Y o h hn ?_
  rw [LibAccJzsLin.pow16]
  exact LibAccJzsLin.gap B 0

end LibAccZs4Quad

#print axioms LibAccZs4Quad.cm
#print axioms LibAccZs4Quad.blk_le
#print axioms LibAccZs4Quad.blk_sum
#print axioms LibAccZs4Quad.in_seg
#print axioms LibAccZs4Quad.dlt_blk
#print axioms LibAccZs4Quad.pick_blk
#print axioms LibAccZs4Quad.blk_zs
#print axioms LibAccZs4Quad.blk_size
#print axioms LibAccZs4Quad.four_cases
#print axioms LibAccZs4Quad.srch1
#print axioms LibAccZs4Quad.srch2
#print axioms LibAccZs4Quad.one_zero
#print axioms LibAccZs4Quad.beq_t
#print axioms LibAccZs4Quad.rdist
#print axioms LibAccZs4Quad.cond_le1
#print axioms LibAccZs4Quad.or_t
#print axioms LibAccZs4Quad.or_f
#print axioms LibAccZs4Quad.ne_of_beq_f
#print axioms LibAccZs4Quad.quad_core
#print axioms LibAccZs4Quad.zs4_quad
