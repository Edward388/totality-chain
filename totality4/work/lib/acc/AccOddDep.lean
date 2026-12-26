/-
  lib/acc/AccOddDep.lean — T46 shared library, P vs NP cell 5' (round 1266, ladder J3: odd-support relations mod 3).
  odd_dep: among N > 2m vectors of F_3^m there is a relation sum s_i v_i = 0 mod 3 with coefficients s_i in {1, 2},
  distinct indices below N and an odd number of terms (2m + 1 is sharp: two copies of each unit vector).
  Proof: greedy basis (AccF3Greedy), coefficients of the other vectors (AccF3Span.coef), AccOddCore.odd_core on
  them, and the relation (j, 1) :: relT (one vector), or (j, 1) :: (j', s) :: relT (a sum or a difference).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Greedy
import lib.acc.AccTypeWiresN
namespace LibAccOddDep
open LibMod (md md_add md_mul_l md_mul_r md_lt md_md)
open LibAccCoverB (sumN)
open LibAccF3Span (lc three_pos md3_sum)
open LibAccTernPar (sum_congr nz wt ad3 sb3)

/-- A relation: list of (index, coefficient) with coefficient 1 or 2 (= -1). -/
def sumL (v : Nat → Nat → Nat) (t : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x :: L => x.2 * v x.1 t + sumL v t L

def AllL (P : Nat × Nat → Prop) : List (Nat × Nat) → Prop
  | [] => True
  | x :: L => P x ∧ AllL P L

/-- First components pairwise distinct. -/
def DistL : List (Nat × Nat) → Prop
  | [] => True
  | x :: L => AllL (fun y => y.1 ≠ x.1) L ∧ DistL L

/-- The tail of a relation: (b p, 2 c p mod 3) for the p < r with c p nonzero. -/
def relT (b : Nat → Nat) (c : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | p + 1 => cond (Nat.beq (c p) 0) (relT b c p) ((b p, (2 * c p) % 3) :: relT b c p)

theorem allL_mono {P Q : Nat × Nat → Prop} (h : ∀ x, P x → Q x) : ∀ L, AllL P L → AllL Q L
  | [], _ => trivial
  | x :: L, hL => ⟨h x hL.1, allL_mono h L hL.2⟩

theorem relT_sum (v : Nat → Nat → Nat) (b c : Nat → Nat) (t : Nat) : ∀ r : Nat,
    md 3 (sumL v t (relT b c r)) = md 3 (2 * lc v b r c t)
  | 0 => rfl
  | p + 1 => by
    show md 3 (sumL v t (cond (Nat.beq (c p) 0) (relT b c p) ((b p, (2 * c p) % 3) :: relT b c p)))
      = md 3 (2 * (lc v b p c t + c p * v (b p) t))
    cases hc : Nat.beq (c p) 0
    · show md 3 ((2 * c p) % 3 * v (b p) t + sumL v t (relT b c p)) = md 3 (2 * (lc v b p c t + c p * v (b p) t))
      rw [md_add three_pos, relT_sum v b c t p, ← md_add three_pos, LibNatMod.mod_eq_md three_pos,
        md_add three_pos, md_mul_l three_pos, ← md_add three_pos]
      exact congrArg (md 3) (by lib_nat)
    · show md 3 (sumL v t (relT b c p)) = md 3 (2 * (lc v b p c t + c p * v (b p) t))
      rw [LibMod.beq_true hc, relT_sum v b c t p, Nat.zero_mul, Nat.add_zero]

theorem relT_len (b c : Nat → Nat) (hc : ∀ p, c p < 3) : ∀ r : Nat, (relT b c r).length = wt c r
  | 0 => rfl
  | p + 1 => by
    show (cond (Nat.beq (c p) 0) (relT b c p) ((b p, (2 * c p) % 3) :: relT b c p)).length = wt c p + nz (c p)
    unfold nz
    cases Nat.beq (c p) 0
    · exact congrArg Nat.succ (relT_len b c hc p)
    · exact relT_len b c hc p

theorem relT_idx (b c : Nat → Nat) (hc3 : ∀ p, c p < 3) (P : Nat → Prop) : ∀ r : Nat, (∀ p, p < r → P (b p)) →
    AllL (fun x => P x.1 ∧ (x.2 = 1 ∨ x.2 = 2)) (relT b c r)
  | 0, _ => trivial
  | p + 1, h => by
    show AllL _ (cond (Nat.beq (c p) 0) (relT b c p) ((b p, (2 * c p) % 3) :: relT b c p))
    have ih := relT_idx b c hc3 P p (fun q hq => h q (Nat.lt_succ_of_lt hq))
    cases hc : Nat.beq (c p) 0
    · refine ⟨⟨h p (Nat.lt_succ_self p), ?_⟩, ih⟩
      show (2 * c p) % 3 = 1 ∨ (2 * c p) % 3 = 2
      have hne : c p ≠ 0 := fun e => by rw [e] at hc; exact Bool.noConfusion hc
      exact nz12 (c p) (hc3 p) hne
    · exact ih
where
  nz12 (x : Nat) (hx : x < 3) (h : x ≠ 0) : (2 * x) % 3 = 1 ∨ (2 * x) % 3 = 2 := by
    match x, hx, h with
    | 0, _, h0 => exact absurd rfl h0
    | 1, _, _ => exact Or.inr rfl
    | 2, _, _ => exact Or.inl rfl
    | k + 3, hl, _ => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hl))) (Nat.not_lt_zero k)


theorem relT_dist (b c : Nat → Nat) (hc3 : ∀ p, c p < 3) : ∀ r : Nat, (∀ p q, p < q → q < r → b p < b q) →
    DistL (relT b c r)
  | 0, _ => trivial
  | p + 1, h => by
    show DistL (cond (Nat.beq (c p) 0) (relT b c p) ((b p, (2 * c p) % 3) :: relT b c p))
    have ih := relT_dist b c hc3 p (fun q q' hq hq' => h q q' hq (Nat.lt_succ_of_lt hq'))
    cases Nat.beq (c p) 0
    · exact ⟨allL_mono (fun x hx => hx.1) _ (relT_idx b c hc3 (fun i => i ≠ b p) p
        (fun q hq => Nat.ne_of_lt (h q p hq (Nat.lt_succ_self p)))), ih⟩
    · exact ih

open LibAccIndepGreedy (cnt filt AllP len_filt allP_filt allP_filt_f allP_mono)
open LibAccF3Greedy (inB gb gb_le gb_cover gb_mono gb_indep)
open LibAccTypeWiresN (dn len_dn allP_dn beq_ne cnt_lt)

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases h : Nat.beq a b
  · cases h2 : Nat.beq b a
    · rfl
    · rw [LibMod.beq_true h2, LibMod.beq_self] at h; exact Bool.noConfusion h
  · rw [LibMod.beq_true h, LibMod.beq_self]

theorem cnt_congr (f g : Nat → Bool) (h : ∀ x, f x = g x) : ∀ l : List Nat, cnt f l = cnt g l
  | [] => rfl
  | q :: l => by
    show cond (f q) (cnt f l + 1) (cnt f l) = cond (g q) (cnt g l + 1) (cnt g l)
    rw [h q, cnt_congr f g h l]

theorem cnt_inB (b : Nat → Nat) (N : Nat) : ∀ r : Nat, cnt (inB b r) (dn N) ≤ r
  | 0 => Nat.le_of_eq (zero_cnt (dn N))
  | r + 1 => by
    have s := LibAccConfDeg.cnt_or (inB b r) (fun j => Nat.beq (b r) j) (dn N)
    have e : cnt (inB b (r + 1)) (dn N) = cnt (fun q => inB b r q || Nat.beq (b r) q) (dn N) := rfl
    rw [e]
    refine Nat.le_trans s (Nat.add_le_add (cnt_inB b N r) ?_)
    rw [cnt_congr _ (fun q => Nat.beq q (b r)) (fun x => beq_comm (b r) x)]
    exact cnt_lt (b r) N
where
  zero_cnt : ∀ l : List Nat, cnt (inB b 0) l = 0
    | [] => rfl
    | _ :: l => zero_cnt l

/-- Strictly decreasing list. -/
def SD : List Nat → Prop
  | [] => True
  | a :: l => AllP (fun x => x < a) l ∧ SD l

theorem sd_dn : ∀ N : Nat, SD (dn N)
  | 0 => trivial
  | N + 1 => ⟨allP_dn N (fun _ h => h), sd_dn N⟩

theorem sd_filt (f : Nat → Bool) : ∀ l : List Nat, SD l → SD (filt f l)
  | [], _ => trivial
  | a :: l, h => by
    unfold filt
    cases f a
    · exact sd_filt f l h.2
    · exact ⟨allP_filt f l h.1, sd_filt f l h.2⟩

def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, q + 1 => nthD l q

theorem nth_allP {P : Nat → Prop} : ∀ (l : List Nat) (q : Nat), q < l.length → AllP P l → P (nthD l q)
  | [], q, h, _ => absurd h (Nat.not_lt_zero q)
  | _ :: _, 0, _, h => h.1
  | _ :: l, q + 1, hq, h => nth_allP l q (Nat.lt_of_succ_lt_succ hq) h.2

theorem nth_sd : ∀ (l : List Nat), SD l → ∀ q q', q < q' → q' < l.length → nthD l q' < nthD l q
  | [], _, _, q', _, h => absurd h (Nat.not_lt_zero q')
  | _ :: _, _, _, 0, hq, _ => absurd hq (Nat.not_lt_zero _)
  | _ :: l, h, 0, q' + 1, _, hq' => nth_allP l q' (Nat.lt_of_succ_lt_succ hq') h.1
  | _ :: l, h, q + 1, q' + 1, hqq, hq' => nth_sd l h.2 q q' (Nat.lt_of_succ_lt_succ hqq) (Nat.lt_of_succ_lt_succ hq')

theorem nth_inj (l : List Nat) (h : SD l) (q q' : Nat) (hq : q < l.length) (hq' : q' < l.length) (hne : q ≠ q') :
    nthD l q ≠ nthD l q' := by
  cases Nat.lt_or_ge q q' with
  | inl lt => exact Nat.ne_of_gt (nth_sd l h q q' lt hq')
  | inr ge =>
    have lt : q' < q := Nat.lt_of_le_of_ne ge (fun e => hne e.symm)
    exact Nat.ne_of_lt (nth_sd l h q' q lt hq)

theorem md3_three (x : Nat) : md 3 (3 * x) = 0 := by
  have := LibMod.md_add_mul three_pos 0 x
  rw [Nat.zero_add] at this; exact this

theorem lc_lin (v : Nat → Nat → Nat) (b a a' e : Nat → Nat) (s r t : Nat) (he : ∀ p, md 3 (e p) = md 3 (a p + s * a' p)) :
    md 3 (lc v b r e t) = md 3 (lc v b r a t + s * lc v b r a' t) := by
  unfold lc
  rw [LibAccF3Greedy.sum_mul_l, ← LibAccCoverB.sum_add]
  exact md3_sum _ _ r (fun p _ => by
    rw [← md_mul_l three_pos, he p, md_mul_l three_pos]
    exact congrArg (md 3) (by lib_nat))

theorem mod3_lt (x : Nat) : x % 3 < 3 := by rw [LibNatMod.mod_eq_md three_pos]; exact md_lt three_pos x

/-- Closing a relation mod 3: a + 2 x = 0 when a = x. -/
theorem close1 (V L : Nat) (h : md 3 L = md 3 V) : md 3 (1 * V + md 3 (2 * L)) = 0 := by
  rw [← md_mul_r three_pos, h, md_mul_r three_pos, LibMod.md_add_r three_pos,
    show 1 * V + 2 * V = 3 * V by lib_nat]
  exact md3_three V

theorem close2 (A B S L : Nat) (hS : md 3 S = md 3 (2 * L)) (hL : md 3 L = md 3 (A + B)) : md 3 (A + (B + S)) = 0 := by
  rw [show A + (B + S) = A + B + S by lib_nat, LibMod.md_add_r three_pos (A + B) S |>.symm, hS, ← md_mul_r three_pos, hL,
    md_mul_r three_pos, LibMod.md_add_r three_pos, show A + B + 2 * (A + B) = 3 * (A + B) by lib_nat]
  exact md3_three _

/-- **odd_dep.** Among N > 2m vectors of F_3^m (entries below 3) there is a relation sum s_i v_i = 0 mod 3 with
    coefficients s_i in {1, 2}, distinct indices below N, and an odd number of terms. -/
theorem odd_dep (m N : Nat) (v : Nat → Nat → Nat) (hN : 2 * m < N) :
    ∃ L : List (Nat × Nat), md 2 L.length = 1 ∧ AllL (fun x => x.1 < N ∧ (x.2 = 1 ∨ x.2 = 2)) L ∧ DistL L ∧
      ∀ t, t < m → md 3 (sumL v t L) = 0 := by
  have hr := gb_le v m N
  have hmono := gb_mono v m N
  generalize hG : gb v m N = G at hr hmono
  have hcov : ∀ j, j < N → inB G.2 G.1 j = true ∨ LibAccF3Span.spanB v G.2 G.1 m (v j) = true :=
    fun j hj => hG ▸ gb_cover v m N j hj
  generalize G.1 = r at hr hmono hcov
  generalize G.2 = b at hmono hcov
  let J := filt (fun j => !inB b r j) (dn N)
  have hlen : J.length + cnt (inB b r) (dn N) = N := (len_filt (inB b r) (dn N)).trans (len_dn N)
  have hrk : r < J.length := by
    have h1 := cnt_inB b N r
    have h2 : r + r < J.length + r := by
      refine Nat.lt_of_lt_of_le ?_ (Nat.le_trans (Nat.le_of_eq hlen.symm) (Nat.add_le_add_left h1 _))
      exact Nat.lt_of_le_of_lt (show r + r ≤ 2 * m by
        rw [show 2 * m = m + m by lib_nat]; exact Nat.add_le_add hr hr) hN
    exact Nat.lt_of_add_lt_add_right h2
  have hJ : AllP (fun j => (!inB b r j) = true ∧ j < N) J :=
    LibAccIndepGreedy.allP_and _ (allP_filt_f _ (dn N)) (allP_filt _ _ (allP_dn N (fun _ h => h)))
  have hsd : SD J := sd_filt _ (dn N) (sd_dn N)
  let idx : Nat → Nat := nthD J
  have hidx : ∀ q, q < J.length → (!inB b r (idx q)) = true ∧ idx q < N := fun q hq => nth_allP J q hq hJ
  have notB : ∀ q, q < J.length → inB b r (idx q) = false := fun q hq => by
    have := (hidx q hq).1
    cases h : inB b r (idx q)
    · rfl
    · rw [h] at this; exact Bool.noConfusion this
  have hspan : ∀ q, q < J.length → LibAccF3Span.spanB v b r m (v (idx q)) = true := fun q hq => by
    cases hcov (idx q) (hidx q hq).2 with
    | inl h => rw [notB q hq] at h; exact Bool.noConfusion h
    | inr h => exact h
  let c : Nat → Nat → Nat := fun q => LibAccF3Span.coef v b r m (v (idx q))
  have hc3 : ∀ q p, c q p < 3 := fun q p => LibAccF3Span.coef_lt _ _ _ _ _ p
  have hcs : ∀ q, q < J.length → ∀ t, t < m → md 3 (lc v b r (c q) t) = md 3 (v (idx q) t) :=
    fun q hq => LibAccF3Span.coef_spec v b r m _ (hspan q hq)
  have hneG : ∀ q, q < J.length → ∀ e : Nat → Nat, (∀ p, e p < 3) → AllL (fun x => x.1 ≠ idx q) (relT b e r) :=
    fun q hq e he3 => allL_mono (fun x hx => hx.1) _ (relT_idx b e he3 (fun i => i ≠ idx q) r (fun p hp => fun h => by
      have := LibAccOddCore.anyN_false _ r (notB q hq) p hp
      rw [h, LibMod.beq_self] at this
      exact Bool.noConfusion this))
  have hlt : ∀ e : Nat → Nat, (∀ p, e p < 3) → AllL (fun x => x.1 < N ∧ (x.2 = 1 ∨ x.2 = 2)) (relT b e r) :=
    fun e he3 => relT_idx b e he3 (fun i => i < N) r (fun p hp => hmono.1 p hp)
  have ho := LibAccOddCore.odd_core c r J.length (fun q p => hc3 q p) hrk
  unfold LibAccOddCore.oddB at ho
  cases hA : LibAccOddCore.anyN (fun j => Nat.beq (md 2 (wt (c j) r)) 0) J.length
  · rw [hA] at ho
    obtain ⟨q, hq, e1⟩ := LibAccOddCore.anyN_true _ _ ho
    obtain ⟨q', hq', e2⟩ := LibAccOddCore.anyN_true _ _ e1
    have hqq : Nat.beq q q' = false := by
      cases h : Nat.beq q q'
      · rfl
      · rw [h] at e2
        exact Bool.noConfusion e2
    have e3 : (Nat.beq (md 2 (wt (ad3 (c q) (c q')) r)) 1 || Nat.beq (md 2 (wt (sb3 (c q) (c q')) r)) 1) = true := by
      rw [hqq] at e2
      exact e2
    have hjj : idx q' ≠ idx q := fun h => nth_inj J hsd q q' hq hq' (fun e => by rw [e, LibMod.beq_self] at hqq; exact Bool.noConfusion hqq) h.symm
    have pair : ∀ (s : Nat) (e : Nat → Nat), (s = 1 ∨ s = 2) → (∀ p, e p < 3) → md 2 (wt e r) = 1 →
        (∀ p, md 3 (e p) = md 3 (c q p + s * c q' p)) →
        ∃ L : List (Nat × Nat), md 2 L.length = 1 ∧ AllL (fun x => x.1 < N ∧ (x.2 = 1 ∨ x.2 = 2)) L ∧ DistL L ∧
          ∀ t, t < m → md 3 (sumL v t L) = 0 := fun s e hs he3 hw hee => by
      refine ⟨(idx q, 1) :: (idx q', s) :: relT b e r, ?_, ⟨⟨(hidx q hq).2, Or.inl rfl⟩, ⟨(hidx q' hq').2, hs⟩, hlt e he3⟩,
        ⟨⟨hjj, hneG q hq e he3⟩, ⟨hneG q' hq' e he3, relT_dist b e he3 r hmono.2⟩⟩, fun t ht => ?_⟩
      · show md 2 ((relT b e r).length + 1 + 1) = 1
        rw [relT_len b e he3, show wt e r + 1 + 1 = wt e r + 2 * 1 from rfl, LibMod.md_add_mul LibAccGramF2.two_pos, hw]
      · show md 3 (1 * v (idx q) t + (s * v (idx q') t + sumL v t (relT b e r))) = 0
        have hL : md 3 (lc v b r e t) = md 3 (1 * v (idx q) t + s * v (idx q') t) := by
          rw [lc_lin v b (c q) (c q') e s r t hee, md_add three_pos, hcs q hq t ht, ← md_mul_r three_pos, hcs q' hq' t ht,
            md_mul_r three_pos, ← md_add three_pos, Nat.one_mul]
        exact close2 _ _ _ _ (relT_sum v b e t r) hL
    cases hX : Nat.beq (md 2 (wt (ad3 (c q) (c q')) r)) 1
    · rw [hX] at e3
      exact pair 2 (sb3 (c q) (c q')) (Or.inr rfl) (fun p => mod3_lt _) (LibMod.beq_true e3)
        (fun p => by show md 3 ((c q p + 2 * c q' p) % 3) = _; rw [LibNatMod.mod_eq_md three_pos, LibMod.md_md three_pos])
    · exact pair 1 (ad3 (c q) (c q')) (Or.inl rfl) (fun p => mod3_lt _) (LibMod.beq_true hX)
        (fun p => by show md 3 ((c q p + c q' p) % 3) = _; rw [LibNatMod.mod_eq_md three_pos, LibMod.md_md three_pos, Nat.one_mul])
  · obtain ⟨q, hq, e1⟩ := LibAccOddCore.anyN_true _ _ hA
    have hw : md 2 (wt (c q) r) = 0 := LibMod.beq_true e1
    refine ⟨(idx q, 1) :: relT b (c q) r, ?_, ⟨⟨(hidx q hq).2, Or.inl rfl⟩, hlt (c q) (hc3 q)⟩,
      ⟨hneG q hq (c q) (hc3 q), relT_dist b (c q) (hc3 q) r hmono.2⟩, fun t ht => ?_⟩
    · show md 2 ((relT b (c q) r).length + 1) = 1
      rw [relT_len b (c q) (hc3 q), LibMod.md_add LibAccGramF2.two_pos, hw]; rfl
    · show md 3 (1 * v (idx q) t + sumL v t (relT b (c q) r)) = 0
      rw [md_add three_pos, relT_sum, LibMod.md_add_l three_pos]
      exact close1 _ _ (hcs q hq t ht)

end LibAccOddDep

#print axioms LibAccOddDep.allL_mono
#print axioms LibAccOddDep.relT_sum
#print axioms LibAccOddDep.relT_len
#print axioms LibAccOddDep.relT_idx
#print axioms LibAccOddDep.relT_dist
#print axioms LibAccOddDep.beq_comm
#print axioms LibAccOddDep.cnt_congr
#print axioms LibAccOddDep.cnt_inB
#print axioms LibAccOddDep.sd_dn
#print axioms LibAccOddDep.sd_filt
#print axioms LibAccOddDep.nth_allP
#print axioms LibAccOddDep.nth_sd
#print axioms LibAccOddDep.nth_inj
#print axioms LibAccOddDep.md3_three
#print axioms LibAccOddDep.lc_lin
#print axioms LibAccOddDep.mod3_lt
#print axioms LibAccOddDep.close1
#print axioms LibAccOddDep.close2
#print axioms LibAccOddDep.odd_dep
