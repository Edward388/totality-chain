/-
  lib/acc/AccFamBig.lean — T46 shared library, P vs NP cell 5' (round 622). A gate bound for XOR-of-MOD_3 circuits
  (0/1 weights) computing b2 with few large gates, without Yu's condition and without independence: if the gates
  with more than s inputs number B, then n <= (M + 4) 2^B and M*M <= M + r*s*s for some M (fam_big). The large gates
  split the inputs into 2^B classes by which large gates contain them; a class of size >= n / 2^B is found by halving
  (cls, cls_half, cls_size; pw L r = 2^B, pw_eq). Four of its inputs are set aside, and the family of large gates
  drops out of the live-pair count on the rest (AccFamKill.fam_sum), leaving only small gates. Dependent large gates
  (W63e3') are allowed.
    cnt, cnt_succ, cnt_all, cnt_congr', cnt_split, qb, cls, pw, pw_eq, nb, cls_mono, cls_hom, cls_half, cls_size,
    pick, rmv, rmv_self, rmv_sub, rmv_keep, rmv_cnt, step, Lg, gsum_cnt', and_split, fam_big
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFamKill
namespace LibAccFamBig
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB upd bself bne)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le)
open LibAccMod3Gates (sz sz_gsum)
open LibAccLiveSum (kil)
open LibAccFamKill (ne_of_F)

/-- Number of points of x below n. -/
def cnt (x : Nat → Bool) (n : Nat) : Nat := cntS (fun _ => true) x n

theorem cnt_succ (x : Nat → Bool) (n : Nat) : cnt x (n + 1) = cnt x n + cond (x n) 1 0 := rfl

theorem cnt_all : ∀ n, cnt (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by rw [cnt_succ, cnt_all n]; rfl

theorem cnt_congr' (x y : Nat → Bool) : ∀ n, (∀ j, j < n → x j = y j) → cnt x n = cnt y n
  | 0, _ => rfl
  | n + 1, h => by
    rw [cnt_succ, cnt_succ, cnt_congr' x y n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem cnt_split (C T : Nat → Bool) : ∀ n,
    cnt C n = cnt (fun b => C b && T b) n + cnt (fun b => C b && !T b) n
  | 0 => rfl
  | n + 1 => by
    show cnt C n + cond (C n) 1 0 = (cnt (fun b => C b && T b) n + cond (C n && T n) 1 0)
      + (cnt (fun b => C b && !T b) n + cond (C n && !T n) 1 0)
    rw [cnt_split C T n]
    cases C n <;> cases T n <;> first | rfl | exact Nat.add_right_comm _ _ _

/-- The larger side of C split by gate k: true when the inputs of C inside S k are at least as many. -/
def qb (S : Nat → Nat → Bool) (C : Nat → Bool) (k n : Nat) : Bool :=
  Nat.ble (cnt (fun b => C b && !S k b) n) (cnt (fun b => C b && S k b) n)

/-- The class after the first k gates: each gate g < k with L g keeps the larger side. -/
def cls (S : Nat → Nat → Bool) (L : Nat → Bool) (n : Nat) : Nat → Nat → Bool
  | 0 => fun _ => true
  | k + 1 => fun b => cls S L n k b && (!L k || !xor (S k b) (qb S (cls S L n k) k n))

/-- 2 to the number of gates g < k with L g. -/
def pw (L : Nat → Bool) : Nat → Nat
  | 0 => 1
  | k + 1 => cond (L k) (pw L k + pw L k) (pw L k)

def nb (L : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => nb L k + cond (L k) 1 0

theorem pw_eq (L : Nat → Bool) : ∀ k, pw L k = 2 ^ nb L k
  | 0 => rfl
  | k + 1 => by
    show cond (L k) (pw L k + pw L k) (pw L k) = 2 ^ (nb L k + cond (L k) 1 0)
    rw [pw_eq L k]
    cases L k
    · rfl
    · exact (Nat.mul_two _).symm

theorem cls_mono (S : Nat → Nat → Bool) (L : Nat → Bool) (n k b : Nat) :
    ∀ d, cls S L n (k + d) b = true → cls S L n k b = true
  | 0, h => h
  | d + 1, h => by
    apply cls_mono S L n k b d
    have h' : (cls S L n (k + d) b && (!L (k + d) || !xor (S (k + d) b) (qb S (cls S L n (k + d)) (k + d) n))) = true := h
    revert h'
    cases cls S L n (k + d) b <;> intro h' <;> first | rfl | exact Bool.noConfusion h'

theorem cls_hom (S : Nat → Nat → Bool) (L : Nat → Bool) (n g k b : Nat) (hg : g < k) (hL : L g = true)
    (h : cls S L n k b = true) : S g b = qb S (cls S L n g) g n := by
  obtain ⟨d, hd⟩ := Nat.le.dest hg
  rw [← hd] at h
  have h2 : (cls S L n g b && (!L g || !xor (S g b) (qb S (cls S L n g) g n))) = true := cls_mono S L n (g + 1) b d h
  rw [hL] at h2
  revert h2
  cases cls S L n g b <;> cases S g b <;> cases qb S (cls S L n g) g n <;> intro h2 <;>
    first | rfl | exact Bool.noConfusion h2

theorem cls_half (S : Nat → Nat → Bool) (L : Nat → Bool) (n k : Nat) (hL : L k = true) :
    cnt (cls S L n k) n ≤ cnt (cls S L n (k + 1)) n + cnt (cls S L n (k + 1)) n := by
  rw [cnt_split (cls S L n k) (S k) n]
  cases e : qb S (cls S L n k) k n
  · have hc : cnt (cls S L n (k + 1)) n = cnt (fun b => cls S L n k b && !S k b) n :=
      cnt_congr' _ _ n (fun j _ => by
        show (cls S L n k j && (!L k || !xor (S k j) (qb S (cls S L n k) k n))) = (cls S L n k j && !S k j)
        rw [hL, e]; cases S k j <;> rfl)
    rw [hc]
    exact Nat.add_le_add_right (Nat.le_of_lt (LibAccPairSum.ble_false (cnt (fun b => cls S L n k b && !S k b) n)
      (cnt (fun b => cls S L n k b && S k b) n) e)) _
  · have hc : cnt (cls S L n (k + 1)) n = cnt (fun b => cls S L n k b && S k b) n :=
      cnt_congr' _ _ n (fun j _ => by
        show (cls S L n k j && (!L k || !xor (S k j) (qb S (cls S L n k) k n))) = (cls S L n k j && S k j)
        rw [hL, e]; cases S k j <;> rfl)
    rw [hc]
    exact Nat.add_le_add_left (Nat.le_of_ble_eq_true e) _

/-- **The class keeps a 2^(-B) share of the inputs.** -/
theorem cls_size (S : Nat → Nat → Bool) (L : Nat → Bool) (n : Nat) : ∀ k, n ≤ cnt (cls S L n k) n * pw L k
  | 0 => by
    show n ≤ cnt (fun _ => true) n * 1
    rw [cnt_all, Nat.mul_one]; exact Nat.le_refl n
  | k + 1 => by
    have ih := cls_size S L n k
    show n ≤ cnt (cls S L n (k + 1)) n * cond (L k) (pw L k + pw L k) (pw L k)
    cases hL : L k
    · have hc : cnt (cls S L n (k + 1)) n = cnt (cls S L n k) n := cnt_congr' _ _ n (fun j _ => by
        show (cls S L n k j && (!L k || !xor (S k j) (qb S (cls S L n k) k n))) = cls S L n k j
        rw [hL]; cases cls S L n k j <;> rfl)
      rw [hc]; exact ih
    · have h2 := cls_half S L n k hL
      refine Nat.le_trans ih (Nat.le_trans (Nat.mul_le_mul_right (pw L k) h2) (Nat.le_of_eq ?_))
      show (cnt (cls S L n (k + 1)) n + cnt (cls S L n (k + 1)) n) * pw L k
        = cnt (cls S L n (k + 1)) n * (pw L k + pw L k)
      rw [Nat.mul_comm, Nat.left_distrib, Nat.left_distrib, Nat.mul_comm (pw L k)]

theorem pick (C : Nat → Bool) : ∀ n, 0 < cnt C n → ∃ u, u < n ∧ C u = true
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    cases e : C n
    · have h2 : 0 < cnt C n + cond (C n) 1 0 := h
      rw [e] at h2
      obtain ⟨u, hu, hc⟩ := pick C n h2
      exact ⟨u, Nat.lt_succ_of_lt hu, hc⟩
    · exact ⟨n, Nat.lt_succ_self n, e⟩

/-- Remove u from C. -/
def rmv (C : Nat → Bool) (u : Nat) : Nat → Bool := upd C u false

theorem rmv_self (C : Nat → Bool) (u : Nat) : rmv C u u = false := by
  show cond (Nat.beq u u) false (C u) = false
  rw [bself u]
  rfl

theorem rmv_sub (C : Nat → Bool) (u j : Nat) (h : rmv C u j = true) : C j = true := by
  have h' : cond (Nat.beq j u) false (C j) = true := h
  revert h'
  cases Nat.beq j u <;> intro h' <;> first | exact h' | exact Bool.noConfusion h'

theorem rmv_keep (C : Nat → Bool) (u j : Nat) (h : C j = false) : rmv C u j = false := by
  show cond (Nat.beq j u) false (C j) = false
  cases Nat.beq j u
  · exact h
  · rfl

theorem rmv_cnt (C : Nat → Bool) (u n : Nat) (hu : u < n) (hC : C u = true) : cnt (rmv C u) n + 1 = cnt C n := by
  have h1 := LibAccFamKill.cnt_upd (fun _ => true) (rmv C u) u n (rmv_self C u) hu
  have h2 : cnt (upd (rmv C u) u true) n = cnt C n := cnt_congr' _ _ n (fun j _ => by
    show cond (Nat.beq j u) true (cond (Nat.beq j u) false (C j)) = C j
    cases e : Nat.beq j u
    · rfl
    · rw [LibAccFacetList.beqT j u e]; exact hC.symm)
  exact h1.symm.trans h2

theorem step (C : Nat → Bool) (n k : Nat) (h : k + 1 ≤ cnt C n) :
    ∃ u, u < n ∧ C u = true ∧ k ≤ cnt (rmv C u) n ∧ cnt (rmv C u) n + 1 = cnt C n := by
  obtain ⟨u, hu, hc⟩ := pick C n (Nat.lt_of_lt_of_le (Nat.succ_pos k) h)
  have e := rmv_cnt C u n hu hc
  refine ⟨u, hu, hc, ?_, e⟩
  rw [← e] at h
  exact Nat.le_of_succ_le_succ h

/-- Large gates among g < r. -/
def Lg (S : Nat → Nat → Bool) (n r s : Nat) (g : Nat) : Bool := Nat.blt g r && Nat.ble (s + 1) (sz (S g) n)

theorem gsum_cnt' (x : Nat → Bool) : ∀ n, gsum (fun b => ind (x b)) n = cnt x n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun b => ind (x b)) n + ind (x n) = cnt x n + cond (x n) 1 0
    rw [gsum_cnt' x n]; rfl

theorem and_split (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  revert h; cases a <;> cases b <;> intro h <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

/-- **Few large gates, dependent or not.** With B large gates (more than s inputs), pw = 2^B (pw_eq). -/
theorem fam_big (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n)) :
    ∃ M, n ≤ (M + 4) * pw (Lg S n r s) r ∧ M * M ≤ M + r * (s * s) := by
  have hsz := cls_size S (Lg S n r s) n r
  have hom : ∀ b, cls S (Lg S n r s) n r b = true → ∀ g, Lg S n r s g = true →
      S g b = qb S (cls S (Lg S n r s) n g) g n := fun b hb g hg =>
    cls_hom S (Lg S n r s) n g r b (Nat.le_of_ble_eq_true (and_split _ _ hg).1) hg hb
  generalize cls S (Lg S n r s) n r = C at hsz hom
  cases Nat.lt_or_ge (cnt C n) 4 with
  | inl h4 => exact ⟨0, Nat.le_trans hsz (Nat.mul_le_mul_right _ (Nat.le_of_lt h4)), Nat.zero_le _⟩
  | inr h4 =>
    obtain ⟨u1, n1, c1, k1, e1⟩ := step C n 3 h4
    obtain ⟨u2, n2, c2, k2, e2⟩ := step (rmv C u1) n 2 k1
    obtain ⟨u3, n3, c3, k3, e3⟩ := step (rmv (rmv C u1) u2) n 1 k2
    obtain ⟨u4, n4, c4, _, e4⟩ := step (rmv (rmv (rmv C u1) u2) u3) n 0 k3
    have subF : ∀ b, rmv (rmv (rmv (rmv C u1) u2) u3) u4 b = true → C b = true := fun b hb =>
      rmv_sub _ _ _ (rmv_sub _ _ _ (rmv_sub _ _ _ (rmv_sub _ _ _ hb)))
    have m1 : C u1 = true := c1
    have m2 : C u2 = true := rmv_sub _ _ _ c2
    have m3 : C u3 = true := rmv_sub _ _ _ (rmv_sub _ _ _ c3)
    have m4 : C u4 = true := rmv_sub _ _ _ (rmv_sub _ _ _ (rmv_sub _ _ _ c4))
    have f1 := rmv_keep _ u4 u1 (rmv_keep _ u3 u1 (rmv_keep _ u2 u1 (rmv_self C u1)))
    have f2 := rmv_keep _ u4 u2 (rmv_keep _ u3 u2 (rmv_self (rmv C u1) u2))
    have f3 := rmv_keep _ u4 u3 (rmv_self (rmv (rmv C u1) u2) u3)
    have f4 := rmv_self (rmv (rmv (rmv C u1) u2) u3) u4
    have d21 : u2 ≠ u1 := ne_of_F _ u2 u1 c2 (rmv_self C u1)
    have d31 : u3 ≠ u1 := ne_of_F _ u3 u1 c3 (rmv_keep _ u2 u1 (rmv_self C u1))
    have d32 : u3 ≠ u2 := ne_of_F _ u3 u2 c3 (rmv_self (rmv C u1) u2)
    have d41 : u4 ≠ u1 := ne_of_F _ u4 u1 c4 (rmv_keep _ u3 u1 (rmv_keep _ u2 u1 (rmv_self C u1)))
    have d42 : u4 ≠ u2 := ne_of_F _ u4 u2 c4 (rmv_keep _ u3 u2 (rmv_self (rmv C u1) u2))
    have d43 : u4 ≠ u3 := ne_of_F _ u4 u3 c4 (rmv_self (rmv (rmv C u1) u2) u3)
    have hU : ∀ g, (Lg S n r s g && qb S (cls S (Lg S n r s) n g) g n) = true →
        S g u1 = true ∧ S g u2 = true ∧ S g u3 = true ∧ S g u4 = true := by
      intro g hg
      obtain ⟨hL, hq⟩ := and_split _ _ hg
      exact ⟨(hom u1 m1 g hL).trans hq, (hom u2 m2 g hL).trans hq, (hom u3 m3 g hL).trans hq, (hom u4 m4 g hL).trans hq⟩
    obtain ⟨y, hy⟩ := LibAccFamKill.fam_sum n r S t hC (Lg S n r s) (fun g => qb S (cls S (Lg S n r s) n g) g n)
      (rmv (rmv (rmv (rmv C u1) u2) u3) u4) (fun _ => false) (fun _ _ => rfl)
      (fun g hg b hb => hom b (subF b hb) g hg) u1 u2 u3 u4 n1 n2 n3 n4 rfl rfl rfl rfl f1 f2 f3 f4
      d21 d31 d32 d41 d42 d43 hU
    refine ⟨gsum (fun b => ind (rmv (rmv (rmv (rmv C u1) u2) u3) u4 b)) n, ?_, ?_⟩
    · rw [gsum_cnt']
      rw [← e1, ← e2, ← e3, ← e4] at hsz
      exact hsz
    · refine Nat.le_trans hy (Nat.add_le_add_left (Nat.le_trans (gsum_le _ (fun _ => s * s) r (fun g hg => ?_))
        (Nat.le_of_eq (gsum_const _ r))) _)
      have bd : gsum (fun b => ind (((!Lg S n r s g && S g b) && kil (t g) (cntS (S g) y n))
          && rmv (rmv (rmv (rmv C u1) u2) u3) u4 b)) n ≤ s := by
        cases e : Lg S n r s g
        · have e2 : (Nat.blt g r && Nat.ble (s + 1) (sz (S g) n)) = false := e
          rw [LibAccOneBig.blt_t g r hg] at e2
          have l : sz (S g) n ≤ s := Nat.le_of_lt_succ (LibAccPairSum.ble_false _ _ e2)
          refine Nat.le_trans (gsum_le _ (fun b => ind (S g b)) n (fun b _ => ?_))
            (Nat.le_trans (Nat.le_of_eq (sz_gsum (S g) n)) l)
          show ind (((true && S g b) && kil (t g) (cntS (S g) y n)) && rmv (rmv (rmv (rmv C u1) u2) u3) u4 b) ≤ ind (S g b)
          cases S g b <;> cases kil (t g) (cntS (S g) y n) <;> cases rmv (rmv (rmv (rmv C u1) u2) u3) u4 b <;> decide
        · refine Nat.le_trans (gsum_le _ (fun _ => 0) n (fun b _ => Nat.le_refl 0))
            (Nat.le_trans (Nat.le_of_eq (gsum_const 0 n)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_zero n)) (Nat.zero_le s)))
      exact Nat.mul_le_mul bd bd

end LibAccFamBig

#print axioms LibAccFamBig.cnt
#print axioms LibAccFamBig.cnt_succ
#print axioms LibAccFamBig.cnt_all
#print axioms LibAccFamBig.cnt_congr'
#print axioms LibAccFamBig.cnt_split
#print axioms LibAccFamBig.qb
#print axioms LibAccFamBig.cls
#print axioms LibAccFamBig.pw
#print axioms LibAccFamBig.nb
#print axioms LibAccFamBig.pw_eq
#print axioms LibAccFamBig.cls_mono
#print axioms LibAccFamBig.cls_hom
#print axioms LibAccFamBig.cls_half
#print axioms LibAccFamBig.cls_size
#print axioms LibAccFamBig.pick
#print axioms LibAccFamBig.rmv
#print axioms LibAccFamBig.rmv_self
#print axioms LibAccFamBig.rmv_sub
#print axioms LibAccFamBig.rmv_keep
#print axioms LibAccFamBig.rmv_cnt
#print axioms LibAccFamBig.step
#print axioms LibAccFamBig.Lg
#print axioms LibAccFamBig.gsum_cnt'
#print axioms LibAccFamBig.and_split
#print axioms LibAccFamBig.fam_big
