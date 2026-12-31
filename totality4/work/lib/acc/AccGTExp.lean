/-
  lib/acc/AccGTExp.lean — T46 shared library, P vs NP cell 5' (round 1641, MixLB route (1), step 6): **the
  exponential deterministic Grolmusz–Tardos bound for AND.** A circuit "mod-p sum of S terms, each an arbitrary
  function of the residues modulo m of t linear forms" (any p = k + 1 >= 2) computing AND on B L variables, with
  B > m^t (m - 1), has (D - 1)^L S >= D^L for D = cB B m, the number of m-element masks of a block (and_size_exp):
  S >= (D / (D - 1))^L, exponential in the number of variables for fixed m, t. Proof: in every block every term has a
  mask of m places with one key (AccGTMask.mono_mask), which kills it (AccGTSigma.kill_of_mono); the greedy rounds of
  AccGTIter.all_killed choose one mask per block killing every term in some block. Reading class r (the chosen
  places of block r) as coordinate r and fixing all other variables to 1 turns AND into AND of L coordinates
  (and_eval), whose signed sum is +-1 (alt_allT); every term ignores the coordinate of a block that killed it
  (term_indep, AccGTClust.clust_indep), so the signed sum is a multiple of p (AccPSimple.alt_psimple): contradiction
  (sgn_ne). This replaces the random clustering of Grolmusz–Tardos Lemma 3.4 (SIAM J. Comput. 29 (2000),
  p. 1214–1215) and the single class of AccGTGlue.and_size. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTSigma

namespace LibAccGTExp
open LibMod LibAccPSimple LibAccGTClust LibAccGTForms LibAccGTAvg LibAccGTMask LibAccGTSigma LibAccGTGlue
open LibAccGTMix LibAccGTIter
open LibList (rangeL len_rangeL)

/-- AND of a word. -/
def allT : List Bool → Int
  | [] => 1
  | b :: y => cond b (allT y) 0

def sgn : Nat → Int
  | 0 => 1
  | L + 1 => 0 - sgn L

theorem alt_zero : ∀ n, altS (fun _ => (0 : Int)) n = 0
  | 0 => rfl
  | n + 1 => by
    show altS (fun _ => (0 : Int)) n - altS (fun _ => (0 : Int)) n = 0
    rw [alt_zero n]; rfl

/-- **the signed sum of AND is +-1.** -/
theorem alt_allT : ∀ n, altS allT n = sgn n
  | 0 => rfl
  | n + 1 => by
    show altS (fun _ => (0 : Int)) n - altS allT n = 0 - sgn n
    rw [alt_zero n, alt_allT n]

theorem sgn_cases : ∀ L, sgn L = 1 ∨ sgn L = -1
  | 0 => Or.inl rfl
  | L + 1 => match sgn_cases L with
    | Or.inl h => Or.inr (by show 0 - sgn L = -1; rw [h]; rfl)
    | Or.inr h => Or.inl (by show 0 - sgn L = 1; rw [h]; rfl)

theorem sgn_ne (k : Nat) (hk : 0 < k) (L : Nat) (A : Int) : sgn L ≠ ((k + 1 : Nat) : Int) * A := by
  cases sgn_cases L with
  | inl h => rw [h]; exact one_not_mul k hk A
  | inr h =>
    rw [h]
    intro e
    apply one_not_mul k hk (-A)
    revert e
    generalize ((k + 1 : Nat) : Int) = P
    intro e
    calc (1 : Int) = 0 - (-1) := rfl
      _ = 0 - P * A := by rw [e]
      _ = P * (-A) := by lib_int

theorem ltCases (s : Nat) : ∀ L, s < L ∨ L ≤ s
  | 0 => Or.inr (Nat.zero_le s)
  | L + 1 => match ltCases s L with
    | Or.inl h => Or.inl (Nat.lt_succ_of_lt h)
    | Or.inr h => match Nat.le.dest h with
      | ⟨0, e⟩ => Or.inl (by rw [← e]; exact Nat.lt_succ_self L)
      | ⟨j + 1, e⟩ => Or.inr (Nat.le.intro (show L + 1 + j = s by rw [← e]; lib_nat))

theorem getB_flip_ne : ∀ (r s : Nat) (y : List Bool), s ≠ r → getB (flipAt r y) s = getB y s
  | 0, _, [], _ => rfl
  | _ + 1, _, [], _ => rfl
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | r + 1, s + 1, _ :: y, h => getB_flip_ne r s y (fun e => h (congrArg Nat.succ e))

/-- the class values: class r < L reads coordinate r of y, the dummy class L (and above) is 1. -/
def zL (L : Nat) (y : List Bool) (s : Nat) : Bool := cond (ltB s L) (getB y s) true

theorem zL_flip (L : Nat) (y : List Bool) (r : Nat) (hr : r < L) (s : Nat) :
    zL L (flipAt r y) s = upd (zL L y) r (getB (flipAt r y) r) s := by
  show cond (ltB s L) (getB (flipAt r y) s) true = cond (Nat.beq s r) (getB (flipAt r y) r) (zL L y s)
  cases hb : Nat.beq s r with
  | true =>
    have e : s = r := Nat.eq_of_beq_eq_true hb
    rw [e, ltB_true r L hr]; rfl
  | false =>
    have hne : s ≠ r := fun e => by rw [e, LibMod.beq_self] at hb; exact Bool.noConfusion hb
    rw [getB_flip_ne r s y hne]; rfl

/-- the restricted input. -/
def xx (B L : Nat) (ch : Nat → List Bool) (y : List Bool) (n : Nat) : Bool := zL L y (sg B L ch n)

/-- the restricted term. -/
def GG (g : Nat → List Nat → Int) (a : Nat → Nat → Nat) (m B L t : Nat) (ch : Nat → List Bool) (i : Nat)
    (y : List Bool) : Int := g i (resL a m (B * L) t i (xx B L ch y) t)

/-- **a term killed in block r ignores coordinate r.** -/
theorem term_indep (g : Nat → List Nat → Int) (a : Nat → Nat → Nat) (m B L t : Nat) (hm : 0 < m)
    (ch : Nat → List Bool) (i r : Nat) (hr : r < L) (hk : killB m t B a r (ch r) i = true) :
    Indep r (GG g a m B L t ch i) := by
  intro y
  show g i (resL a m (B * L) t i (xx B L ch (flipAt r y)) t) = g i (resL a m (B * L) t i (xx B L ch y) t)
  rw [resL_eq a m (B * L) t i (xx B L ch (flipAt r y)) (xx B L ch y) t (fun q hq => by
    rw [linF_congr (a (i * t + q)) (xx B L ch (flipAt r y))
      (fun n => upd (zL L y) r (getB (flipAt r y) r) (sg B L ch n)) (B * L)
      (fun n _ => zL_flip L y r hr (sg B L ch n))]
    exact clust_indep m hm (a (i * t + q)) (sg B L ch) (zL L y) r (getB (flipAt r y) r) (B * L)
      (by rw [clS_blocks _ B L ch r hr]; exact kill_spec m t B a r (ch r) i hk q hq))]

theorem allT_cases : ∀ y : List Bool, (allT y = 1 ∧ ∀ r, r < len y → getB y r = true) ∨
    (allT y = 0 ∧ ∃ r, r < len y ∧ getB y r = false)
  | [] => Or.inl ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | false :: _ => Or.inr ⟨rfl, 0, Nat.succ_pos _, rfl⟩
  | true :: y => match allT_cases y with
    | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1, fun r hr => match r with
        | 0 => rfl
        | r + 1 => h2 r (Nat.lt_of_succ_lt_succ hr)⟩
    | Or.inr ⟨h1, r, hr, h2⟩ => Or.inr ⟨h1, r + 1, Nat.succ_lt_succ hr, h2⟩

theorem lin1_all (x : Nat → Bool) : ∀ n, (∀ i, i < n → x i = true) → linF (fun _ => 1) x n = n
  | 0, _ => rfl
  | n + 1, h => by
    show linF (fun _ => 1) x n + 1 * bv (x n) = n + 1
    rw [lin1_all x n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem lin1_le (x : Nat → Bool) : ∀ n, linF (fun _ => 1) x n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show linF (fun _ => 1) x n + 1 * bv (x n) ≤ n + 1
    cases x n
    · exact Nat.le_succ_of_le (lin1_le x n)
    · exact Nat.succ_le_succ (lin1_le x n)

theorem lin1_lt (x : Nat → Bool) (i : Nat) (hx : x i = false) : ∀ n, i < n → linF (fun _ => 1) x n < n
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show linF (fun _ => 1) x n + 1 * bv (x n) < n + 1
    cases lt_succ_cases h with
    | inl e => rw [← e, hx]; exact Nat.lt_succ_of_le (e ▸ lin1_le x n)
    | inr h' =>
      have ih := lin1_lt x i hx n h'
      cases x n
      · exact Nat.lt_succ_of_lt ih
      · exact Nat.succ_lt_succ ih

/-- **the restricted AND is the AND of the L coordinates.** -/
theorem and_eval (m B L : Nat) (hm : 0 < m) (ch : Nat → List Bool) (hcnt : ∀ r, r < L → cntPre (ch r) B = m)
    (y : List Bool) (hy : len y = L) : andF (B * L) (linF (fun _ => 1) (xx B L ch y) (B * L)) = allT y := by
  cases allT_cases y with
  | inl h =>
    obtain ⟨h1, h2⟩ := h
    rw [h1, lin1_all _ (B * L) (fun n _ => ?_), andF_self]
    show cond (ltB (sg B L ch n) L) (getB y (sg B L ch n)) true = true
    cases ltCases (sg B L ch n) L with
    | inl hs => rw [ltB_true _ L hs]; exact h2 _ (by rw [hy]; exact hs)
    | inr hs => rw [ltB_false _ L hs]; rfl
  | inr h =>
    obtain ⟨h0, r, hr, hfalse⟩ := h
    rw [hy] at hr
    obtain ⟨u0, hu0, hmask⟩ := exists_true (ch r) B (by rw [hcnt r hr]; exact hm)
    have hn : B * r + u0 < B * L :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu0 (B * r)) (Nat.mul_le_mul_left B hr)
    have hx : xx B L ch y (B * r + u0) = false := by
      show cond (ltB (sg B L ch (B * r + u0)) L) (getB y (sg B L ch (B * r + u0))) true = false
      rw [sg_blk B L ch r u0 hu0, hmask]
      show cond (ltB r L) (getB y r) true = false
      rw [ltB_true r L hr]; exact hfalse
    rw [h0]
    exact andF_ne (Nat.ne_of_lt (lin1_lt _ _ hx (B * L) hn))

/-- the first r < L with p r. -/
def anyR (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | L + 1 => p L || anyR p L

def firstR (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | L + 1 => cond (anyR p L) (firstR p L) L

theorem anyR_of (p : Nat → Bool) : ∀ L, (∃ r, r < L ∧ p r = true) → anyR p L = true
  | 0, ⟨_, hr, _⟩ => absurd hr (Nat.not_lt_zero _)
  | L + 1, ⟨r, hr, hp⟩ => by
    show (p L || anyR p L) = true
    cases lt_succ_cases hr with
    | inl e => rw [← e, hp]; rfl
    | inr h => rw [anyR_of p L ⟨r, h, hp⟩]; cases p L <;> rfl

theorem firstR_spec (p : Nat → Bool) : ∀ L, anyR p L = true → firstR p L < L ∧ p (firstR p L) = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | L + 1, h => by
    have h' : (p L || anyR p L) = true := h
    show cond (anyR p L) (firstR p L) L < L + 1 ∧ p (cond (anyR p L) (firstR p L) L) = true
    cases ha : anyR p L with
    | true =>
      obtain ⟨h1, h2⟩ := firstR_spec p L ha
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    | false =>
      rw [ha] at h'
      refine ⟨Nat.lt_succ_self L, ?_⟩
      show p L = true
      cases hp : p L with
      | true => rfl
      | false => rw [hp] at h'; exact absurd h' (fun e => Bool.noConfusion e)

theorem ex_pred : ∀ n, 0 < n → ∃ e, e + 1 = n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | e + 1, _ => ⟨e, rfl⟩

theorem m_le_B (m t B : Nat) (hm : 0 < m) (hB : m ^ t * (m - 1) < B) : m ≤ B := by
  obtain ⟨m', hm'⟩ := ex_pred m hm
  rw [← hm'] at hB ⊢
  have e : m' + 1 - 1 = m' := rfl
  rw [e] at hB
  have h1 : 1 * m' ≤ (m' + 1) ^ t * m' := Nat.mul_le_mul_right m' (pow_pos' (m' + 1) (Nat.succ_pos m') t)
  rw [Nat.one_mul] at h1
  exact Nat.lt_of_le_of_lt h1 hB

/-- **deterministic exponential Grolmusz–Tardos for AND.** -/
theorem and_size_exp (k : Nat) (hk : 0 < k) (m : Nat) (hm : 1 ≤ m) (t S B L : Nat)
    (hB : m ^ t * (m - 1) < B) (a : Nat → Nat → Nat) (g : Nat → List Nat → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, andF (B * L) (linF (fun _ => 1) x (B * L)) =
      sumG g a m (B * L) t x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB B m - 1) ^ L * S < LibAccGTBlock.cB B m ^ L) := by
  intro hlt
  have hm0 : 0 < m := hm
  obtain ⟨e, he⟩ := ex_pred _ (LibAccGTBlock.cB_pos B m (m_le_B m t B hm0 hB))
  rw [← he] at hlt
  have hlt' : e ^ L * S < (e + 1) ^ L := hlt
  have hkill : ∀ r i, ∃ c, c ∈ maskL B m ∧ killB m t B a r c i = true := fun r i => by
    obtain ⟨w, v, hw, hv⟩ := mono_mask (keyT m t B a r i) (m ^ t) m B (pow_pos' m hm0 t)
      (fun u _ => enc_lt m hm0 _ u t) hB hm
    exact ⟨w, hw, kill_of_mono m t B hm0 a r i w v (cnt_of_mem B m w hw) hv⟩
  obtain ⟨ch, hch, hall⟩ := all_killed (fun r c i => killB m t B a r c i) (fun _ => maskL B m) e []
    (fun _ => (len_maskL B m).trans he.symm) hkill (rangeL S) L (by rw [len_rangeL]; exact hlt')
  have hcnt : ∀ r, r < L → cntPre (ch r) B = m := fun r hr => cnt_of_mem B m (ch r) (hch r hr)
  have hG : ∀ i, i < S → firstR (fun r => killB m t B a r (ch r) i) L < L ∧
      Indep (firstR (fun r => killB m t B a r (ch r) i) L) (GG g a m B L t ch i) := fun i hi => by
    obtain ⟨r, hr, hk'⟩ := hall i (LibList.mem_rangeL_of hi)
    obtain ⟨h1, h2⟩ := firstR_spec _ L (anyR_of (fun r => killB m t B a r (ch r) i) L ⟨r, hr, hk'⟩)
    exact ⟨h1, term_indep g a m B L t hm0 ch _ _ h1 h2⟩
  have hsum : ∀ y, ∀ S', sumF (GG g a m B L t ch) S' y = sumG g a m (B * L) t (xx B L ch y) S' := by
    intro y S'
    induction S' with
    | zero => rfl
    | succ S' ih =>
      show sumF (GG g a m B L t ch) S' y + GG g a m B L t ch S' y =
        sumG g a m (B * L) t (xx B L ch y) S' + g S' (resL a m (B * L) t S' (xx B L ch y) t)
      rw [ih]; rfl
  have h1 := alt_psimple ((k + 1 : Nat) : Int) L S (GG g a m B L t ch)
    (fun i => firstR (fun r => killB m t B a r (ch r) i) L) hG
    (fun y => sumF (GG g a m B L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx B L ch y))
    (fun y => kk (xx B L ch y)) (fun _ => rfl)
  have h2 : altS (fun y => sumF (GG g a m B L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx B L ch y)) L =
      altS allT L := alt_congr_len L _ _ (fun y hy => by
    show sumF (GG g a m B L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx B L ch y) = allT y
    rw [hsum, ← hf, and_eval m B L hm0 ch hcnt y hy])
  rw [h2, alt_allT] at h1
  exact sgn_ne k hk L _ h1

end LibAccGTExp

#print axioms LibAccGTExp.alt_zero
#print axioms LibAccGTExp.alt_allT
#print axioms LibAccGTExp.sgn_cases
#print axioms LibAccGTExp.sgn_ne
#print axioms LibAccGTExp.ltCases
#print axioms LibAccGTExp.getB_flip_ne
#print axioms LibAccGTExp.zL_flip
#print axioms LibAccGTExp.term_indep
#print axioms LibAccGTExp.allT_cases
#print axioms LibAccGTExp.lin1_all
#print axioms LibAccGTExp.lin1_le
#print axioms LibAccGTExp.lin1_lt
#print axioms LibAccGTExp.and_eval
#print axioms LibAccGTExp.anyR_of
#print axioms LibAccGTExp.firstR_spec
#print axioms LibAccGTExp.ex_pred
#print axioms LibAccGTExp.m_le_B
#print axioms LibAccGTExp.and_size_exp
