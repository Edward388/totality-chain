/-
  lib/acc/AccGTIter.lean — T46 shared library, P vs NP cell 5' (round 1637, MixLB route (1), step 2): L greedy rounds.
  In round r < L the candidates are Cs r (e + 1 of them) and the relation is kill r; if in every round every term is
  killed by some candidate, then there are choices ch r in Cs r such that the terms killed by none of the chosen
  candidates, liveL, satisfy (e + 1)^L * |liveL| <= e^L * |T| (iter_greedy, AccGTAvg.greedy_step each round). So when
  |T| * e^L < (e + 1)^L every term is killed in some round (all_killed): the deterministic form of the union bound in
  Grolmusz–Tardos Lemma 3.4 (SIAM J. Comput. 29 (2000), p. 1214–1215).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTAvg
import lib.ModN

namespace LibAccGTIter
open LibAccGTAvg

/-- the terms surviving the chosen candidates of rounds 0, ..., L - 1. -/
def liveL {A B : Type} (kill : Nat → B → A → Bool) (ch : Nat → B) (T : List A) : Nat → List A
  | 0 => T
  | L + 1 => surv (kill L) (ch L) (liveL kill ch T L)

theorem lt_succ_cases {r L : Nat} (hr : r < L + 1) : r = L ∨ r < L :=
  match Nat.le.dest (Nat.le_of_lt_succ hr) with
  | ⟨0, e⟩ => Or.inl ((Nat.add_zero r).symm.trans e)
  | ⟨k + 1, e⟩ => Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self r)
      (Nat.le.intro (show r + 1 + k = L from Nat.succ.inj (by rw [← e]; lib_nat))))

theorem mem_liveL {A B : Type} (kill : Nat → B → A → Bool) (ch : Nat → B) (T : List A) (u : A) :
    ∀ L, u ∈ liveL kill ch T L → u ∈ T ∧ ∀ r, r < L → kill r (ch r) u = false
  | 0, h => ⟨h, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | L + 1, h => by
    obtain ⟨h1, h2⟩ := mem_surv (kill L) (ch L) u _ h
    obtain ⟨h3, h4⟩ := mem_liveL kill ch T u L h1
    refine ⟨h3, fun r hr => ?_⟩
    cases lt_succ_cases hr with
    | inl e => rw [e]; exact h2
    | inr h' => exact h4 r h'

theorem liveL_congr {A B : Type} (kill : Nat → B → A → Bool) (ch ch' : Nat → B) (T : List A) :
    ∀ L, (∀ r, r < L → ch' r = ch r) → liveL kill ch' T L = liveL kill ch T L
  | 0, _ => rfl
  | L + 1, h => by
    show surv (kill L) (ch' L) (liveL kill ch' T L) = surv (kill L) (ch L) (liveL kill ch T L)
    rw [h L (Nat.lt_succ_self L), liveL_congr kill ch ch' T L (fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self L)))]

/-- r < L as a Boolean, by recursion on L. -/
def ltB (r : Nat) : Nat → Bool
  | 0 => false
  | L + 1 => Nat.beq r L || ltB r L

theorem ltB_true (r : Nat) : ∀ L, r < L → ltB r L = true
  | 0, h => absurd h (Nat.not_lt_zero r)
  | L + 1, h => by
    show (Nat.beq r L || ltB r L) = true
    cases lt_succ_cases h with
    | inl e => rw [e, LibMod.beq_self]; rfl
    | inr h' => rw [ltB_true r L h']; cases Nat.beq r L <;> rfl

theorem ltB_false (r : Nat) : ∀ L, L ≤ r → ltB r L = false
  | 0, _ => rfl
  | L + 1, h => by
    show (Nat.beq r L || ltB r L) = false
    rw [ltB_false r L (Nat.le_of_succ_le h)]
    cases hb : Nat.beq r L with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb ▸ h) (Nat.not_succ_le_self L)

/-- the choice extended by c at round L. -/
def ext {B : Type} (ch : Nat → B) (L : Nat) (c : B) (r : Nat) : B := cond (ltB r L) (ch r) c

theorem ext_lt {B : Type} (ch : Nat → B) (L : Nat) (c : B) (r : Nat) (hr : r < L) : ext ch L c r = ch r := by
  show cond (ltB r L) (ch r) c = ch r
  rw [ltB_true r L hr]; rfl

theorem ext_eq {B : Type} (ch : Nat → B) (L : Nat) (c : B) : ext ch L c L = c := by
  show cond (ltB L L) (ch L) c = c
  rw [ltB_false L L (Nat.le_refl L)]; rfl

theorem surv_mem {A B : Type} (kill : B → A → Bool) (c : B) (u : A) (hk : kill c u = false) : ∀ T : List A,
    u ∈ T → u ∈ surv kill c T
  | [], h => absurd h List.not_mem_nil
  | t :: T, h => by
    show u ∈ cond (kill c t) (surv kill c T) (t :: surv kill c T)
    cases h with
    | head => rw [hk]; exact List.Mem.head _
    | tail _ h' =>
      cases kill c t
      · exact List.Mem.tail t (surv_mem kill c u hk T h')
      · exact surv_mem kill c u hk T h'

theorem killed_or_live {A B : Type} (kill : Nat → B → A → Bool) (ch : Nat → B) (T : List A) (t : A) (ht : t ∈ T) :
    ∀ L, (∃ r, r < L ∧ kill r (ch r) t = true) ∨ t ∈ liveL kill ch T L
  | 0 => Or.inr ht
  | L + 1 => by
    cases killed_or_live kill ch T t ht L with
    | inl hk =>
      obtain ⟨r, hr, hk'⟩ := hk
      exact Or.inl ⟨r, Nat.lt_trans hr (Nat.lt_succ_self L), hk'⟩
    | inr hm =>
      cases hk : kill L (ch L) t with
      | true => exact Or.inl ⟨L, Nat.lt_succ_self L, hk⟩
      | false => exact Or.inr (surv_mem (kill L) (ch L) t hk _ hm)

theorem le_cancel (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_cancel a b c (Nat.le_of_succ_le_succ h)

/-- **L greedy rounds.** -/
theorem iter_greedy {A B : Type} (kill : Nat → B → A → Bool) (Cs : Nat → List B) (e : Nat) (b0 : B)
    (hD : ∀ r, (Cs r).length = e + 1) (h : ∀ r t, ∃ c, c ∈ Cs r ∧ kill r c t = true) (T : List A) :
    ∀ L, ∃ ch : Nat → B, (∀ r, r < L → ch r ∈ Cs r) ∧ (e + 1) ^ L * (liveL kill ch T L).length ≤ e ^ L * T.length
  | 0 => ⟨fun _ => b0, fun _ hr => absurd hr (Nat.not_lt_zero _), Nat.le_of_eq (by
      show (e + 1) ^ 0 * T.length = e ^ 0 * T.length
      rw [Nat.pow_zero, Nat.pow_zero])⟩
  | L + 1 => by
    obtain ⟨ch, hch, hb⟩ := iter_greedy kill Cs e b0 hD h T L
    obtain ⟨c, hc, hs⟩ := greedy_step (kill L) (Cs L) (liveL kill ch T L) (by rw [hD L]; exact Nat.succ_pos e)
      (fun t _ => h L t)
    refine ⟨ext ch L c, fun r hr => ?_, ?_⟩
    · cases lt_succ_cases hr with
      | inl e' => rw [e', ext_eq]; exact hc
      | inr h' => rw [ext_lt ch L c r h']; exact hch r h'
    · show (e + 1) ^ (L + 1) * (surv (kill L) (ext ch L c L) (liveL kill (ext ch L c) T L)).length ≤ e ^ (L + 1) * T.length
      rw [ext_eq, liveL_congr kill ch (ext ch L c) T L (fun r hr => ext_lt ch L c r hr)]
      rw [hD L] at hs
      generalize (surv (kill L) c (liveL kill ch T L)).length = s at hs ⊢
      generalize (liveL kill ch T L).length = x at hs hb ⊢
      have hs' : (e + 1) * s ≤ e * x := by
        have e2 : (e + 1) * x = e * x + x := by lib_nat
        rw [e2] at hs
        exact le_cancel _ _ x hs
      have e3 : (e + 1) ^ (L + 1) * s = (e + 1) ^ L * ((e + 1) * s) := by
        rw [Nat.pow_succ]; generalize (e + 1) ^ L = P; lib_nat
      have e4 : e ^ (L + 1) * T.length = e * (e ^ L * T.length) := by
        rw [Nat.pow_succ]; generalize e ^ L = P; generalize T.length = n; lib_nat
      rw [e3, e4]
      refine Nat.le_trans (Nat.mul_le_mul_left _ hs') ?_
      have e5 : (e + 1) ^ L * (e * x) = e * ((e + 1) ^ L * x) := by generalize (e + 1) ^ L = P; lib_nat
      rw [e5]
      exact Nat.mul_le_mul_left e hb

/-- **every term is killed in some round when |T| e^L < (e + 1)^L.** -/
theorem all_killed {A B : Type} (kill : Nat → B → A → Bool) (Cs : Nat → List B) (e : Nat) (b0 : B)
    (hD : ∀ r, (Cs r).length = e + 1) (h : ∀ r t, ∃ c, c ∈ Cs r ∧ kill r c t = true) (T : List A) (L : Nat)
    (hT : e ^ L * T.length < (e + 1) ^ L) :
    ∃ ch : Nat → B, (∀ r, r < L → ch r ∈ Cs r) ∧ ∀ t, t ∈ T → ∃ r, r < L ∧ kill r (ch r) t = true := by
  obtain ⟨ch, hch, hb⟩ := iter_greedy kill Cs e b0 hD h T L
  refine ⟨ch, hch, fun t ht => ?_⟩
  have h0 : (liveL kill ch T L).length = 0 := by
    cases hl : (liveL kill ch T L).length with
    | zero => rfl
    | succ k =>
      rw [hl] at hb
      exact absurd (Nat.lt_of_lt_of_le hT (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le k))) hb))) (Nat.lt_irrefl _)
  cases hlive : liveL kill ch T L with
  | cons u U => rw [hlive] at h0; exact Nat.noConfusion h0
  | nil =>
    cases killed_or_live kill ch T t ht L with
    | inl hk => exact hk
    | inr hm => rw [hlive] at hm; exact absurd hm List.not_mem_nil

end LibAccGTIter

#print axioms LibAccGTIter.lt_succ_cases
#print axioms LibAccGTIter.mem_liveL
#print axioms LibAccGTIter.liveL_congr
#print axioms LibAccGTIter.ltB_true
#print axioms LibAccGTIter.ltB_false
#print axioms LibAccGTIter.ext_lt
#print axioms LibAccGTIter.ext_eq
#print axioms LibAccGTIter.surv_mem
#print axioms LibAccGTIter.killed_or_live
#print axioms LibAccGTIter.le_cancel
#print axioms LibAccGTIter.iter_greedy
#print axioms LibAccGTIter.all_killed
