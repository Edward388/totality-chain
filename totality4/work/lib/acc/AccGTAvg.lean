/-
  lib/acc/AccGTAvg.lean — T46 shared library, P vs NP cell 5' (round 1636, MixLB route (1), step 1): the averaging
  step that replaces the random clustering of Grolmusz–Tardos Lemma 3.4 (SIAM J. Comput. 29 (2000), p. 1214) by a
  greedy choice. Terms T and candidates Cs (D of them) with a relation kill c t: if every term is killed by some
  candidate, the kill counts add up to at least |T| (sum_cnt_ge), so some candidate kills at least |T| / D terms
  (ex_ge_avg, max over the list); removing the killed terms leaves survivors with D * |survivors| + |T| <= D * |T|
  (greedy_step), i.e. a fraction 1 - 1/D survives. Iterating this over L rounds is the deterministic form of
  "with high probability every f_i loses a class".
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwAF4

namespace LibAccGTAvg
open LibAccEwAF4 (max_le max_l max_r)

def ib (b : Bool) : Nat := cond b 1 0

/-- number of terms of T killed by c. -/
def cntK {A B : Type} (kill : B → A → Bool) (c : B) : List A → Nat
  | [] => 0
  | t :: T => ib (kill c t) + cntK kill c T

/-- the terms of T that c does not kill. -/
def surv {A B : Type} (kill : B → A → Bool) (c : B) : List A → List A
  | [] => []
  | t :: T => cond (kill c t) (surv kill c T) (t :: surv kill c T)

def sumC {B : Type} (f : B → Nat) : List B → Nat
  | [] => 0
  | c :: Cs => f c + sumC f Cs

def maxC {B : Type} (f : B → Nat) : List B → Nat
  | [] => 0
  | c :: Cs => Nat.max (f c) (maxC f Cs)

theorem len_surv {A B : Type} (kill : B → A → Bool) (c : B) : ∀ T : List A,
    (surv kill c T).length + cntK kill c T = T.length
  | [] => rfl
  | t :: T => by
    have ih := len_surv kill c T
    show (cond (kill c t) (surv kill c T) (t :: surv kill c T)).length + (ib (kill c t) + cntK kill c T) = T.length + 1
    cases h : kill c t
    · show (cond false (surv kill c T) (t :: surv kill c T)).length + (0 + cntK kill c T) = T.length + 1
      show (surv kill c T).length + 1 + (0 + cntK kill c T) = T.length + 1
      rw [← ih]; generalize (surv kill c T).length = a; generalize cntK kill c T = b; lib_nat
    · show (cond true (surv kill c T) (t :: surv kill c T)).length + (1 + cntK kill c T) = T.length + 1
      show (surv kill c T).length + (1 + cntK kill c T) = T.length + 1
      rw [← ih]; generalize (surv kill c T).length = a; generalize cntK kill c T = b; lib_nat

theorem sumC_add {B : Type} (f g : B → Nat) : ∀ Cs : List B, sumC (fun c => f c + g c) Cs = sumC f Cs + sumC g Cs
  | [] => rfl
  | c :: Cs => by
    show f c + g c + sumC (fun c => f c + g c) Cs = f c + sumC f Cs + (g c + sumC g Cs)
    rw [sumC_add f g Cs]; generalize sumC f Cs = a; generalize sumC g Cs = b; lib_nat

theorem sumC_one {A B : Type} (kill : B → A → Bool) (t : A) : ∀ Cs : List B, (∃ c, c ∈ Cs ∧ kill c t = true) →
    1 ≤ sumC (fun c => ib (kill c t)) Cs
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | c :: Cs, ⟨c', hc, hk⟩ => by
    show 1 ≤ ib (kill c t) + sumC (fun c => ib (kill c t)) Cs
    cases hc with
    | head => rw [hk]; exact Nat.le_add_right 1 _
    | tail _ h' => exact Nat.le_trans (sumC_one kill t Cs ⟨c', h', hk⟩) (Nat.le_add_left _ _)

/-- **the kill counts add up to at least the number of terms.** -/
theorem sum_cnt_ge {A B : Type} (kill : B → A → Bool) (Cs : List B) : ∀ T : List A,
    (∀ t, t ∈ T → ∃ c, c ∈ Cs ∧ kill c t = true) → T.length ≤ sumC (fun c => cntK kill c T) Cs
  | [], _ => Nat.zero_le _
  | t :: T, h => by
    have h1 := sumC_one kill t Cs (h t (List.Mem.head T))
    have h2 := sum_cnt_ge kill Cs T (fun u hu => h u (List.Mem.tail t hu))
    show T.length + 1 ≤ sumC (fun c => ib (kill c t) + cntK kill c T) Cs
    rw [sumC_add (fun c => ib (kill c t)) (fun c => cntK kill c T) Cs]
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add h1 h2)

theorem sum_le_max {B : Type} (f : B → Nat) : ∀ Cs : List B, sumC f Cs ≤ Cs.length * maxC f Cs
  | [] => Nat.le_refl 0
  | c :: Cs => by
    show f c + sumC f Cs ≤ (Cs.length + 1) * Nat.max (f c) (maxC f Cs)
    have h1 := Nat.le_trans (sum_le_max f Cs) (Nat.mul_le_mul_left Cs.length (max_r (f c) (maxC f Cs)))
    have h2 := max_l (f c) (maxC f Cs)
    generalize Nat.max (f c) (maxC f Cs) = M at h1 h2
    have e : (Cs.length + 1) * M = M + Cs.length * M := by generalize Cs.length = a; lib_nat
    rw [e]; exact Nat.add_le_add h2 h1

theorem max_mem {B : Type} (f : B → Nat) : ∀ Cs : List B, 0 < Cs.length → ∃ c, c ∈ Cs ∧ maxC f Cs ≤ f c
  | [], h => absurd h (Nat.lt_irrefl 0)
  | c :: Cs, _ => by
    show ∃ c', c' ∈ c :: Cs ∧ Nat.max (f c) (maxC f Cs) ≤ f c'
    match Cs with
    | [] => exact ⟨c, List.Mem.head _, max_le _ _ _ (Nat.le_refl _) (Nat.zero_le _)⟩
    | d :: Ds =>
      obtain ⟨c', hc', hle⟩ := max_mem f (d :: Ds) (Nat.succ_pos _)
      cases Nat.decLe (f c') (f c) with
      | isTrue h => exact ⟨c, List.Mem.head _, max_le _ _ _ (Nat.le_refl _) (Nat.le_trans hle h)⟩
      | isFalse h =>
        exact ⟨c', List.Mem.tail c hc', max_le _ _ _ (Nat.le_of_lt (Nat.lt_of_not_le h)) hle⟩

/-- **some candidate is at least the average.** -/
theorem ex_ge_avg {B : Type} (f : B → Nat) (N : Nat) (Cs : List B) (hpos : 0 < Cs.length) (h : N ≤ sumC f Cs) :
    ∃ c, c ∈ Cs ∧ N ≤ Cs.length * f c := by
  obtain ⟨c, hc, hle⟩ := max_mem f Cs hpos
  exact ⟨c, hc, Nat.le_trans h (Nat.le_trans (sum_le_max f Cs) (Nat.mul_le_mul_left _ hle))⟩

/-- **one greedy step: a fraction 1 - 1/D of the terms survives.** -/
theorem greedy_step {A B : Type} (kill : B → A → Bool) (Cs : List B) (T : List A) (hpos : 0 < Cs.length)
    (h : ∀ t, t ∈ T → ∃ c, c ∈ Cs ∧ kill c t = true) :
    ∃ c, c ∈ Cs ∧ Cs.length * (surv kill c T).length + T.length ≤ Cs.length * T.length := by
  obtain ⟨c, hc, hle⟩ := ex_ge_avg (fun c => cntK kill c T) T.length Cs hpos (sum_cnt_ge kill Cs T h)
  refine ⟨c, hc, ?_⟩
  have hs := len_surv kill c T
  rw [← hs] at hle ⊢
  generalize (surv kill c T).length = a at hle ⊢
  generalize cntK kill c T = b at hle ⊢
  have e : Cs.length * (a + b) = Cs.length * a + Cs.length * b := by generalize Cs.length = d; lib_nat
  rw [e]
  exact Nat.add_le_add_left hle _

theorem mem_surv {A B : Type} (kill : B → A → Bool) (c : B) (u : A) : ∀ T : List A, u ∈ surv kill c T →
    u ∈ T ∧ kill c u = false
  | [], h => absurd h List.not_mem_nil
  | t :: T, h => by
    revert h
    show u ∈ cond (kill c t) (surv kill c T) (t :: surv kill c T) → u ∈ t :: T ∧ kill c u = false
    cases hk : kill c t
    · intro h
      cases h with
      | head => exact ⟨List.Mem.head T, hk⟩
      | tail _ h' => exact ⟨List.Mem.tail t (mem_surv kill c u T h').1, (mem_surv kill c u T h').2⟩
    · intro h
      exact ⟨List.Mem.tail t (mem_surv kill c u T h).1, (mem_surv kill c u T h).2⟩

end LibAccGTAvg

#print axioms LibAccGTAvg.len_surv
#print axioms LibAccGTAvg.sumC_add
#print axioms LibAccGTAvg.sumC_one
#print axioms LibAccGTAvg.sum_cnt_ge
#print axioms LibAccGTAvg.sum_le_max
#print axioms LibAccGTAvg.max_mem
#print axioms LibAccGTAvg.ex_ge_avg
#print axioms LibAccGTAvg.greedy_step
#print axioms LibAccGTAvg.mem_surv
