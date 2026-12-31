/-
  lib/acc/AccMaskBridge.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, SYM∘AND lists to the bitmask
  evaluator): an AND gate given as a list of variables ms (all < n) is the bitmask maskOf n ms, and the number of true
  gates of a list L at the input x (bit i of x = variable i) equals the bitmask count cntL n x of AccSymAnd, which the
  zeta transform evaluates on all 2^n inputs at once.
    memB, mk, maskOf            membership test, the bitmask of a Boolean function on [0, n), the mask of ms
    impA, subB_mk               subB n (mk n g) x = impA n g (bitN x)
    impA_true, impA_of          impA n g c = true exactly when g i → c i for every i < n
    allT_true, allT_of          allT c ms = true exactly when c i for every i in ms
    allT_mask                   allT (bitN x) ms = subB n (maskOf n ms) x  (entries of ms < n)
    cnt_mask                    Int.ofNat (cntA (bitN x) L) = cntL n x (maskL n L)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMajSym
import lib.acc.AccSymAnd

namespace LibAccMaskBridge
open LibMod LibInt LibAccMultilin LibAccZeta LibAccSymAnd LibAccPolAnd

def memB : List Nat → Nat → Bool
  | [], _ => false
  | j :: ms, i => Nat.beq i j || memB ms i

/-- the bitmask of g on [0, n). -/
def mk : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, g => 2 * mk n (fun i => g (i + 1)) + bv (g 0)

def maskOf (n : Nat) (ms : List Nat) : Nat := mk n (memB ms)

def impA : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => true
  | n + 1, g, c => (!(g 0) || c 0) && impA n (fun i => g (i + 1)) (fun i => c (i + 1))

theorem subB_mk : ∀ (n : Nat) (g : Nat → Bool) (x : Nat), subB n (mk n g) x = impA n g (bitN x)
  | 0, _, _ => rfl
  | n + 1, g, x => by
    show (((!(b0 (2 * mk n (fun i => g (i + 1)) + bv (g 0)))) || b0 x) &&
        subB n (hf (2 * mk n (fun i => g (i + 1)) + bv (g 0))) (hf x)) =
      (((!(g 0)) || bitN x 0) && impA n (fun i => g (i + 1)) (fun i => bitN x (i + 1)))
    rw [b0_mk, hf_mk, subB_mk n _ (hf x)]
    rfl

theorem and_true_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion (show false = true from h)

theorem and_true_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion (show false = true from h)

theorem impA_true : ∀ (n : Nat) (g c : Nat → Bool), impA n g c = true → ∀ i, i < n → g i = true → c i = true
  | 0, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, g, c, h, 0, _, hg => by
    have h1 := and_true_l h
    rw [hg] at h1
    exact h1
  | n + 1, g, c, h, i + 1, hi, hg =>
    impA_true n (fun i => g (i + 1)) (fun i => c (i + 1)) (and_true_r h) i (Nat.lt_of_succ_lt_succ hi) hg

theorem impA_of : ∀ (n : Nat) (g c : Nat → Bool), (∀ i, i < n → g i = true → c i = true) → impA n g c = true
  | 0, _, _, _ => rfl
  | n + 1, g, c, h => by
    show ((!(g 0)) || c 0) && impA n (fun i => g (i + 1)) (fun i => c (i + 1)) = true
    have h2 : impA n (fun i => g (i + 1)) (fun i => c (i + 1)) = true :=
      impA_of n _ _ (fun i hi hg => h (i + 1) (Nat.succ_lt_succ hi) hg)
    rw [h2]
    cases hg : g 0 with
    | false => rfl
    | true => rw [h 0 (Nat.zero_lt_succ n) hg]; rfl

theorem beq_self : ∀ j : Nat, Nat.beq j j = true
  | 0 => rfl
  | j + 1 => beq_self j

theorem eq_of_beq : ∀ i j : Nat, Nat.beq i j = true → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion (show false = true from h)
  | _ + 1, 0, h => Bool.noConfusion (show false = true from h)
  | i + 1, j + 1, h => congrArg Nat.succ (eq_of_beq i j h)

theorem or_true_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem allT_true (c : Nat → Bool) : ∀ ms, allT c ms = true → ∀ i, memB ms i = true → c i = true
  | [], _, _, hm => Bool.noConfusion (show false = true from hm)
  | j :: ms, h, i, hm =>
    match or_true_cases hm with
    | Or.inl he => by rw [eq_of_beq _ _ he]; exact and_true_l h
    | Or.inr hm' => allT_true c ms (and_true_r h) i hm'

theorem allT_of (c : Nat → Bool) : ∀ ms, (∀ i, memB ms i = true → c i = true) → allT c ms = true
  | [], _ => rfl
  | j :: ms, h => by
    show (c j && allT c ms) = true
    have h1 : c j = true := h j (by show (Nat.beq j j || memB ms j) = true; rw [beq_self]; rfl)
    have h2 : allT c ms = true := allT_of c ms (fun i hm => h i (by
      show (Nat.beq i j || memB ms i) = true
      rw [hm]; cases Nat.beq i j <;> rfl))
    rw [h1, h2]; rfl

theorem mem_lt (n : Nat) : ∀ ms, AllLt n ms → ∀ i, memB ms i = true → i < n
  | [], _, _, hm => Bool.noConfusion (show false = true from hm)
  | j :: ms, ⟨h1, h2⟩, i, hm =>
    match or_true_cases hm with
    | Or.inl he => by rw [eq_of_beq _ _ he]; exact h1
    | Or.inr hm' => mem_lt n ms h2 i hm'

/-- **An AND gate as a bitmask.** -/
theorem allT_mask (n x : Nat) (ms : List Nat) (h : AllLt n ms) : allT (bitN x) ms = subB n (maskOf n ms) x := by
  unfold maskOf
  rw [subB_mk]
  cases ha : allT (bitN x) ms with
  | true =>
    exact (impA_of n _ _ (fun i _ hg => allT_true (bitN x) ms ha i hg)).symm
  | false =>
    cases hi : impA n (memB ms) (bitN x) with
    | false => rfl
    | true =>
      have := allT_of (bitN x) ms (fun i hm => impA_true n _ _ hi i (mem_lt n ms h i hm) hm)
      rw [ha] at this
      exact absurd this (by decide)

def maskL (n : Nat) : List (List Nat) → List Nat
  | [] => []
  | ms :: L => maskOf n ms :: maskL n L

def AllLtL (n : Nat) : List (List Nat) → Prop
  | [] => True
  | ms :: L => AllLt n ms ∧ AllLtL n L

theorem ind_match (b : Bool) : Int.ofNat (match b with | true => 1 | false => 0) = ind b := by cases b <;> rfl

/-- **The count of true AND gates is the bitmask count of AccSymAnd.** -/
theorem cnt_mask (n x : Nat) : ∀ L, AllLtL n L → Int.ofNat (cntA (bitN x) L) = cntL n x (maskL n L)
  | [], _ => rfl
  | ms :: L, ⟨h1, h2⟩ => by
    show Int.ofNat ((match allT (bitN x) ms with | true => 1 | false => 0) + cntA (bitN x) L) =
      ind (subB n (maskOf n ms) x) + cntL n x (maskL n L)
    rw [← cnt_mask n x L h2, ← allT_mask n x ms h1, ← ind_match]
    rfl

end LibAccMaskBridge

#print axioms LibAccMaskBridge.subB_mk
#print axioms LibAccMaskBridge.impA_true
#print axioms LibAccMaskBridge.impA_of
#print axioms LibAccMaskBridge.allT_true
#print axioms LibAccMaskBridge.allT_of
#print axioms LibAccMaskBridge.mem_lt
#print axioms LibAccMaskBridge.allT_mask
#print axioms LibAccMaskBridge.cnt_mask

#print axioms LibAccMaskBridge.and_true_l
#print axioms LibAccMaskBridge.and_true_r
#print axioms LibAccMaskBridge.beq_self
#print axioms LibAccMaskBridge.eq_of_beq
#print axioms LibAccMaskBridge.or_true_cases
#print axioms LibAccMaskBridge.ind_match
