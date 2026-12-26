/-
  lib/acc/AccZsList.lean — T46 shared library, P vs NP cell 5' (round 813). **Zero-sum blocks in lists.** With own
  list helpers (tk, dp, getE, lsum; no core List lemmas), a list L of length at least m^k with per-element values
  val e j (coordinates j < k) has a nonempty block B = tk r (dp s L), s + r <= m^k, whose coordinate sums lsum are all
  divisible by m (zs_list). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZsPrefix
namespace LibAccZsList
set_option autoImplicit false
open LibAccZsPrefix (bsum zs_block)

variable {β : Type}

def len : List β → Nat
  | [] => 0
  | _ :: l => len l + 1

def tk : Nat → List β → List β
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => a :: tk n l

def dp : Nat → List β → List β
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: l => dp n l

def app : List β → List β → List β
  | [], m => m
  | a :: l, m => a :: app l m

def lsum (val : β → Nat → Nat) (j : Nat) : List β → Nat
  | [] => 0
  | e :: l => val e j + lsum val j l

theorem tk_nil : ∀ r, tk r ([] : List β) = []
  | 0 => rfl
  | _ + 1 => rfl

theorem lsum_app (val : β → Nat → Nat) (j : Nat) : ∀ (l m : List β), lsum val j (app l m) = lsum val j l + lsum val j m
  | [], m => (Nat.zero_add _).symm
  | e :: l, m => by
    show val e j + lsum val j (app l m) = val e j + lsum val j l + lsum val j m
    rw [lsum_app val j l m, Nat.add_assoc]

theorem tk_dp : ∀ (s : Nat) (l : List β), app (tk s l) (dp s l) = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | s + 1, a :: l => by
    show a :: app (tk s l) (dp s l) = a :: l
    rw [tk_dp s l]

theorem dp_dp : ∀ (s r : Nat) (l : List β), dp r (dp s l) = dp (s + r) l
  | 0, r, l => by rw [Nat.zero_add]; rfl
  | s + 1, r, [] => by
    show dp r [] = dp (s + 1 + r) []
    cases r with
    | zero => rfl
    | succ r => rw [Nat.add_succ]; rfl
  | s + 1, r, a :: l => by
    show dp r (dp s l) = dp (s + 1 + r) (a :: l)
    rw [Nat.add_right_comm s 1 r, dp_dp s r l]; rfl

theorem lsum_tk (val : β → Nat → Nat) (j : Nat) : ∀ (s r : Nat) (l : List β),
    lsum val j (tk (s + r) l) = lsum val j (tk s l) + lsum val j (tk r (dp s l))
  | 0, r, l => by rw [Nat.zero_add]; exact (Nat.zero_add _).symm
  | s + 1, r, [] => by
    show lsum val j (tk (s + 1 + r) []) = 0 + lsum val j (tk r [])
    rw [tk_nil, tk_nil]
    exact (Nat.zero_add _).symm
  | s + 1, r, a :: l => by
    rw [Nat.add_right_comm s 1 r]
    show val a j + lsum val j (tk (s + r) l) = val a j + lsum val j (tk s l) + lsum val j (tk r (dp s l))
    rw [lsum_tk val j s r l, Nat.add_assoc]

theorem le_cancel_l : ∀ (s a b : Nat), s + a ≤ s + b → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | s + 1, a, b, h => by
    rw [Nat.add_right_comm s 1 a, Nat.add_right_comm s 1 b] at h
    exact le_cancel_l s a b (Nat.le_of_succ_le_succ h)

theorem len_app : ∀ (l m : List β), len (app l m) = len l + len m
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show len (app l m) + 1 = len l + 1 + len m
    rw [len_app l m, Nat.add_right_comm]

theorem len_tk : ∀ (r : Nat) (l : List β), r ≤ len l → len (tk r l) = r
  | 0, _, _ => rfl
  | r + 1, [], h => absurd h (Nat.not_succ_le_zero r)
  | r + 1, _ :: l, h => by
    show len (tk r l) + 1 = r + 1
    rw [len_tk r l (Nat.le_of_succ_le_succ h)]

theorem len_dp : ∀ (s : Nat) (l : List β), s ≤ len l → len l = s + len (dp s l)
  | 0, l, _ => (Nat.zero_add _).symm
  | s + 1, [], h => absurd h (Nat.not_succ_le_zero s)
  | s + 1, _ :: l, h => by
    show len l + 1 = s + 1 + len (dp s l)
    rw [len_dp s l (Nat.le_of_succ_le_succ h), Nat.add_right_comm]

/-- **A zero-sum block in a list.** For a list of length at least m^k, some block B = tk r (dp s l) with
    0 < r = len B and s + r <= m^k has all coordinate sums divisible by m; removing it leaves
    rest = tk s l ++ dp (s + r) l with len l = r + len rest and lsum l = lsum B + lsum rest. -/
theorem zs_list (m k : Nat) (hm : 0 < m) (val : β → Nat → Nat) (l : List β) (hl : m ^ k ≤ len l) :
    ∃ B rest : List β, 0 < len B ∧ len B ≤ m ^ k ∧ len l = len B + len rest ∧
      (∀ j, lsum val j l = lsum val j B + lsum val j rest) ∧ (∀ j, j < k → m ∣ lsum val j B) := by
  let c : Nat → Nat := fun u => LibAccDavBound.code m (fun j => lsum val j (tk u l)) k
  have hc : ∀ i, i ≤ m ^ k → c i < m ^ k := fun i _ => LibAccDavBound.code_lt m hm _ k
  obtain ⟨s, t, hst, ht, he⟩ := LibAccPhpEq.php_eq (m ^ k) c hc
  obtain ⟨d, hd⟩ := Nat.le.dest hst
  have et : s + (d + 1) = t := by rw [← hd, Nat.succ_add, ← Nat.add_succ]
  have hsr : s + (d + 1) ≤ len l := by rw [et]; exact Nat.le_trans ht hl
  have hs : s ≤ len l := Nat.le_trans (Nat.le_add_right s (d + 1)) hsr
  have hdl := len_dp s l hs
  have hr : d + 1 ≤ len (dp s l) := by
    rw [hdl] at hsr; exact le_cancel_l _ _ _ hsr
  refine ⟨tk (d + 1) (dp s l), app (tk s l) (dp (s + (d + 1)) l), ?_, ?_, ?_, ?_, ?_⟩
  · rw [len_tk _ _ hr]; exact Nat.succ_pos d
  · rw [len_tk _ _ hr, ← Nat.zero_add (d + 1)]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.zero_le s) _) (by rw [et]; exact ht)
  · have e1 := tk_dp (d + 1) (dp s l)
    rw [dp_dp] at e1
    have e2 : len (dp s l) = len (tk (d + 1) (dp s l)) + len (dp (s + (d + 1)) l) := by
      rw [← len_app, e1]
    rw [len_app, hdl, e2, len_tk _ _ hr]
    rw [len_tk s l hs]
    rw [← Nat.add_assoc, Nat.add_comm s (d + 1), Nat.add_assoc]
  · intro j
    have e1 := tk_dp (d + 1) (dp s l)
    rw [dp_dp] at e1
    have e0 := tk_dp s l
    have a : lsum val j l = lsum val j (tk s l) + (lsum val j (tk (d + 1) (dp s l)) + lsum val j (dp (s + (d + 1)) l)) := by
      rw [← lsum_app, e1, ← lsum_app, e0]
    rw [a, lsum_app, ← Nat.add_assoc, Nat.add_comm (lsum val j (tk s l)), Nat.add_assoc]
  · intro j hj
    have hr' := LibAccDavBound.code_inj m hm _ _ k he j hj
    rw [← et, lsum_tk val j s (d + 1) l] at hr'
    exact LibAccDavBound.md_cancel m hm _ _ hr'.symm

end LibAccZsList

#print axioms LibAccZsList.len
#print axioms LibAccZsList.tk
#print axioms LibAccZsList.dp
#print axioms LibAccZsList.app
#print axioms LibAccZsList.lsum
#print axioms LibAccZsList.tk_nil
#print axioms LibAccZsList.lsum_app
#print axioms LibAccZsList.tk_dp
#print axioms LibAccZsList.dp_dp
#print axioms LibAccZsList.lsum_tk
#print axioms LibAccZsList.le_cancel_l
#print axioms LibAccZsList.len_app
#print axioms LibAccZsList.len_tk
#print axioms LibAccZsList.len_dp
#print axioms LibAccZsList.zs_list
