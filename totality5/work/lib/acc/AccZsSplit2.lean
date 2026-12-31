/-
  lib/acc/AccZsSplit2.lean — T46 shared library, P vs NP cell 5' (round 815). **Zero-sum splitting with sums for every
  value function.** As AccZsList.zs_list / AccZsSplit.zs_split, but the additive split of sums holds for every value
  function w, not only the one used for divisibility (zs_list2, zs_split2). Needed to carry type counts of each gate
  along the split. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZsSplit
namespace LibAccZsSplit2
set_option autoImplicit false
open LibAccZsList (len tk dp app lsum lsum_app tk_dp dp_dp lsum_tk len_app len_tk len_dp le_cancel_l)
open LibAccZsSplit (ssum pow_pos' good)

variable {β : Type}

/-- **A zero-sum block in a list (sums split for every value function).** For a list of length at least m^k, some block B = tk r (dp s l) with
    0 < r = len B and s + r <= m^k has all coordinate sums divisible by m; removing it leaves
    rest = tk s l ++ dp (s + r) l with len l = r + len rest and lsum l = lsum B + lsum rest. -/
theorem zs_list2 (m k : Nat) (hm : 0 < m) (val : β → Nat → Nat) (l : List β) (hl : m ^ k ≤ len l) :
    ∃ B rest : List β, 0 < len B ∧ len B ≤ m ^ k ∧ len l = len B + len rest ∧
      (∀ (w : β → Nat → Nat) j, lsum w j l = lsum w j B + lsum w j rest) ∧ (∀ j, j < k → m ∣ lsum val j B) := by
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
  · intro w j
    have e1 := tk_dp (d + 1) (dp s l)
    rw [dp_dp] at e1
    have e0 := tk_dp s l
    have a : lsum w j l = lsum w j (tk s l) + (lsum w j (tk (d + 1) (dp s l)) + lsum w j (dp (s + (d + 1)) l)) := by
      rw [← lsum_app, e1, ← lsum_app, e0]
    rw [a, lsum_app, ← Nat.add_assoc, Nat.add_comm (lsum w j (tk s l)), Nat.add_assoc]
  · intro j hj
    have hr' := LibAccDavBound.code_inj m hm _ _ k he j hj
    rw [← et, lsum_tk val j s (d + 1) l] at hr'
    exact LibAccDavBound.md_cancel m hm _ _ hr'.symm

/-- **Zero-sum blocks plus a short remainder (sums split for every value function).** -/
theorem zs_split2 (m k : Nat) (hm : 0 < m) (val : β → Nat → Nat) : ∀ (fuel : Nat) (l : List β), len l ≤ fuel →
    ∃ (bs : List (List β)) (Q : List β), len Q < m ^ k ∧ (∀ B, B ∈ bs → good m k val B) ∧
      ∀ (w : β → Nat → Nat) j, lsum w j l = ssum w j bs + lsum w j Q
  | 0, l, h => ⟨[], l, Nat.lt_of_le_of_lt h (pow_pos' m hm k), (fun _ hB => by cases hB),
      fun w j => (Nat.zero_add _).symm⟩
  | fuel + 1, l, h =>
    match Nat.lt_or_ge (len l) (m ^ k) with
    | Or.inl hl => ⟨[], l, hl, (fun _ hB => by cases hB), fun w j => (Nat.zero_add _).symm⟩
    | Or.inr hl => by
      obtain ⟨B, rest, hB0, hBm, hlen, hsum, hdiv⟩ := zs_list2 m k hm val l hl
      have hr : len rest ≤ fuel := by
        have e : len B + len rest ≤ fuel + 1 := by rw [← hlen]; exact h
        have e2 : 1 + len rest ≤ len B + len rest := Nat.add_le_add_right hB0 _
        have e3 : 1 + len rest ≤ fuel + 1 := Nat.le_trans e2 e
        rw [Nat.add_comm 1] at e3
        exact Nat.le_of_succ_le_succ e3
      obtain ⟨bs, Q, hQ, hgood, hs⟩ := zs_split2 m k hm val fuel rest hr
      refine ⟨B :: bs, Q, hQ, ?_, ?_⟩
      · intro C hC
        cases hC with
        | head => exact ⟨hB0, hBm, hdiv⟩
        | tail _ hC' => exact hgood C hC'
      · intro w j
        show lsum w j l = lsum w j B + ssum w j bs + lsum w j Q
        rw [hsum w j, hs w j, Nat.add_assoc]

end LibAccZsSplit2

#print axioms LibAccZsSplit2.zs_list2
#print axioms LibAccZsSplit2.zs_split2
