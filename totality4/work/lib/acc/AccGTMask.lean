/-
  lib/acc/AccGTMask.lean — T46 shared library, P vs NP cell 5' (round 1639, MixLB route (1), step 4): candidate
  classes as masks. maskL B k lists the Boolean words of length B with k entries true; there are cB B k of them
  (len_maskL) and each counts k trues among its first B places (cnt_of_mem). For keys κ u < K on the places u < B
  with B > K (m - 1), the mask fm v of the first m places carrying the most frequent key v is in maskL B m and every
  true place carries key v (mono_mask; pigeonhole by AccGTAvg.ex_ge_avg and AccGTBlock.sum_ind). These are the
  candidates of one greedy round of the deterministic Grolmusz–Tardos clustering (SIAM J. Comput. 29 (2000),
  Lemma 3.4, p. 1214). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTBlock

namespace LibAccGTMask
open LibAccGTAvg
open LibAccGTBlock (cB sumC_congr sum_ind)
open LibList (rangeL len_rangeL)

/-- the words of length B with k trues. -/
def maskL : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | B + 1, 0 => (maskL B 0).map (List.cons false)
  | B + 1, k + 1 => (maskL B (k + 1)).map (List.cons false) ++ (maskL B k).map (List.cons true)

theorem len_maskL0 : ∀ B, (maskL B 0).length = 1
  | 0 => rfl
  | B + 1 => by
    show ((maskL B 0).map (List.cons false)).length = 1
    rw [LibList.len_map, len_maskL0 B]

theorem cB_zero : ∀ B, cB B 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

/-- **the number of candidates.** -/
theorem len_maskL : ∀ B k, (maskL B k).length = cB B k
  | B, 0 => by rw [len_maskL0, cB_zero]
  | 0, _ + 1 => rfl
  | B + 1, k + 1 => by
    show ((maskL B (k + 1)).map (List.cons false) ++ (maskL B k).map (List.cons true)).length = cB B k + cB B (k + 1)
    rw [LibList.len_append, LibList.len_map, LibList.len_map, len_maskL B (k + 1), len_maskL B k]
    exact Nat.add_comm _ _

/-- the entry at place u (false past the end). -/
def maskAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, u + 1 => maskAt l u

/-- the number of trues among the first n places. -/
def cntPre (l : List Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntPre l n + ib (maskAt l n)

theorem cntPre_cons (b : Bool) (l : List Bool) : ∀ n, cntPre (b :: l) (n + 1) = ib b + cntPre l n
  | 0 => by show 0 + ib b = ib b + 0; rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show cntPre (b :: l) (n + 1) + ib (maskAt l n) = ib b + (cntPre l n + ib (maskAt l n))
    rw [cntPre_cons b l n, Nat.add_assoc]

theorem mem_cons_map {b : Bool} {w : List Bool} {L : List (List Bool)} (h : w ∈ L.map (List.cons b)) :
    ∃ w', w' ∈ L ∧ w = b :: w' := LibList.mem_map_ex h

/-- **each candidate has k trues among its B places.** -/
theorem cnt_of_mem : ∀ (B k : Nat) (w : List Bool), w ∈ maskL B k → cntPre w B = k
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => absurd h List.not_mem_nil
  | B + 1, 0, w, h => by
    obtain ⟨w', hw', e⟩ := mem_cons_map h
    rw [e, cntPre_cons, cnt_of_mem B 0 w' hw']; rfl
  | B + 1, k + 1, w, h => by
    cases LibList.mem_append_or h with
    | inl h1 =>
      obtain ⟨w', hw', e⟩ := mem_cons_map h1
      rw [e, cntPre_cons, cnt_of_mem B (k + 1) w' hw']
      exact Nat.zero_add _
    | inr h2 =>
      obtain ⟨w', hw', e⟩ := mem_cons_map h2
      rw [e, cntPre_cons, cnt_of_mem B k w' hw']
      exact Nat.add_comm 1 k

/-- the keys of places 0, ..., B - 1. -/
def kl (κ : Nat → Nat) : Nat → List Nat
  | 0 => []
  | B + 1 => κ 0 :: kl (fun u => κ (u + 1)) B

theorem len_kl : ∀ (B : Nat) (κ : Nat → Nat), (kl κ B).length = B
  | 0, _ => rfl
  | B + 1, κ => congrArg Nat.succ (len_kl B (fun u => κ (u + 1)))

/-- how often v occurs. -/
def cntv (v : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => ib (Nat.beq c v) + cntv v cs

/-- the first k places carrying key v. -/
def fm (v : Nat) : List Nat → Nat → List Bool
  | [], _ => []
  | _ :: cs, 0 => false :: fm v cs 0
  | c :: cs, k + 1 => cond (Nat.beq c v) (true :: fm v cs k) (false :: fm v cs (k + 1))

theorem fm_mem (v : Nat) : ∀ (cs : List Nat) (k : Nat), k ≤ cntv v cs → fm v cs k ∈ maskL cs.length k
  | [], 0, _ => List.Mem.head _
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: cs, 0, _ => LibList.mem_map_of' (List.cons false) (fm_mem v cs 0 (Nat.zero_le _))
  | c :: cs, k + 1, h => by
    revert h
    show k + 1 ≤ ib (Nat.beq c v) + cntv v cs →
      cond (Nat.beq c v) (true :: fm v cs k) (false :: fm v cs (k + 1)) ∈
        (maskL cs.length (k + 1)).map (List.cons false) ++ (maskL cs.length k).map (List.cons true)
    cases Nat.beq c v
    · intro h
      exact LibList.mem_append_l _ (LibList.mem_map_of' (List.cons false)
        (fm_mem v cs (k + 1) (Nat.le_trans h (Nat.le_of_eq (Nat.zero_add _)))))
    · intro h
      exact LibList.mem_append_r _ (LibList.mem_map_of' (List.cons true)
        (fm_mem v cs k (Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_of_eq (Nat.add_comm 1 _))))))

/-- **every true place of fm carries key v.** -/
theorem fm_key (v : Nat) : ∀ (B : Nat) (κ : Nat → Nat) (k u : Nat), maskAt (fm v (kl κ B) k) u = true → κ u = v
  | 0, _, _, _, h => absurd h (fun e => Bool.noConfusion e)
  | B + 1, κ, 0, 0, h => absurd h (fun e => Bool.noConfusion e)
  | B + 1, κ, 0, u + 1, h => fm_key v B (fun u => κ (u + 1)) 0 u h
  | B + 1, κ, k + 1, u, h => by
    revert h
    show maskAt (cond (Nat.beq (κ 0) v) (true :: fm v (kl (fun u => κ (u + 1)) B) k)
      (false :: fm v (kl (fun u => κ (u + 1)) B) (k + 1))) u = true → κ u = v
    cases hb : Nat.beq (κ 0) v with
    | false =>
      cases u with
      | zero => intro h; exact absurd h (fun e => Bool.noConfusion e)
      | succ u => intro h; exact fm_key v B (fun u => κ (u + 1)) (k + 1) u h
    | true =>
      cases u with
      | zero => intro _; exact Nat.eq_of_beq_eq_true hb
      | succ u => intro h; exact fm_key v B (fun u => κ (u + 1)) k u h

theorem kl_lt (K : Nat) : ∀ (B : Nat) (κ : Nat → Nat), (∀ u, u < B → κ u < K) → ∀ c, c ∈ kl κ B → c < K
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | B + 1, κ, hκ, c, h => by
    cases h with
    | head => exact hκ 0 (Nat.succ_pos B)
    | tail _ h' => exact kl_lt K B (fun u => κ (u + 1)) (fun u hu => hκ (u + 1) (Nat.succ_lt_succ hu)) c h'

/-- the key counts add up to the length. -/
theorem sum_cntv (K : Nat) : ∀ cs : List Nat, (∀ c, c ∈ cs → c < K) → sumC (fun v => cntv v cs) (rangeL K) = cs.length
  | [], _ => zero_sum K
  | c :: cs, h => by
    rw [sumC_congr (fun v => cntv v (c :: cs)) (fun v => ib (Nat.beq c v) + cntv v cs) (fun _ => rfl), sumC_add,
      sum_ind c K (h c (List.Mem.head cs)), sum_cntv K cs (fun x hx => h x (List.Mem.tail c hx))]
    exact Nat.add_comm _ _
where
  zero_sum : ∀ J, sumC (fun v => cntv v []) (rangeL J) = 0
    | 0 => rfl
    | J + 1 => by
      show sumC _ (rangeL J ++ [J]) = 0
      rw [LibAccGTBlock.sumC_app, zero_sum J]; rfl

/-- **a candidate on which the key is constant.** -/
theorem mono_mask (κ : Nat → Nat) (K m B : Nat) (hK : 0 < K) (hκ : ∀ u, u < B → κ u < K)
    (hB : K * (m - 1) < B) (hm : 1 ≤ m) :
    ∃ w v, w ∈ maskL B m ∧ ∀ u, maskAt w u = true → κ u = v := by
  obtain ⟨v, _, hv⟩ := ex_ge_avg (fun v => cntv v (kl κ B)) B (rangeL K) (by rw [len_rangeL]; exact hK)
    (Nat.le_of_eq ((sum_cntv K (kl κ B) (kl_lt K B κ hκ)).trans (len_kl B κ)).symm)
  rw [len_rangeL] at hv
  have hc : m ≤ cntv v (kl κ B) := by
    obtain ⟨m', hm'⟩ := Nat.le.dest hm
    rw [← hm'] at hB ⊢
    have e : 1 + m' - 1 = m' := by rw [Nat.add_comm]; rfl
    rw [e] at hB
    have hlt : K * m' < K * cntv v (kl κ B) := Nat.lt_of_lt_of_le hB hv
    generalize cntv v (kl κ B) = c at hlt ⊢
    rw [Nat.add_comm]
    exact Nat.lt_of_not_le (fun hc => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left K hc)))
  refine ⟨fm v (kl κ B) m, v, ?_, fun u hu => fm_key v B κ m u hu⟩
  have h := fm_mem v (kl κ B) m hc
  rw [len_kl] at h
  exact h

end LibAccGTMask

#print axioms LibAccGTMask.len_maskL0
#print axioms LibAccGTMask.cB_zero
#print axioms LibAccGTMask.len_maskL
#print axioms LibAccGTMask.cntPre_cons
#print axioms LibAccGTMask.mem_cons_map
#print axioms LibAccGTMask.cnt_of_mem
#print axioms LibAccGTMask.len_kl
#print axioms LibAccGTMask.fm_mem
#print axioms LibAccGTMask.fm_key
#print axioms LibAccGTMask.kl_lt
#print axioms LibAccGTMask.sum_cntv
#print axioms LibAccGTMask.mono_mask
