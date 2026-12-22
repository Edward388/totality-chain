/-
  lib/acc/AccMagNof.lean — T46 shared library, P vs NP cell 5' (wall W6 of work/PNP_MAG.md): a SYM∘AND circuit whose AND
  terms read at most k variables is a (k+1)-party number-on-forehead protocol. Variables are split into k+1 parts
  (part i < k+1); player j sees every variable outside part j. A term of at most k variables misses some part (owner_lt,
  by pigeonhole), and is assigned to the first missing part (owner). Player j announces cntJ j, the number of true terms
  it owns; that count depends only on variables outside part j (cntJ_see), is at most the number of terms (cntJ_le),
  and the counts add up to the number of true terms (cnt_split). So the circuit's output h (Σ_j cntJ j) costs
  (k+1)·log(S+1) bits: any lower bound for SYM∘AND of size S and fan-in k through this route is an NOF lower bound with
  k+1 players (after Beigel–Tarui, k = polylog N).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNechCeil

namespace LibAccMagNof
open LibAccNechSep LibAccNechCount LibAccNechED LibAccPrimeList LibAccCertPos

def evT (x : Nat → Bool) : List Nat → Bool
  | [] => true
  | i :: T => x i && evT x T

def cntT (x : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => cntT x Ts + cond (evT x T) 1 0

/-- the first j < K with P j, or K. -/
def fmA (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | K + 1 => cond (Nat.blt (fmA P K) K) (fmA P K) (cond (P K) K (K + 1))

theorem fm_spec (P : Nat → Bool) : ∀ K, fmA P K < K → P (fmA P K) = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K + 1, h => by
    revert h
    show cond (Nat.blt (fmA P K) K) (fmA P K) (cond (P K) K (K + 1)) < K + 1 →
      P (cond (Nat.blt (fmA P K) K) (fmA P K) (cond (P K) K (K + 1))) = true
    cases hb : Nat.blt (fmA P K) K with
    | true => intro _; exact fm_spec P K (Nat.le_of_ble_eq_true hb)
    | false =>
      cases hp : P K with
      | true => intro _; exact hp
      | false => intro h; exact absurd h (Nat.lt_irrefl _)

theorem fm_lt (P : Nat → Bool) : ∀ K j, j < K → P j = true → fmA P K < K
  | 0, j, h, _ => absurd h (Nat.not_lt_zero j)
  | K + 1, j, h, hj => by
    show cond (Nat.blt (fmA P K) K) (fmA P K) (cond (P K) K (K + 1)) < K + 1
    cases hb : Nat.blt (fmA P K) K with
    | true => exact Nat.lt_succ_of_lt (Nat.le_of_ble_eq_true hb)
    | false =>
      cases hp : P K with
      | true => exact Nat.lt_succ_self K
      | false =>
        match Nat.decEq j K with
        | isTrue e => rw [e, hp] at hj; exact Bool.noConfusion hj
        | isFalse e =>
          have := fm_lt P K j (lt_of_lt_succ_ne' h e) hj
          have hb' : Nat.ble (fmA P K + 1) K = false := hb
          rw [Nat.ble_eq_true_of_le this] at hb'; exact Bool.noConfusion hb'
where lt_of_lt_succ_ne' {p k : Nat} (h : p < k + 1) (hne : p ≠ k) : p < k :=
  match Nat.le.dest (Nat.le_of_lt_succ h) with
  | ⟨0, e⟩ => absurd e hne
  | ⟨d + 1, e⟩ => Nat.le.intro (show p + 1 + d = k by rw [← e]; generalize p = a; generalize d = c; lib_nat)

def missing (part : Nat → Nat) (T : List Nat) (j : Nat) : Bool := !memB j (LibAccMcsp.mapB part T)

def owner (part : Nat → Nat) (k : Nat) (T : List Nat) : Nat := fmA (missing part T) (k + 1)

theorem rng_lt : ∀ n x, memB x (rng n) = true → x < n
  | 0, _, h => Bool.noConfusion h
  | n + 1, x, h => by
    have h' : (Nat.beq x n || memB x (rng n)) = true := h
    cases hb : Nat.beq x n with
    | true => rw [Nat.eq_of_beq_eq_true hb]; exact Nat.lt_succ_self n
    | false => rw [hb] at h'; exact Nat.lt_succ_of_lt (rng_lt n x h')

theorem dist_rng : ∀ n, DistL (rng n)
  | 0 => trivial
  | n + 1 => ⟨by
      cases h : memB n (rng n) with
      | false => rfl
      | true => exact absurd (rng_lt n n h) (Nat.lt_irrefl n), dist_rng n⟩

theorem sub_all (S : List Nat) : ∀ K, (∀ j, j < K → memB j S = true) → SubB S (rng K)
  | 0, _ => trivial
  | K + 1, h => ⟨h K (Nat.lt_succ_self K), sub_all S K (fun j hj => h j (Nat.lt_succ_of_lt hj))⟩

theorem all_or_miss (S : List Nat) : ∀ K, (∀ j, j < K → memB j S = true) ∨ ∃ j, j < K ∧ memB j S = false
  | 0 => .inl (fun j h => absurd h (Nat.not_lt_zero j))
  | K + 1 => match all_or_miss S K with
    | .inr ⟨j, hj, hm⟩ => .inr ⟨j, Nat.lt_succ_of_lt hj, hm⟩
    | .inl h => by
      cases hm : memB K S with
      | false => exact .inr ⟨K, Nat.lt_succ_self K, hm⟩
      | true => exact .inl (fun j hj => match Nat.decEq j K with
          | isTrue e => by rw [e]; exact hm
          | isFalse e => h j (fm_lt.lt_of_lt_succ_ne' hj e))

/-- **A term with at most k variables misses one of k+1 parts.** -/
theorem owner_lt (part : Nat → Nat) (k : Nat) (T : List Nat) (hT : T.length ≤ k) : owner part k T < k + 1 :=
  match all_or_miss (LibAccMcsp.mapB part T) (k + 1) with
  | .inr ⟨j, hj, hm⟩ => fm_lt _ (k + 1) j hj (by show (!memB j (LibAccMcsp.mapB part T)) = true; rw [hm]; rfl)
  | .inl h => by
    have hp := pigeon _ _ (dist_rng (k + 1)) (sub_all _ (k + 1) h)
    rw [len_rng, len_map] at hp
    exact absurd (Nat.le_trans hp hT) (Nat.not_succ_le_self k)

theorem not_mem_part (part : Nat → Nat) (j : Nat) : ∀ T : List Nat, memB j (LibAccMcsp.mapB part T) = false →
    ∀ i, LibAccMcsp.Mem i T → part i ≠ j
  | [], _, _, h => nomatch h
  | a :: T, hm, i, hi => by
    have hm' : (Nat.beq j (part a) || memB j (LibAccMcsp.mapB part T)) = false := hm
    have hs := LibAccNechAF.or_false_l _ _ hm'
    match hi with
    | Or.inl e => rw [e]; intro e2; rw [e2, LibMod.beq_self] at hs; exact Bool.noConfusion hs.1
    | Or.inr h => exact not_mem_part part j T hs.2 i h

/-- the terms owned by player j: none of their variables is in part j. -/
theorem owned_see (part : Nat → Nat) (k : Nat) (T : List Nat) (hT : T.length ≤ k) :
    ∀ i, LibAccMcsp.Mem i T → part i ≠ owner part k T := by
  have h := fm_spec (missing part T) (k + 1) (owner_lt part k T hT)
  have h' : memB (owner part k T) (LibAccMcsp.mapB part T) = false := by
    revert h; show (!memB (owner part k T) (LibAccMcsp.mapB part T)) = true → _
    cases memB (owner part k T) (LibAccMcsp.mapB part T) with
    | true => intro h; exact Bool.noConfusion h
    | false => intro _; rfl
  exact not_mem_part part _ T h'

theorem evT_congr (x x' : Nat → Bool) : ∀ T : List Nat, (∀ i, LibAccMcsp.Mem i T → x i = x' i) → evT x T = evT x' T
  | [], _ => rfl
  | a :: T, h => by
    show (x a && evT x T) = (x' a && evT x' T)
    rw [h a (Or.inl rfl), evT_congr x x' T (fun i hi => h i (Or.inr hi))]

def cntJ (part : Nat → Nat) (k : Nat) (x : Nat → Bool) (j : Nat) : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => cntJ part k x j Ts + cond (Nat.beq (owner part k T) j && evT x T) 1 0

def AllLen (k : Nat) : List (List Nat) → Prop
  | [] => True
  | T :: Ts => T.length ≤ k ∧ AllLen k Ts

/-- **Player j's count depends only on what player j sees.** -/
theorem cntJ_see (part : Nat → Nat) (k j : Nat) (x x' : Nat → Bool) (hx : ∀ i, part i ≠ j → x i = x' i) :
    ∀ Ts, AllLen k Ts → cntJ part k x j Ts = cntJ part k x' j Ts
  | [], _ => rfl
  | T :: Ts, ⟨hT, hs⟩ => by
    show cntJ part k x j Ts + cond (Nat.beq (owner part k T) j && evT x T) 1 0 =
      cntJ part k x' j Ts + cond (Nat.beq (owner part k T) j && evT x' T) 1 0
    rw [cntJ_see part k j x x' hx Ts hs]
    cases hb : Nat.beq (owner part k T) j with
    | false => rfl
    | true =>
      have e := Nat.eq_of_beq_eq_true hb
      have hs' := owned_see part k T hT
      rw [evT_congr x x' T (fun i hi => hx i (by rw [← e]; exact hs' i hi))]

theorem cntJ_le (part : Nat → Nat) (k j : Nat) (x : Nat → Bool) : ∀ Ts : List (List Nat), cntJ part k x j Ts ≤ Ts.length
  | [] => Nat.le_refl 0
  | T :: Ts => by
    show cntJ part k x j Ts + cond (Nat.beq (owner part k T) j && evT x T) 1 0 ≤ Ts.length + 1
    exact Nat.add_le_add (cntJ_le part k j x Ts) (by cases (Nat.beq (owner part k T) j && evT x T) <;> decide)

theorem ind_one (c : Nat) : ∀ K, c < K → sI (fun i => cond (Nat.beq c i) 1 0) K = 1
  | 0, h => absurd h (Nat.not_lt_zero c)
  | K + 1, h => by
    show sI (fun i => cond (Nat.beq c i) 1 0) K + cond (Nat.beq c K) 1 0 = 1
    match Nat.decEq c K with
    | isTrue e =>
      rw [(ind_sum c K).2 (by rw [e]; exact Nat.le_refl K), e, LibMod.beq_self]; rfl
    | isFalse e =>
      rw [ind_one c K (fm_lt.lt_of_lt_succ_ne' h e), LibAccNechED.beq_ne e]; rfl

theorem split_one (c K : Nat) (hc : c < K) (b : Bool) :
    sI (fun i => cond (Nat.beq c i && b) 1 0) K = cond b 1 0 := by
  cases b with
  | false => exact sI_zero _ (fun i => by cases Nat.beq c i <;> rfl) K
  | true =>
    have e : ∀ K', sI (fun i => cond (Nat.beq c i && true) 1 0) K' = sI (fun i => cond (Nat.beq c i) 1 0) K' := by
      intro K'; induction K' with
      | zero => rfl
      | succ K' ih =>
        show sI _ K' + cond (Nat.beq c K' && true) 1 0 = sI _ K' + cond (Nat.beq c K') 1 0
        rw [ih]; cases Nat.beq c K' <;> rfl
    rw [e K, ind_one c K hc]; rfl

/-- **The counts add up**: the number of true terms is Σ_{j ≤ k} cntJ j. -/
theorem cnt_split (part : Nat → Nat) (k : Nat) (x : Nat → Bool) :
    ∀ Ts, AllLen k Ts → cntT x Ts = sI (fun j => cntJ part k x j Ts) (k + 1)
  | [], _ => (sI_zero _ (fun _ => rfl) (k + 1)).symm
  | T :: Ts, ⟨hT, hs⟩ => by
    show cntT x Ts + cond (evT x T) 1 0 =
      sI (fun j => cntJ part k x j Ts + cond (Nat.beq (owner part k T) j && evT x T) 1 0) (k + 1)
    rw [sI_add, cnt_split part k x Ts hs, split_one _ _ (owner_lt part k T hT)]

/-- **SYM∘AND with fan-in k is a (k+1)-party NOF protocol.** -/
theorem nof_sim (part : Nat → Nat) (k : Nat) (h : Nat → Bool) (Ts : List (List Nat)) (hk : AllLen k Ts) :
    (∀ x, h (cntT x Ts) = h (sI (fun j => cntJ part k x j Ts) (k + 1))) ∧
    (∀ j x x', (∀ i, part i ≠ j → x i = x' i) → cntJ part k x j Ts = cntJ part k x' j Ts) ∧
    (∀ j x, cntJ part k x j Ts ≤ Ts.length) :=
  ⟨fun x => by rw [cnt_split part k x Ts hk], fun j x x' hx => cntJ_see part k j x x' hx Ts hk,
   fun j x => cntJ_le part k j x Ts⟩

end LibAccMagNof

#print axioms LibAccMagNof.fm_spec
#print axioms LibAccMagNof.fm_lt
#print axioms LibAccMagNof.rng_lt
#print axioms LibAccMagNof.dist_rng
#print axioms LibAccMagNof.sub_all
#print axioms LibAccMagNof.all_or_miss
#print axioms LibAccMagNof.owner_lt
#print axioms LibAccMagNof.not_mem_part
#print axioms LibAccMagNof.owned_see
#print axioms LibAccMagNof.evT_congr
#print axioms LibAccMagNof.cntJ_see
#print axioms LibAccMagNof.cntJ_le
#print axioms LibAccMagNof.ind_one
#print axioms LibAccMagNof.split_one
#print axioms LibAccMagNof.cnt_split
#print axioms LibAccMagNof.nof_sim
