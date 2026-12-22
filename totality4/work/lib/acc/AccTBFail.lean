/-
  lib/acc/AccTBFail.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 206 (wall W34b at the
  Tardos–Barrington strength, positive form): if k MOD_6 gates of degree d all accept the empty input and
  n ≥ need (k·d) (2dk + 1) 0 (≤ 2dk + 1 + 2^(2dk+1)·kd), then all k gates accept a common nonempty F ⊆ [0, n)
  (degd_tb). The witness is found by a finite search over the subsets of [0, n) (srch) — no excluded middle: if
  the search fails, every nonempty subset is rejected by some gate and lib/acc/AccTBMulti.tb_and bounds n. This
  replaces the tower bound of lib/acc/AccDegDFail.degd_fail by 2^{O(dk)}.
    ok, ok_true, ok_false, nz', srch, srch_some, srch_none, gl, len_gl, mem_gl, gl_mem, degd_tb, degd_tb_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBMulti

namespace LibAccTBFail
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeDeg LibAccTBStack LibAccTBMulti LibAccDeg2Ramsey

/-- all of the first k gates accept F. -/
def ok (a : Nat → List Nat → Nat) (d : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | j + 1, F => Nat.beq (md 6 (gv0 (a j) F d)) 0 && ok a d j F

theorem ok_true (a : Nat → List Nat → Nat) (d : Nat) (F : List Nat) : ∀ k, ok a d k F = true →
    ∀ j, j < k → md 6 (gv0 (a j) F d) = 0
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have h' : (Nat.beq (md 6 (gv0 (a k) F d)) 0 && ok a d k F) = true := h
    match e1 : Nat.beq (md 6 (gv0 (a k) F d)) 0, e2 : ok a d k F with
    | true, true =>
      match Nat.lt_or_ge j k with
      | Or.inl hl => exact ok_true a d F k e2 j hl
      | Or.inr hg =>
        have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
        rw [e]; exact Nat.eq_of_beq_eq_true e1
    | true, false => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | false, _ => rw [e1] at h'; exact Bool.noConfusion h'

theorem ok_false (a : Nat → List Nat → Nat) (d : Nat) (F : List Nat) : ∀ k, ok a d k F = false →
    ∃ j, j < k ∧ md 6 (gv0 (a j) F d) ≠ 0
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : (Nat.beq (md 6 (gv0 (a k) F d)) 0 && ok a d k F) = false := h
    match e1 : Nat.beq (md 6 (gv0 (a k) F d)) 0, e2 : ok a d k F with
    | true, true => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | true, false =>
      obtain ⟨j, hj, hne⟩ := ok_false a d F k e2
      exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), hne⟩
    | false, _ =>
      refine ⟨k, Nat.lt_succ_self k, fun z => ?_⟩
      rw [z] at e1; exact Bool.noConfusion e1

def nz' : List Nat → Bool
  | [] => false
  | _ :: _ => true

def srch (p : List Nat → Bool) : List (List Nat) → Option (List Nat)
  | [] => none
  | F :: L => match p F with
    | true => some F
    | false => srch p L

theorem srch_some (p : List Nat → Bool) (F : List Nat) : ∀ L : List (List Nat), srch p L = some F → F ∈ L ∧ p F = true
  | [], h => nomatch h
  | G :: L, h => by
    have h' : (match p G with | true => some G | false => srch p L) = some F := h
    match e : p G with
    | true =>
      rw [e] at h'
      have eq : G = F := Option.some.inj h'
      rw [← eq]; exact ⟨List.Mem.head _, e⟩
    | false =>
      rw [e] at h'
      obtain ⟨hm, hp⟩ := srch_some p F L h'
      exact ⟨List.Mem.tail _ hm, hp⟩

theorem srch_none (p : List Nat → Bool) : ∀ L : List (List Nat), srch p L = none → ∀ F, F ∈ L → p F = false
  | [], _, _, hF => nomatch hF
  | G :: L, h, F, hF => by
    have h' : (match p G with | true => some G | false => srch p L) = none := h
    match e : p G with
    | true => rw [e] at h'; exact nomatch h'
    | false =>
      rw [e] at h'
      match hF with
      | List.Mem.head _ => exact e
      | List.Mem.tail _ hm => exact srch_none p L h' F hm

/-- the gate list. -/
def gl (a : Nat → List Nat → Nat) (d : Nat) : Nat → List (List Nat → Nat)
  | 0 => []
  | j + 1 => (fun Y => gv0 (a j) Y d) :: gl a d j

theorem len_gl (a : Nat → List Nat → Nat) (d : Nat) : ∀ k, (gl a d k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_gl a d k)

theorem mem_gl (a : Nat → List Nat → Nat) (d : Nat) : ∀ k (P : List Nat → Nat), P ∈ gl a d k →
    ∃ j, j < k ∧ P = fun Y => gv0 (a j) Y d
  | 0, _, h => nomatch h
  | k + 1, _, List.Mem.head _ => ⟨k, Nat.lt_succ_self k, rfl⟩
  | k + 1, P, List.Mem.tail _ h =>
    match mem_gl a d k P h with
    | ⟨j, hj, e⟩ => ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), e⟩

theorem gl_mem (a : Nat → List Nat → Nat) (d : Nat) : ∀ k j, j < k → (fun Y => gv0 (a j) Y d) ∈ gl a d k
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | k + 1, j, h =>
    match Nat.lt_or_ge j k with
    | Or.inl hl => List.Mem.tail _ (gl_mem a d k j hl)
    | Or.inr hg => by
      have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; exact List.Mem.head _

/-- **k MOD_6 gates of degree d accepting the empty input accept a common nonempty F ⊆ [0, n) for large n.** -/
theorem degd_tb (k d n : Nat) (a : Nat → List Nat → Nat) (h0 : ∀ j, j < k → md 6 (gv0 (a j) [] d) = 0)
    (hn : need (k * d) (k * (d + d) + 1) 0 ≤ n) :
    ∃ F, F ∈ pw (up 0 n) ∧ F ≠ [] ∧ ∀ j, j < k → md 6 (gv0 (a j) F d) = 0 := by
  match e : srch (fun F => nz' F && ok a d k F) (pw (up 0 n)) with
  | some F =>
    obtain ⟨hm, hp⟩ := srch_some _ F _ e
    match F, hm, hp with
    | [], _, hp => exact Bool.noConfusion hp
    | f :: F', hm, hp =>
      have hok : ok a d k (f :: F') = true := hp
      exact ⟨f :: F', hm, List.cons_ne_nil f F', ok_true a d (f :: F') k hok⟩
  | none =>
    have hall := srch_none _ _ e
    have H1 : ∀ Y, Y ∈ pw (up 0 n) → Y ≠ [] → ∃ P, P ∈ gl a d k ∧ md 6 (P Y) ≠ 0 := by
      intro Y hY hne
      match Y, hY, hne with
      | [], _, hne => exact absurd rfl hne
      | y :: Y', hY, _ =>
        have hf : ok a d k (y :: Y') = false := hall (y :: Y') hY
        obtain ⟨j, hj, hz⟩ := ok_false a d (y :: Y') k hf
        exact ⟨_, gl_mem a d k j hj, hz⟩
    have hCD : ∀ P, P ∈ gl a d k → ∀ m, CD m (up 0 n) d P := by
      intro P hP m
      obtain ⟨j, _, eP⟩ := mem_gl a d k P hP
      rw [eP]; exact CD_gv0 m (up 0 n) (a j) d
    have H0 : ∀ P, P ∈ gl a d k → md 6 (P []) = 0 := by
      intro P hP
      obtain ⟨j, hj, eP⟩ := mem_gl a d k P hP
      rw [eP]; exact h0 j hj
    have hb := tb_and (gl a d k) d (up 0 n) hCD H0 H1
    rw [len_gl, len_up] at hb
    exact absurd (Nat.lt_of_lt_of_le hb hn) (Nat.lt_irrefl n)

/-- **The explicit 2^{O(dk)} form.** -/
theorem degd_tb_exp (k d n : Nat) (a : Nat → List Nat → Nat) (h0 : ∀ j, j < k → md 6 (gv0 (a j) [] d) = 0)
    (hn : k * (d + d) + 1 + 2 ^ (k * (d + d) + 1) * (k * d) ≤ n) :
    ∃ F, F ∈ pw (up 0 n) ∧ F ≠ [] ∧ ∀ j, j < k → md 6 (gv0 (a j) F d) = 0 := by
  have hl := LibAccTBMod6.need_le (k * d) (k * (d + d) + 1) 0
  rw [Nat.zero_add] at hl
  exact degd_tb k d n a h0 (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hl) hn)

end LibAccTBFail

#print axioms LibAccTBFail.ok_true
#print axioms LibAccTBFail.ok_false
#print axioms LibAccTBFail.srch_some
#print axioms LibAccTBFail.srch_none
#print axioms LibAccTBFail.len_gl
#print axioms LibAccTBFail.mem_gl
#print axioms LibAccTBFail.gl_mem
#print axioms LibAccTBFail.degd_tb
#print axioms LibAccTBFail.degd_tb_exp
