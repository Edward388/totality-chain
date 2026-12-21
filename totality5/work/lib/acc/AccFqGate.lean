/-
  lib/acc/AccFqGate.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): the bad short seeds of
  one gate. A layer's seed is a t-tuple τ of field pairs and its coefficient vectors vecsT N τ have the layer length
  N; a gate with fan-in c ≤ N only reads the first c coordinates (dot_prefix). Its bad indicator gateBad (AccGatePolL)
  is then 0 for pass and MOD gates, and for OR and AND gates a failed OR test on a 0/1 vector with some entry true
  (the inputs, or the negated inputs of an AND), so AccFqOr gives at most F^t bad tuples with
  F + |els| ≤ c · |els| + |els| · p^e (gate_short_bad).
    dot_prefix, anyR_prefix     only the first |b| coordinates matter
    mem_of_anyT                 anyT b = true  ⇒  true ∈ b
    or_part                     Σ_τ ib (anyT b && ¬anyR p b (vecsT N τ)) ≤ F^t
    gate_short_bad              the per-gate bound for every gate kind
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnionL
import lib.acc.AccGateRare

namespace LibAccFqGate
open DetChain LibRing LibPoly LibDist LibAccSmallBias LibAccFqVec LibAccFqFail LibAccFqRounds LibAccFqOr LibAccOrRS
  LibAccMultilin LibAccFermatInd LibAccRSCount LibAccSeedMatch LibAccGatePolL LibAccLayerC LibAccGateI LibAccRSFail
  LibAccAndRS LibAccGateRare

variable {R : Type} [DecidableEq R] (K : CRing R) (k E : Nat)

theorem dot_prefix (x y : R) : ∀ (bs : List Bool) (i m : Nat),
    dotB bs (vecA K k E x y i (bs.length + m)) = dotB bs (vecA K k E x y i bs.length)
  | [], _, _ => rfl
  | b :: bs, i, m => by
    rw [show (b :: bs).length + m = (bs.length + m) + 1 by show bs.length + 1 + m = _; lib_nat]
    show cond b (coef K k E x y i) 0 + dotB bs (vecA K k E x y (i + 1) (bs.length + m)) =
      cond b (coef K k E x y i) 0 + dotB bs (vecA K k E x y (i + 1) bs.length)
    rw [dot_prefix x y bs (i + 1) m]

theorem anyR_prefix (bs : List Bool) (m : Nat) : ∀ τ : List (R × R),
    anyR (k + 1) bs (vecsT K k E (bs.length + m) τ) = anyR (k + 1) bs (vecsT K k E bs.length τ)
  | [] => rfl
  | pr :: τ => by
    show (modB (k + 1) (dotB bs (vecA K k E pr.1 pr.2 0 (bs.length + m))) || anyR (k + 1) bs (vecsT K k E (bs.length + m) τ)) =
      (modB (k + 1) (dotB bs (vecA K k E pr.1 pr.2 0 bs.length)) || anyR (k + 1) bs (vecsT K k E bs.length τ))
    rw [dot_prefix K k E pr.1 pr.2 bs 0 m, anyR_prefix bs m τ]

theorem mem_of_anyT : ∀ bs : List Bool, anyT bs = true → true ∈ bs
  | [], h => Bool.noConfusion h
  | b :: bs, h => by
    cases b with
    | true => exact List.Mem.head _
    | false => exact List.Mem.tail _ (mem_of_anyT bs h)

theorem ib_bv (b : Bool) : ib b = bv b := by cases b <;> rfl

theorem sumS_zero' {A : Type} : ∀ l : List A, sumS (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by show 0 + sumS (fun _ => 0) l = 0; rw [sumS_zero' l]

omit [DecidableEq R] in
theorem zero_case (e : Nat) (els : List R) (t c : Nat) :
    ∃ F, sumS (fun (_ : List (R × R)) => 0) (tupL (prodL els els) t) ≤ F ^ t ∧
      F + els.length ≤ c * els.length + els.length * (k + 1) ^ e :=
  ⟨0, by rw [sumS_zero']; exact Nat.zero_le _, by
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.le_trans (Nat.mul_le_mul_left _ (LibAccUnionL.pow_pos' (Nat.zero_lt_succ k) e)) (Nat.le_add_left _ _))⟩

section
variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hp hc hK h10 in
/-- **One OR test, any layer length.** -/
theorem or_part (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (bs : List Bool) (m : Nat) (els : List R) (hd : Dist els) (t : Nat) :
    ∃ F, sumS (fun τ => ib (anyT bs && !anyR (k + 1) bs (vecsT K k (e + 1) (bs.length + m) τ))) (tupL (prodL els els) t) ≤ F ^ t ∧
      F + els.length ≤ bs.length * els.length + els.length * (k + 1) ^ e := by
  cases ha : anyT bs with
  | false =>
    refine ⟨0, ?_, ?_⟩
    · rw [sumS_congr (fun τ => show ib (false && _) = 0 from rfl)]
      rw [sumS_zero]; exact Nat.zero_le _
    · rw [Nat.zero_add]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.le_trans (Nat.mul_le_mul_left _ (LibAccUnionL.pow_pos' (Nat.zero_lt_succ k) e)) (Nat.le_add_left _ _))
  | true =>
    match or_short_bad K k hp hc hK h10 k' hk e hF bs (mem_of_anyT bs ha) els hd t with
    | ⟨F, h1, h2⟩ => refine ⟨F, ?_, h2⟩
                     rw [← h1]
                     exact Nat.le_of_eq (sumS_congr (fun τ => by
                       show ib (true && !anyR (k + 1) bs (vecsT K k (e + 1) (bs.length + m) τ)) = _
                       rw [anyR_prefix K k (e + 1) bs m τ, ib_bv]; rfl) _)
where
  sumS_zero {A : Type} : ∀ l : List A, sumS (fun _ => 0) l = 0
    | [] => rfl
    | _ :: l => by show 0 + sumS (fun _ => 0) l = 0; rw [sumS_zero l]

include hp hc hK h10 in
/-- **Bad short seeds of one gate.** -/
theorem gate_short_bad (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (g : LG) (vals : List Bool) (m N : Nat) (hN : g.2.length + m = N) (els : List R) (hd : Dist els) (t : Nat) :
    ∃ F, sumS (fun τ => gateBad k g vals (vecsT K k (e + 1) N τ)) (tupL (prodL els els) t) ≤ F ^ t ∧
      F + els.length ≤ g.2.length * els.length + els.length * (k + 1) ^ e := by
  obtain ⟨kd, ws⟩ := g
  have hl : ∀ b : Nat → Bool, (lB b (rangeFrom 0 ws.length)).length = ws.length := fun b => by
    rw [len_lB, len_rangeFrom]
  cases kd with
  | andK =>
    have h := or_part K k hp hc hK h10 k' hk e hF (lB (nb (nthB (wvals vals ws))) (rangeFrom 0 ws.length)) m els hd t
    rw [hl] at h
    show ∃ F, sumS (fun τ => ib (!andT (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) &&
      !anyR (k + 1) (lB (nb (nthB (wvals vals ws))) (rangeFrom 0 ws.length)) (vecsT K k (e + 1) N τ))) _ ≤ F ^ t ∧ _
    rw [← anyT_nb, ← hN]
    exact h
  | orK =>
    have h := or_part K k hp hc hK h10 k' hk e hF (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) m els hd t
    rw [hl] at h
    show ∃ F, sumS (fun τ => ib (anyT (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) &&
      !anyR (k + 1) (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) (vecsT K k (e + 1) N τ))) _ ≤ F ^ t ∧ _
    rw [← hN]
    exact h
  | passK => exact zero_case k e els t _
  | modK _ _ => exact zero_case k e els t _

end

end LibAccFqGate

#print axioms LibAccFqGate.dot_prefix
#print axioms LibAccFqGate.anyR_prefix
#print axioms LibAccFqGate.mem_of_anyT
#print axioms LibAccFqGate.ib_bv
#print axioms LibAccFqGate.or_part
#print axioms LibAccFqGate.sumS_zero'
#print axioms LibAccFqGate.zero_case
#print axioms LibAccFqGate.gate_short_bad
