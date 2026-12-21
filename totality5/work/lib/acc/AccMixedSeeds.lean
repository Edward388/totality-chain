/-
  lib/acc/AccMixedSeeds.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m): seed lists for all
  primes at once. For a list qs of primes and e, B, t there is one function F from primes to seed lists such that for
  every q in qs, F q is the coefficient-vector list of the field GF((q+1)^(e+1)) (from AccClosedField.ff_any):
  its tuples are in range (TupB (q+1) B t), it has ((q+1)^(e+1))^(2t) entries, and every layer of prime q with fan-ins
  at most B has at most |gs| · Fw^t bad tuples, Fw = B N + N (q+1)^e, N = (q+1)^(e+1) (mixed_seeds). Every layer
  prime kAt R ps kd l is in kd :: qsUp ps R (kAt_mem).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedOut

namespace LibAccMixedSeeds
open DetChain LibRing LibPoly LibDist LibMod LibZp LibAccSmallBias LibAccFqRounds LibAccFqOr LibAccFqGate LibAccUnion
  LibAccGatePolL LibAccLayerC LibAccTopMajC LibAccUnionL LibAccFqLayer LibAccFqShape LibAccShortSize LibAccGoodSeed
  LibAccProdBad LibAccMixedMaj LibAccSumFold LibAccMixedField LibAccClosedField LibAccClosedArith LibAccFqData
  LibKumTower LibAccSymClosedP LibAccToLCGL LibAccPrimeList

/-- membership by own recursion. -/
def MemN (q : Nat) : List Nat → Prop
  | [] => False
  | a :: l => q = a ∨ MemN q l

/-- the listed primes nthD ps i, i < R. -/
def qsUp (ps : List Nat) : Nat → List Nat
  | 0 => []
  | i + 1 => nthD ps i :: qsUp ps i

theorem mem_qsUp (ps : List Nat) : ∀ R i, i < R → MemN (nthD ps i) (qsUp ps R)
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | r + 1, i, h =>
    match Nat.lt_or_ge i r with
    | .inl h' => Or.inr (mem_qsUp ps r i h')
    | .inr h' => Or.inl (congrArg (nthD ps) (Nat.le_antisymm (Nat.le_of_lt_succ h) h'))

theorem kAt_mem (R : Nat) (ps : List Nat) (kd : Nat) : ∀ l, MemN (kAt R ps kd l) (kd :: qsUp ps R)
  | 0 => Or.inl rfl
  | l + 1 => by
    show MemN (match Nat.blt (md (R + 1) l) R with | true => nthD ps (md (R + 1) l) | false => kd) _
    cases h : Nat.blt (md (R + 1) l) R with
    | true => exact Or.inr (mem_qsUp ps R _ (Nat.le_of_ble_eq_true h))
    | false => exact Or.inl rfl

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem eq_of_beq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg (· + 1) (eq_of_beq a b h)

/-- every member is a prime k + 1 with k ≥ 1. -/
def AllPr : List Nat → Prop
  | [] => True
  | q :: qs => (1 ≤ q ∧ Prime1 q) ∧ AllPr qs

/-- the properties of the seed list of prime q. -/
def SeedOK (e B t : Nat) (V : List (List (List Nat))) (q : Nat) : Prop :=
  AllP (TupB (q + 1) B t) V ∧ cntL V = ((q + 1) ^ (e + 1) * (q + 1) ^ (e + 1)) ^ t ∧
    ∀ (vals : List Bool) (gs : List LG), (∀ g, g ∈ gs → g.2.length ≤ B) →
      sumS (fun τ => anyI (gbadL q vals gs) τ) V ≤
        gs.length * (B * (q + 1) ^ (e + 1) + (q + 1) ^ (e + 1) * (q + 1) ^ e) ^ t

/-- **One field per prime.** -/
theorem seed_one (q e B t : Nat) (hq : 1 ≤ q ∧ Prime1 q) : ∃ V, SeedOK e B t V q := by
  obtain ⟨T, G, hp1, hsz⟩ := ff_any q hq.1 hq.2 (e + 1) (Nat.le_add_left 1 e)
  letI : DecidableEq T := G.dec
  have hc : castN G.K (q + 1) = G.K.zero := by rw [← hp1]; exact G.hch
  have hF : ∀ a : T, pw G.K a ((q + 1) ^ (e + 1)) = a := by
    have h := fq_hF G e (by rw [hp1]; exact hsz)
    rw [hp1] at h; exact h
  have hlen : G.els.length = (q + 1) ^ (e + 1) := by rw [fq_len]; exact hsz
  obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 :=
    match Nat.le.dest hq.1 with
    | ⟨q', h⟩ => ⟨q', (h.symm.trans (Nat.add_comm 1 q'))⟩
  refine ⟨mapL (vecsT G.K q (e + 1) B) (tupL (prodL G.els G.els) t), field_tupB G.K q hq.2 hc G.nozd G.one_ne e hF B t G.els,
    ?_, fun vals gs hg => ?_⟩
  · rw [field_cnt, len_tup, cnt_prodL, hlen]
  · have h := field_bad G.K q hq.2 hc G.nozd G.one_ne q' hq' e hF vals B B (B * G.els.length + G.els.length * (q + 1) ^ e)
      (Nat.le_refl B) G.els G.dist t (Nat.le_add_right _ _) gs hg
    rw [hlen] at h; exact h

/-- **Seed lists for all primes of a list.** -/
theorem mixed_seeds (e B t : Nat) : ∀ qs : List Nat, AllPr qs →
    ∃ F : Nat → List (List (List Nat)), ∀ q, MemN q qs → SeedOK e B t (F q) q
  | [], _ => ⟨fun _ => [], fun _ h => nomatch h⟩
  | q :: qs, ⟨hq, hr⟩ => by
    obtain ⟨F', hF'⟩ := mixed_seeds e B t qs hr
    obtain ⟨V, hV⟩ := seed_one q e B t hq
    refine ⟨fun k => match Nat.beq k q with | true => V | false => F' k, fun q' hm => ?_⟩
    cases hb : Nat.beq q' q with
    | true =>
      have e' := eq_of_beq q' q hb
      show SeedOK e B t (match Nat.beq q' q with | true => V | false => F' q') q'
      rw [hb, e']; exact hV
    | false =>
      show SeedOK e B t (match Nat.beq q' q with | true => V | false => F' q') q'
      rw [hb]
      cases hm with
      | inl h => rw [h, beq_self] at hb; exact nomatch hb
      | inr h => exact hF' q' h

end LibAccMixedSeeds

#print axioms LibAccMixedSeeds.mem_qsUp
#print axioms LibAccMixedSeeds.kAt_mem
#print axioms LibAccMixedSeeds.beq_self
#print axioms LibAccMixedSeeds.eq_of_beq
#print axioms LibAccMixedSeeds.seed_one
#print axioms LibAccMixedSeeds.mixed_seeds
