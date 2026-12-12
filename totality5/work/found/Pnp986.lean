/-
  T330 piece 986. found/Pnp986 -- Kannan's diagonal table for any table map (route (a)-3: the
  first table missed by all short descriptions and its quantifier form (Pnp775, Pnp780, Pnp917)
  use nothing about the map tabD from descriptions to tables except that it is a function; here
  they are stated for any map tf, so that a map computed on every string (the circuit value test
  of Pnp968 on every description) can replace tabD, which is [] on strings that are not
  descriptions and is not known to be computed).

  hardTabG tf n L: the first table of length 2^n not in the image of the strings of length at
  most L. hardTabG_spec, hit_iffG, hard_charG, missed_iffG, hard_q3G: the statements of
  Pnp775, Pnp780, Pnp917 for tf.
    * hardTabG, Q3G; hardTabG_spec, hit_iffG, hard_charG, missed_iffG, hard_q3G.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp780

namespace Found.Pnp986

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2 length_allBits)
open Found.Pnp17 (memL findMiss findMiss_none findMiss_some pigeon nodup_allBits mem_of_InL)
open Found.Pnp763 (allLe len_map' len_allLe mem_allLe InL_map)
open Found.Pnp775 (idxB)
open Found.Pnp780 (nthL nth_allBits idx_nth idx_inj findMiss_pos memL_map_inv allLe_len)

def hardTabG (tf : List Bool -> List Bool) (n L : Nat) : List Bool :=
  match findMiss ((allLe L).map (tf)) (allBits (pow2 n)) with
  | none => []
  | some p => p

theorem hardTabG_spec (tf : List Bool -> List Bool) (n L : Nat) (h : pow2 (L + 1) <= pow2 (pow2 n)) :
    (hardTabG tf n L).length = pow2 n /\ memL (hardTabG tf n L) ((allLe L).map (tf)) = false := by
  have hA : ((allLe L).map (tf)).length < pow2 (pow2 n) := by
    rw [len_map']
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (len_allLe L))) h
  unfold hardTabG
  cases hf : findMiss ((allLe L).map (tf)) (allBits (pow2 n)) with
  | none =>
    have hle := pigeon (allBits (pow2 n)) _ (nodup_allBits (pow2 n)) (findMiss_none _ _ hf)
    rw [length_allBits] at hle
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hA hle))
  | some p =>
    have r := findMiss_some _ p _ hf
    exact And.intro (allBits_len _ p r.1) r.2

/-- Being hit means some description of length at most L decodes to it. -/
theorem hit_iffG (tf : List Bool -> List Bool) (L : Nat) (q : List Bool) :
    memL q ((allLe L).map (tf)) = true <->
      Exists fun d : List Bool => d.length <= L /\ tf d = q :=
  Iff.intro
    (fun h => match memL_map_inv _ q _ h with | ⟨d, hd, hf⟩ => ⟨d, allLe_len d L hd, hf⟩)
    (fun h => match h with
      | ⟨d, hd, hf⟩ => by
        have hin := InL_map (tf) d _ (mem_allLe d L hd)
        rw [hf] at hin
        exact mem_of_InL q _ hin)

/-- The first missed table, by quantifiers. -/
theorem hard_charG (tf : List Bool -> List Bool) (m L : Nat) (h : pow2 (L + 1) <= pow2 (pow2 m)) (p : List Bool) :
    hardTabG tf m L = p <->
      (p.length = pow2 m /\ memL p ((allLe L).map (tf)) = false /\
        forall q : List Bool, q.length = pow2 m -> idxB q < idxB p ->
          memL q ((allLe L).map (tf)) = true) := by
  have sp := hardTabG_spec tf m L h
  -- the position of hardTabG
  have pos : forall q : List Bool, q.length = pow2 m -> idxB q < idxB (hardTabG tf m L) ->
      memL q ((allLe L).map (tf)) = true := by
    intro q hq hlt
    unfold hardTabG at hlt
    cases hf : findMiss ((allLe L).map (tf)) (allBits (pow2 m)) with
    | none =>
      rw [hf] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    | some p0 =>
      rw [hf] at hlt
      obtain ⟨i, hi, hb⟩ := findMiss_pos _ _ p0 hf
      have ei : idxB p0 = i := idx_nth (pow2 m) i p0 hi
      have nq : nthL (allBits (pow2 m)) (idxB q) = some q := by
        have t := nth_allBits q
        rw [hq] at t
        exact t
      exact hb (idxB q) q (by rw [<- ei]; exact hlt) nq
  refine Iff.intro (fun e => ?_) (fun hp => ?_)
  · rw [<- e]
    exact ⟨sp.1, sp.2, pos⟩
  · obtain ⟨hl, hm, hb⟩ := hp
    cases Nat.lt_or_ge (idxB p) (idxB (hardTabG tf m L)) with
    | inl hlt =>
      rw [pos p hl hlt] at hm
      exact Bool.noConfusion hm
    | inr hge =>
      cases Nat.lt_or_ge (idxB (hardTabG tf m L)) (idxB p) with
      | inl hlt =>
        have t := hb (hardTabG tf m L) sp.1 hlt
        rw [sp.2] at t
        exact Bool.noConfusion t
      | inr hge2 =>
        exact idx_inj _ _ (sp.1.trans hl.symm) (Nat.le_antisymm hge hge2)

/-- The inner condition for the table p, the probes q and d', and the witness d. -/
def Q3G (tf : List Bool -> List Bool) (m L : Nat) (p q d' d : List Bool) : Prop :=
  p.length = pow2 m /\ (d'.length <= L -> tf d' = p -> False) /\
    (q.length = pow2 m -> idxB q < idxB p -> d.length <= L /\ tf d = q)

theorem missed_iffG (tf : List Bool -> List Bool) (L : Nat) (p : List Bool) :
    memL p ((allLe L).map (tf)) = false <->
      forall d' : List Bool, d'.length <= L -> tf d' = p -> False := by
  constructor
  · intro h d' hl he
    have := (hit_iffG tf L p).2 ⟨d', hl, he⟩
    rw [h] at this; cases this
  · intro h
    cases e : memL p ((allLe L).map (tf)) with
    | false => rfl
    | true =>
      obtain ⟨d, hd, hf⟩ := (hit_iffG tf L p).1 e
      exact False.elim (h d hd hf)

theorem hard_q3G (tf : List Bool -> List Bool) (m L : Nat) (h : pow2 (L + 1) <= pow2 (pow2 m)) (p : List Bool) :
    hardTabG tf m L = p <-> forall q d' : List Bool, Exists fun d : List Bool => Q3G tf m L p q d' d := by
  refine (hard_charG tf m L h p).trans ⟨fun hh => ?_, fun hh => ?_⟩
  · intro q d'
    obtain ⟨h1, h2, h3⟩ := hh
    cases Nat.decEq q.length (pow2 m) with
    | isFalse ne =>
      exact ⟨[], h1, (missed_iffG tf L p).1 h2 d', fun hq => absurd hq ne⟩
    | isTrue eq =>
      cases Nat.decLt (idxB q) (idxB p) with
      | isFalse nlt => exact ⟨[], h1, (missed_iffG tf L p).1 h2 d', fun _ hl => absurd hl nlt⟩
      | isTrue lt =>
        obtain ⟨d, hd, hf⟩ := (hit_iffG tf L q).1 (h3 q eq lt)
        exact ⟨d, h1, (missed_iffG tf L p).1 h2 d', fun _ _ => ⟨hd, hf⟩⟩
  · obtain ⟨d0, h1, _, _⟩ := hh [] []
    refine ⟨h1, (missed_iffG tf L p).2 (fun d' hl he => ?_), fun q hq lt => ?_⟩
    · obtain ⟨_, _, h2, _⟩ := hh [] d'
      exact h2 hl he
    · obtain ⟨d, _, _, h3⟩ := hh q []
      obtain ⟨hd, hf⟩ := h3 hq lt
      exact (hit_iffG tf L q).2 ⟨d, hd, hf⟩

end Found.Pnp986

#print axioms Found.Pnp986.hardTabG_spec
#print axioms Found.Pnp986.hit_iffG
#print axioms Found.Pnp986.hard_charG
#print axioms Found.Pnp986.missed_iffG
#print axioms Found.Pnp986.hard_q3G
