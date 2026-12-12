/-
  T330 piece 917. found/Pnp917 -- Kannan's language with three quantifiers (route (a)-3: toward
  placing KanS of Pnp777 in the third level SigK 3 of Pnp914; the membership in the decoded list
  becomes a search over descriptions of length at most L).

  A table p is missed iff no description d' of length at most L decodes to p (missed_iff, from
  Pnp780.hit_iff). Under the count condition, hardTab m L = p iff for every table q and every
  description d' there is a description d such that Q3 holds: p has length pow2 m, d' does not
  decode to p (when short), and q, when shorter in index, is decoded by d (hard_q3). So KanS x is
  true iff some p satisfies that and has a true bit at the position of the first m |x| bits of x
  (kan_q3).
    * Q3; missed_iff, hard_q3, kan_q3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp780
import found.Pnp777

namespace Found.Pnp917

open Found.Pnp9 (pow2)
open Found.Pnp17 (memL)
open Found.Pnp679 (rdW)
open Found.Pnp760 (tabD)
open Found.Pnp763 (allLe)
open Found.Pnp775 (idxB hardTab tkL)
open Found.Pnp777 (KanS)
open Found.Pnp780 (hit_iff hard_char)

/-- The inner condition for the table p, the probes q and d', and the witness d. -/
def Q3 (m L : Nat) (p q d' d : List Bool) : Prop :=
  p.length = pow2 m /\ (d'.length <= L -> tabD (fun _ => m) [] d' = p -> False) /\
    (q.length = pow2 m -> idxB q < idxB p -> d.length <= L /\ tabD (fun _ => m) [] d = q)

theorem missed_iff (m L : Nat) (p : List Bool) :
    memL p ((allLe L).map (tabD (fun _ => m) [])) = false <->
      forall d' : List Bool, d'.length <= L -> tabD (fun _ => m) [] d' = p -> False := by
  constructor
  · intro h d' hl he
    have := (hit_iff m L p).2 ⟨d', hl, he⟩
    rw [h] at this; cases this
  · intro h
    cases e : memL p ((allLe L).map (tabD (fun _ => m) [])) with
    | false => rfl
    | true =>
      obtain ⟨d, hd, hf⟩ := (hit_iff m L p).1 e
      exact False.elim (h d hd hf)

theorem hard_q3 (m L : Nat) (h : pow2 (L + 1) <= pow2 (pow2 m)) (p : List Bool) :
    hardTab m L = p <-> forall q d' : List Bool, Exists fun d : List Bool => Q3 m L p q d' d := by
  refine (hard_char m L h p).trans ⟨fun hh => ?_, fun hh => ?_⟩
  · intro q d'
    obtain ⟨h1, h2, h3⟩ := hh
    cases Nat.decEq q.length (pow2 m) with
    | isFalse ne =>
      exact ⟨[], h1, (missed_iff m L p).1 h2 d', fun hq => absurd hq ne⟩
    | isTrue eq =>
      cases Nat.decLt (idxB q) (idxB p) with
      | isFalse nlt => exact ⟨[], h1, (missed_iff m L p).1 h2 d', fun _ hl => absurd hl nlt⟩
      | isTrue lt =>
        obtain ⟨d, hd, hf⟩ := (hit_iff m L q).1 (h3 q eq lt)
        exact ⟨d, h1, (missed_iff m L p).1 h2 d', fun _ _ => ⟨hd, hf⟩⟩
  · obtain ⟨d0, h1, _, _⟩ := hh [] []
    refine ⟨h1, (missed_iff m L p).2 (fun d' hl he => ?_), fun q hq lt => ?_⟩
    · obtain ⟨_, _, h2, _⟩ := hh [] d'
      exact h2 hl he
    · obtain ⟨d, _, _, h3⟩ := hh q []
      obtain ⟨hd, hf⟩ := h3 hq lt
      exact (hit_iff m L q).2 ⟨d, hd, hf⟩

theorem kan_q3 (m Lf : Nat -> Nat) (x : List Bool)
    (h : pow2 (Lf x.length + 1) <= pow2 (pow2 (m x.length))) :
    KanS m Lf x = true <-> Exists fun p : List Bool => (forall q d' : List Bool, Exists fun d : List Bool =>
      Q3 (m x.length) (Lf x.length) p q d' d) /\ rdW p (idxB (tkL (m x.length) x)) = true := by
  constructor
  · intro hk
    exact ⟨hardTab (m x.length) (Lf x.length), (hard_q3 _ _ h _).1 rfl, hk⟩
  · intro hh
    obtain ⟨p, hq, hr⟩ := hh
    have e := (hard_q3 _ _ h p).2 hq
    show rdW (hardTab (m x.length) (Lf x.length)) (idxB (tkL (m x.length) x)) = true
    rw [e]; exact hr

end Found.Pnp917

#print axioms Found.Pnp917.missed_iff
#print axioms Found.Pnp917.hard_q3
#print axioms Found.Pnp917.kan_q3
