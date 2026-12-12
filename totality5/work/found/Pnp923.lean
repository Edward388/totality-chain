/-
  T330 piece 923. found/Pnp923 -- Kannan's language with bounded quantifiers (route (a)-3: for the
  third level SigK 3 every quantifier must range over strings of polynomial length; the probes q
  and d' longer than the bound make Q3 trivially true, so bounding them changes nothing).

  For B at least pow2 m and at least L: "for every q and d' there is d with Q3" holds iff it holds
  for q and d' of length at most B with d of length at most B (q3_bounded). So KanS x is true iff
  some p of length at most B passes the bounded test and has a true bit at the position of x
  (kan_bounded).
    * q3_bounded, kan_bounded.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp920

namespace Found.Pnp923

open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Pnp760 (tabD)
open Found.Pnp775 (idxB tkL)
open Found.Pnp777 (KanS)
open Found.Pnp917 (Q3 kan_q3)

theorem q3_bounded (m L B : Nat) (hB1 : pow2 m <= B) (hB2 : L <= B) (p : List Bool) :
    (forall q d' : List Bool, Exists fun d : List Bool => Q3 m L p q d' d) <->
      (forall q d' : List Bool, q.length <= B -> d'.length <= B ->
        Exists fun d : List Bool => d.length <= B /\ Q3 m L p q d' d) := by
  constructor
  · intro h q d' _ _
    obtain ⟨d, h1, h2, h3⟩ := h q d'
    cases Nat.decEq q.length (pow2 m) with
    | isFalse ne => exact ⟨[], Nat.zero_le B, h1, h2, fun hq => absurd hq ne⟩
    | isTrue eq =>
      cases Nat.decLt (idxB q) (idxB p) with
      | isFalse nlt => exact ⟨[], Nat.zero_le B, h1, h2, fun _ hl => absurd hl nlt⟩
      | isTrue lt =>
        obtain ⟨hd, hf⟩ := h3 eq lt
        exact ⟨d, Nat.le_trans hd hB2, h1, h2, fun _ _ => ⟨hd, hf⟩⟩
  · intro h q d'
    obtain ⟨_, _, h1, _, _⟩ := h [] [] (Nat.zero_le B) (Nat.zero_le B)
    have hd' : d'.length <= L -> tabD (fun _ => m) [] d' = p -> False := fun hl he => by
      obtain ⟨_, _, _, h2, _⟩ := h [] d' (Nat.zero_le B) (Nat.le_trans hl hB2)
      exact h2 hl he
    cases Nat.decEq q.length (pow2 m) with
    | isFalse ne => exact ⟨[], h1, hd', fun hq => absurd hq ne⟩
    | isTrue eq =>
      obtain ⟨d, _, _, _, h3⟩ := h q [] (by rw [eq]; exact hB1) (Nat.zero_le B)
      exact ⟨d, h1, hd', h3⟩

theorem kan_bounded (m Lf : Nat -> Nat) (x : List Bool) (B : Nat)
    (h : pow2 (Lf x.length + 1) <= pow2 (pow2 (m x.length))) (hB1 : pow2 (m x.length) <= B) (hB2 : Lf x.length <= B) :
    KanS m Lf x = true <-> Exists fun p : List Bool => p.length <= B /\
      (forall q d' : List Bool, q.length <= B -> d'.length <= B ->
        Exists fun d : List Bool => d.length <= B /\ Q3 (m x.length) (Lf x.length) p q d' d) /\
      rdW p (idxB (tkL (m x.length) x)) = true := by
  refine (kan_q3 m Lf x h).trans ⟨fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨p, hq, hr⟩ := hh
    obtain ⟨_, h1, _, _⟩ := hq [] []
    exact ⟨p, by rw [h1]; exact hB1, (q3_bounded _ _ B hB1 hB2 p).1 hq, hr⟩
  · obtain ⟨p, _, hq, hr⟩ := hh
    exact ⟨p, (q3_bounded _ _ B hB1 hB2 p).2 hq, hr⟩

end Found.Pnp923

#print axioms Found.Pnp923.q3_bounded
#print axioms Found.Pnp923.kan_bounded
