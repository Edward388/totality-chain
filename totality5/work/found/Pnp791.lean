/-
  T330 piece 791. found/Pnp791 -- Kannan's language in Sigma_3 form (route (a)-3: Pnp777 and
  Pnp780 joined).

  When the count allows (pow2 (Lf n + 1) <= pow2 (pow2 (m n)), n = |x|), KanS m Lf x is true iff
  there is a table p of length pow2 (m n) such that no description of length at most Lf n decodes
  to p, every table q of that length with a smaller index is decoded from some description of
  length at most Lf n, and p has a 1 at the position of the first m n bits of x (kanS_sigma3).
  Quantifiers: exists p, forall d, forall q, exists d' — the third level, with every string of
  polynomial length when m n is about c log n and Lf n is polynomial.
    * memL_false_iff, kanS_sigma3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp777
import found.Pnp780

namespace Found.Pnp791

open Found.Pnp9 (pow2)
open Found.Pnp17 (memL)
open Found.Pnp679 (rdW)
open Found.Pnp760 (tabD)
open Found.Pnp763 (allLe)
open Found.Pnp775 (idxB tkL hardTab)
open Found.Pnp777 (KanS)
open Found.Pnp780 (hit_iff hard_char)

theorem memL_false_iff (m L : Nat) (p : List Bool) :
    memL p ((allLe L).map (tabD (fun _ => m) [])) = false <->
      forall d : List Bool, d.length <= L -> Not (tabD (fun _ => m) [] d = p) := by
  refine Iff.intro (fun h d hd he => ?_) (fun h => ?_)
  · rw [(hit_iff m L p).2 ⟨d, hd, he⟩] at h
    exact Bool.noConfusion h
  · cases e : memL p ((allLe L).map (tabD (fun _ => m) [])) with
    | false => rfl
    | true =>
      obtain ⟨d, hd, he⟩ := (hit_iff m L p).1 e
      exact absurd he (h d hd)

theorem kanS_sigma3 (m Lf : Nat -> Nat) (x : List Bool)
    (h : pow2 (Lf x.length + 1) <= pow2 (pow2 (m x.length))) :
    KanS m Lf x = true <-> Exists fun p : List Bool =>
      p.length = pow2 (m x.length) /\
      (forall d : List Bool, d.length <= Lf x.length -> Not (tabD (fun _ => m x.length) [] d = p)) /\
      (forall q : List Bool, q.length = pow2 (m x.length) -> idxB q < idxB p ->
        Exists fun d : List Bool => d.length <= Lf x.length /\ tabD (fun _ => m x.length) [] d = q) /\
      rdW p (idxB (tkL (m x.length) x)) = true := by
  refine Iff.intro (fun hk => ?_) (fun hp => ?_)
  · have c := (hard_char (m x.length) (Lf x.length) h (hardTab (m x.length) (Lf x.length))).1 rfl
    exact ⟨_, c.1, (memL_false_iff _ _ _).1 c.2.1, fun q hq hl => (hit_iff _ _ q).1 (c.2.2 q hq hl), hk⟩
  · obtain ⟨p, hl, hn, hb, hr⟩ := hp
    have e : hardTab (m x.length) (Lf x.length) = p :=
      (hard_char (m x.length) (Lf x.length) h p).2
        ⟨hl, (memL_false_iff _ _ _).2 hn, fun q hq hlt => (hit_iff _ _ q).2 (hb q hq hlt)⟩
    show rdW (hardTab (m x.length) (Lf x.length)) (idxB (tkL (m x.length) x)) = true
    rw [e]
    exact hr

end Found.Pnp791

#print axioms Found.Pnp791.memL_false_iff
#print axioms Found.Pnp791.kanS_sigma3
