/-
  ym/PlaqPath — T45, G17d-2a: plaquette-level paths. For a plaquette list Pn and its incidence vectors P = Pn.map (vec LL):
    idx_of_mem    memL q Pn ⇒ ∃ j < #Pn, nthL P j = vec LL q
    ball_plaq     the start plaquette's index is in ball r, every plaquette of a touching path q₁ … q_m lies in Pn
                  ⇒ the end plaquette's index is in ball (r + m)
  Lean 4 core only, no axioms.
-/
import ym.BallStep
import ym.TouchLink

namespace PlaqPath

open YMChain Closure Factor Seeds Reach ZdLinks ZdDegree BallStep

theorem idx_of_mem (LL : List Lk) : ∀ (Pn : List Pq) (q : Pq), memL q Pn →
    ∃ j, j < Pn.length ∧ nthL (Pn.map (vec LL)) j = vec LL q
  | [], _, h => False.elim h
  | p :: Pn, q, h => by
    cases h with
    | inl e => exact ⟨0, Nat.succ_pos _, by rw [e]; rfl⟩
    | inr h' =>
      obtain ⟨j, hj, e⟩ := idx_of_mem LL Pn q h'
      exact ⟨j + 1, Nat.succ_lt_succ hj, e⟩

theorem len_map' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (List.map f l).length + 1 = l.length + 1; rw [len_map' f l]

/-- touching path of plaquettes from p: consecutive plaquettes touch, all lie in Pn -/
def pathP (LL : List Lk) (Pn : List Pq) : Pq → List Pq → Prop
  | _, [] => True
  | p, q :: qs => memL q Pn ∧ touch (vec LL q) (vec LL p) = true ∧ pathP LL Pn q qs

def lastP : Pq → List Pq → Pq
  | p, [] => p
  | _, q :: qs => lastP q qs

theorem ball_plaq (σ : List Nat → Bool) (LL : List Lk) (Pn : List Pq) :
    ∀ (qs : List Pq) (p : Pq) (j r : Nat), j < Pn.length → nthL (Pn.map (vec LL)) j = vec LL p →
      nthB (ball σ (Pn.map (vec LL)) r) j = true → pathP LL Pn p qs →
      ∃ i, i < Pn.length ∧ nthL (Pn.map (vec LL)) i = vec LL (lastP p qs) ∧
        nthB (ball σ (Pn.map (vec LL)) (r + qs.length)) i = true
  | [], _, j, _, hj, e, h, _ => ⟨j, hj, e, h⟩
  | q :: qs, p, j, r, hj, e, h, hp => by
    obtain ⟨k, hk, ek⟩ := idx_of_mem LL Pn q hp.1
    have hlen : (Pn.map (vec LL)).length = Pn.length := len_map' _ Pn
    have st := ball_step σ (Pn.map (vec LL)) r k j (by rw [hlen]; exact hk) (by rw [hlen]; exact hj) h
      (by rw [ek, e]; exact hp.2.1)
    obtain ⟨i, hi, ei, hb⟩ := ball_plaq σ LL Pn qs q k (r + 1) hk ek st hp.2.2
    refine ⟨i, hi, ei, ?_⟩
    show nthB (ball σ (Pn.map (vec LL)) (r + (qs.length + 1))) i = true
    rw [show r + (qs.length + 1) = r + 1 + qs.length from (Nat.succ_add r qs.length).symm]
    exact hb

end PlaqPath

#print axioms PlaqPath.idx_of_mem
#print axioms PlaqPath.ball_plaq
