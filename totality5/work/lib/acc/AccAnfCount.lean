/-
  lib/acc/AccAnfCount.lean — T46 shared library (round 1445): counting distinct monomials inside a gate list. If the
  vectors of a list L are pairwise distinct and all occur in G then L is no longer than G (sub_len). With
  AccAnfGates.mono_in_gates: a MOD_2 gate over monotone AND gates computing a function whose normal form has the
  pairwise distinct monomials L (all with coefficient 1) has at least L.length AND gates (gates_ge_monos).
    rmL, len_rm, mem_rm   removing the first copy of s from G
    Dist, sub_len         pairwise distinct sublists are no longer than the list containing them
    gates_ge_monos        gate count >= number of monomials of the normal form
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfGates

namespace LibAccAnfCount
open LibAccAnf LibAccAnfGates

theorem beqL_refl : ∀ s : List Bool, beqL s s = true
  | [] => rfl
  | true :: s => by show (true && beqL s s) = true; rw [beqL_refl s]; rfl
  | false :: s => by show (true && beqL s s) = true; rw [beqL_refl s]; rfl

/-- remove the first copy of s. -/
def rmL (s : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | g :: G => match beqL g s with
    | true => G
    | false => g :: rmL s G

theorem len_rm (s : List Bool) : ∀ G : List (List Bool), s ∈ G → (rmL s G).length + 1 = G.length
  | [], h => absurd h List.not_mem_nil
  | g :: G, h => by
    cases e : beqL g s with
    | true => show (match beqL g s with | true => G | false => g :: rmL s G).length + 1 = G.length + 1; rw [e]
    | false =>
      show (match beqL g s with | true => G | false => g :: rmL s G).length + 1 = G.length + 1
      rw [e]
      cases h with
      | head => rw [beqL_refl] at e; exact Bool.noConfusion e
      | tail _ h' => show (rmL s G).length + 1 + 1 = G.length + 1; rw [len_rm s G h']

theorem mem_rm (s t : List Bool) (hts : beqL t s = false) : ∀ G : List (List Bool), t ∈ G → t ∈ rmL s G
  | [], h => absurd h List.not_mem_nil
  | g :: G, h => by
    show t ∈ (match beqL g s with | true => G | false => g :: rmL s G)
    cases h with
    | head =>
      rw [hts]
      exact List.Mem.head _
    | tail _ h' =>
      cases beqL g s with
      | true => exact h'
      | false => exact List.Mem.tail g (mem_rm s t hts G h')

/-- pairwise distinct (each element differs from all later ones). -/
inductive Dist : List (List Bool) → Prop
  | nil : Dist []
  | cons {s : List Bool} {L : List (List Bool)} : (∀ t, t ∈ L → beqL t s = false) → Dist L → Dist (s :: L)

theorem sub_len : ∀ (L G : List (List Bool)), Dist L → (∀ s, s ∈ L → s ∈ G) → L.length ≤ G.length
  | [], _, _, _ => Nat.zero_le _
  | s :: L, G, hD, hs => by
    cases hD with
    | cons hne hL =>
      have hsG := hs s (List.Mem.head L)
      have ih := sub_len L (rmL s G) hL (fun t ht => mem_rm s t (hne t ht) G (hs t (List.Mem.tail s ht)))
      rw [← len_rm s G hsG]
      exact Nat.succ_le_succ ih

/-- **gate count >= number of monomials.** -/
theorem gates_ge_monos (n : Nat) (G : List (List Bool)) (hG : ∀ g, g ∈ G → g.length = n) (c : List Bool → Bool)
    (hc : ∀ x : List Bool, x.length = n → fG x G = ev c x) (L : List (List Bool)) (hD : Dist L)
    (hL : ∀ S, S ∈ L → S.length = n ∧ c S = true) : L.length ≤ G.length :=
  sub_len L G hD (fun S hS => mono_in_gates n G hG c hc S (hL S hS).1 (hL S hS).2)

end LibAccAnfCount

#print axioms LibAccAnfCount.beqL_refl
#print axioms LibAccAnfCount.len_rm
#print axioms LibAccAnfCount.mem_rm
#print axioms LibAccAnfCount.sub_len
#print axioms LibAccAnfCount.gates_ge_monos
