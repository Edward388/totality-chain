/-
  ym/RevInv — T45C-g5 step b8: the reversed exchange list undoes the exchanges.  For a list ps of pairs a ≠ b,
  tauL (revL ps) is the inverse permutation of tauL ps.  With ps = cyc (SL H) (2K + 1) (the time translation up,
  ym/TimeShift) the reversed list is the translation down, D = τ⁻¹.
    revL                own list reversal (no core lemmas)
    rev_left, rev_right tauL (revL ps) ∘ tauL ps = id = tauL ps ∘ tauL (revL ps)
    revL_mem            the pairs of revL ps are pairs of ps
  Lean 4 core only, no axioms.
-/
import ym.SwapPair
import ym.TimeShift

namespace RevInv

open SwapBlk SwapPair

def revL : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => revL ps ++ [p]

theorem rev_left : ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 ≠ p.2) → ∀ d, tauL (revL ps) (tauL ps d) = d
  | [], _, _ => rfl
  | p :: ps, h, d => by
    show tauL (revL ps ++ [p]) (tau p.1 p.2 (tauL ps d)) = d
    rw [tauL_app]
    show tauL (revL ps) (tau p.1 p.2 (tau p.1 p.2 (tauL ps d))) = d
    rw [tau_tau p.1 p.2 (h p (List.Mem.head _))]
    exact rev_left ps (fun q hq => h q (List.Mem.tail _ hq)) d

theorem rev_right : ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 ≠ p.2) → ∀ d, tauL ps (tauL (revL ps) d) = d
  | [], _, _ => rfl
  | p :: ps, h, d => by
    show tau p.1 p.2 (tauL ps (tauL (revL ps ++ [p]) d)) = d
    rw [tauL_app]
    show tau p.1 p.2 (tauL ps (tauL (revL ps) (tau p.1 p.2 d))) = d
    rw [rev_right ps (fun q hq => h q (List.Mem.tail _ hq)), tau_tau p.1 p.2 (h p (List.Mem.head _))]

theorem revL_mem : ∀ (ps : List (Nat × Nat)) (q : Nat × Nat), q ∈ revL ps → q ∈ ps
  | [], _, hq => nomatch hq
  | p :: ps, q, hq => by
    cases TimeShift.mem_app_or q (revL ps) [p] hq with
    | inl h1 => exact List.Mem.tail _ (revL_mem ps q h1)
    | inr h2 =>
      cases h2 with
      | head => exact List.Mem.head _
      | tail _ h3 => exact nomatch h3

end RevInv

#print axioms RevInv.rev_left
#print axioms RevInv.rev_right
#print axioms RevInv.revL_mem
