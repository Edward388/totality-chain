/-
  lib/acc/AccMagSelfRed.lean — T46 shared library, P vs NP cell 5' (S5, GoodW candidate k6: MCSP self-reduction;
  work/PNP_MAG.md 2026-12-20 14:50). Exact statements of what a self-reduction between decision MCSP and search-MCSP
  can and cannot give for GoodW.
    search_lb_of_dec   transfer: if a search formula of size S yields a decision formula of size S + V (verify the
                       returned formula on all N inputs, V ≈ N·(s+1)), a decision lower bound at S + V is a search lower
                       bound at S — the direction MMW needs (its hypothesis is about search-MCSP)
    dec_lb_needed      conversely no search lower bound comes out unless the decision lower bound is there: the
                       transfer only moves a lower bound, it never creates one
    tech_blocked       for any technique P (a property of languages that implies a localized lower bound LBloc at
                       (s, l)), if some language with P has a local upper bound UpLoc at (s, l), P is contradictory;
                       in particular P cannot hold of decision MCSP when MCSP has local upper bounds (locality-barrier
                       paper Thm 46/47 for formulas), so GoodW (either version) needs a technique that does not
                       localize — the self-reduction does not supply one
    reach, reach_eq    an adaptive binary search of K steps reaches 2^K − 1 query points, so the decision-to-search
                       direction costs 2^K − 1 query formulas, not K (selfred_lb fails in the adaptive form)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagGoodW

namespace LibAccMagSelfRed
open Found.Pnp815 LibAccMagLocal LibAccMagGoodW

/-- **Transfer: decision lower bound ⇒ search lower bound.** UpS S: some search formula of size ≤ S; UpD S: some
decision formula of size ≤ S; hcomp: search of size S gives decision of size S + V. -/
theorem search_lb_of_dec (UpD UpS : Nat → Prop) (V : Nat) (hcomp : ∀ S, UpS S → UpD (S + V)) (S : Nat)
    (hD : ¬ UpD (S + V)) : ¬ UpS S :=
  fun hS => hD (hcomp S hS)

/-- **The transfer creates nothing**: from the composition alone, with UpD true at S + V, no search lower bound
follows — here witnessed by the case UpS = UpD-shifted, where both hold. -/
theorem dec_lb_needed (V S : Nat) :
    ∃ (UpD UpS : Nat → Prop), (∀ T, UpS T → UpD (T + V)) ∧ UpD (S + V) ∧ UpS S :=
  ⟨fun _ => True, fun _ => True, fun _ _ => trivial, trivial, trivial⟩

/-- **Techniques that localize are blocked by one local upper bound.** -/
theorem tech_blocked (P : ((Nat → Bool) → Bool) → Prop) (s l : Nat)
    (hloc : ∀ L, P L → LBloc L s l) (L : (Nat → Bool) → Bool) (hP : P L) (hU : UpLoc L s l) : False :=
  barrier L s l hU (hloc L hP)

/-- **For MCSP at a size where it has local upper bounds, no localizing technique proves GoodW's lower bound.** -/
theorem mcsp_tech_blocked (P : ((Nat → Bool) → Bool) → Prop) (c a b l n0 : Nat) (hU : LocUp c a b l n0)
    (hloc : ∀ L s, P L → LBloc L s l) (n : Nat) (hn : n0 ≤ n) : ¬ P (Mc c n) :=
  fun hP => match hU n hn with
    | ⟨s, _, hu⟩ => tech_blocked P s l (fun L h => hloc L s h) (Mc c n) hP hu

/-- the number of query points an adaptive binary search of K steps can reach: Σ_{j<K} 2^j. -/
def reach : Nat → Nat
  | 0 => 0
  | K + 1 => reach K + 2 ^ K

/-- **Adaptive search as a formula needs 2^K − 1 query formulas** (one per reachable point): with K = log₂ |formsB n s|
this is about |formsB n s| = 2^{Θ(s log s)}, super-polynomial in N for s = 2^{n/c}; the K-fold bound holds only for a
non-adaptive search (K fixed questions, e.g. the bits of the index of the first agreeing formula — a language other
than MCSP). -/
theorem reach_eq : ∀ K, reach K + 1 = 2 ^ K
  | 0 => rfl
  | K + 1 => by
    show reach K + 2 ^ K + 1 = 2 ^ K * 2
    have h := reach_eq K
    have e : reach K + 2 ^ K + 1 = (reach K + 1) + 2 ^ K := by generalize reach K = r; generalize 2 ^ K = t; lib_nat
    rw [e, h]; generalize 2 ^ K = t; lib_nat

end LibAccMagSelfRed

#print axioms LibAccMagSelfRed.search_lb_of_dec
#print axioms LibAccMagSelfRed.dec_lb_needed
#print axioms LibAccMagSelfRed.tech_blocked
#print axioms LibAccMagSelfRed.mcsp_tech_blocked
#print axioms LibAccMagSelfRed.reach_eq
