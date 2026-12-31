/-
  lang/FrobJacPairTr — LGL Shimura steps E8/E9 (any genus, every n): the point counts through the trace sequence.
  For roots r, s the power sums are the Lucas sequence of lang/FrobTrace2 (s_0 = 2, s_1 = a, s_(n+2) = a s_(n+1) − q s_n):
      r^n + s^n = s_n(r + s, r s)                                                                   (root_trace)
  and with pairs r_i s_i = q, a_i = r_i + s_i (lang/FrobJacPair),
      #J(F_(q^n)) = Π (1 − r_i^n)(1 − s_i^n) = Π (1 + q^n − s_n(a_i, q))                           (jac_pair_tr)
  so the counts over every F_(q^n) are polynomials in q and the g numbers a_i (genus-g form of lang/FrobCount1).
    root_trace2, root_trace, prodS, jac_pair_tr
  Lean 4 core plus lang/FrobJacPairN; proofs by structural recursion and lib_ring, no axioms.
-/
import lang.FrobJacPairN

namespace FrobJacPairTr

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- two consecutive power sums at once (structural induction). -/
theorem root_trace2 (r s : R) : ∀ n,
    K.add (FrobTrace2.powR K r n) (FrobTrace2.powR K s n) = FrobTrace2.sN K (K.add r s) (K.mul r s) n
    ∧ K.add (FrobTrace2.powR K r (n + 1)) (FrobTrace2.powR K s (n + 1)) = FrobTrace2.sN K (K.add r s) (K.mul r s) (n + 1)
  | 0 => by
    refine ⟨rfl, ?_⟩
    show K.add (K.mul r K.one) (K.mul s K.one) = K.add r s
    lib_ring
  | n + 1 => by
    obtain ⟨h0, h1⟩ := root_trace2 r s n
    refine ⟨h1, ?_⟩
    show K.add (K.mul r (K.mul r (FrobTrace2.powR K r n))) (K.mul s (K.mul s (FrobTrace2.powR K s n)))
      = K.add (K.mul (K.add r s) (FrobTrace2.sN K (K.add r s) (K.mul r s) (n + 1)))
          (K.neg (K.mul (K.mul r s) (FrobTrace2.sN K (K.add r s) (K.mul r s) n)))
    rw [← h1, ← h0]
    show K.add (K.mul r (K.mul r (FrobTrace2.powR K r n))) (K.mul s (K.mul s (FrobTrace2.powR K s n)))
      = K.add (K.mul (K.add r s) (K.add (K.mul r (FrobTrace2.powR K r n)) (K.mul s (FrobTrace2.powR K s n))))
          (K.neg (K.mul (K.mul r s) (K.add (FrobTrace2.powR K r n) (FrobTrace2.powR K s n))))
    lib_ring

/-- **r^n + s^n = s_n(r + s, r s).** -/
theorem root_trace (r s : R) (n : Nat) :
    K.add (FrobTrace2.powR K r n) (FrobTrace2.powR K s n) = FrobTrace2.sN K (K.add r s) (K.mul r s) n :=
  (root_trace2 K r s n).1

/-- Π (1 + q^n − s_n(a_i, q)). -/
def prodS (q : R) (n : Nat) : List (R × R) → R
  | [] => K.one
  | p :: ps => K.mul (K.add (K.add K.one (FrobTrace2.powR K q n)) (K.neg (FrobTrace2.sN K (K.add p.1 p.2) q n)))
      (prodS q n ps)

/-- **#J(F_(q^n)) = Π (1 + q^n − s_n(a_i, q)).** -/
theorem jac_pair_tr (q : R) (n : Nat) : ∀ l : List (R × R), FrobJacPair.allQ K q l →
    FrobJacPair.prodP K (FrobJacPairN.powP K n l) = prodS K q n l
  | [], _ => rfl
  | p :: ps, h => by
    show K.mul (K.mul (K.add K.one (K.neg (FrobTrace2.powR K p.1 n))) (K.add K.one (K.neg (FrobTrace2.powR K p.2 n))))
        (FrobJacPair.prodP K (FrobJacPairN.powP K n ps))
      = K.mul (K.add (K.add K.one (FrobTrace2.powR K q n)) (K.neg (FrobTrace2.sN K (K.add p.1 p.2) q n)))
        (prodS K q n ps)
    rw [jac_pair_tr q n ps h.2, ← h.1, ← root_trace K p.1 p.2 n, ← FrobJacPairN.powR_mul K p.1 p.2 n]
    lib_ring

end

end FrobJacPairTr

#print axioms FrobJacPairTr.root_trace2
#print axioms FrobJacPairTr.root_trace
#print axioms FrobJacPairTr.prodS
#print axioms FrobJacPairTr.jac_pair_tr
