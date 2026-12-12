/-
  lang/SimpCup1D — SC_MAP step S4b, piece (b2b-2): the coboundary of u ∪₁ v as a sum over the pieces i of the face
  sums of lang/SimpCup1S (exchange of the face sum and the piece sum):
      δ(u ∪₁ v)(σ) = (−1)^(p(q+1)) Σ_(i<p) (−1)^(i(q+1)) Σ_(k≤p+q) term_i(k)
  and the index arithmetic p + q + 1 = (i + 1) + q + (r + 1) for p = (i + 1) + r, so that SimpCup1S.expand applies
  to every piece.
    swap, len_eq
  Lean 4 core plus lang/SimpCup1E; proofs by hand (lib_ring), no axioms.
-/
import lang.SimpCup1E

namespace SimpCup1D

open DetChain LibSum SimpCup SimpCob SimpCup1 SimpCup1S

variable {R : Type} (K : CRing R)

/-- **exchange of the face sum and the piece sum**. -/
theorem swap (p q : Nat) (u v : List Nat → R) (σ : List Nat) :
    cob K (p + q) (cup1 K p q u v) σ
      = K.mul (sg K (p * (q + 1))) (sum (toSemi K) (fun i => K.mul (sg K (i * (q + 1)))
          (sum (toSemi K) (term K i q u v σ) (rng (p + q + 1)))) (rng p)) := by
  have e1 : ∀ k, K.mul (sg K k) (cup1 K p q u v (del σ k))
      = K.mul (sg K (p * (q + 1))) (sum (toSemi K) (fun i => K.mul (sg K (i * (q + 1))) (term K i q u v σ k)) (rng p)) :=
    fun k => by
      have m := LibSum.mul_sum (toSemi K) (sg K k)
        (fun i => K.mul (sg K (i * (q + 1))) (K.mul (u (front i q (del σ k))) (v (mid i q (del σ k))))) (rng p)
      have m2 := LibSum.sum_ext (toSemi K)
        (fun i => K.mul (sg K k) (K.mul (sg K (i * (q + 1))) (K.mul (u (front i q (del σ k))) (v (mid i q (del σ k))))))
        (fun i => K.mul (sg K (i * (q + 1))) (term K i q u v σ k))
        (fun i => by
          show _ = K.mul (sg K (i * (q + 1))) (K.mul (sg K k) (K.mul (u (front i q (del σ k))) (v (mid i q (del σ k)))))
          lib_ring) (rng p)
      show K.mul (sg K k) (K.mul (sg K (p * (q + 1))) (sum (toSemi K)
          (fun i => K.mul (sg K (i * (q + 1))) (K.mul (u (front i q (del σ k))) (v (mid i q (del σ k))))) (rng p))) = _
      calc _ = K.mul (sg K (p * (q + 1))) (K.mul (sg K k) (sum (toSemi K)
          (fun i => K.mul (sg K (i * (q + 1))) (K.mul (u (front i q (del σ k))) (v (mid i q (del σ k))))) (rng p))) := by
            lib_ring
        _ = _ := congrArg (fun x => K.mul (sg K (p * (q + 1))) x) (m.trans m2)
  refine (LibSum.sum_ext (toSemi K) _ _ e1 _).trans ?_
  refine (LibSum.mul_sum (toSemi K) _ _ _).symm.trans ?_
  refine congrArg (fun x => K.mul (sg K (p * (q + 1))) x) ?_
  refine (LibSum.sum_swap (toSemi K) (fun k i => K.mul (sg K (i * (q + 1))) (term K i q u v σ k))
    (rng p) (rng (p + q + 1))).trans ?_
  exact LibSum.sum_ext (toSemi K) _ _ (fun i => (LibSum.mul_sum (toSemi K) _ _ _).symm) _

/-- p + q + 1 = (i + 1) + q + (r + 1) when p = (i + 1) + r. -/
theorem len_eq (a r q : Nat) : a + r + q + 1 = a + q + (r + 1) :=
  congrArg Nat.succ ((nadd_assoc a r q).trans
    ((congrArg (fun x => a + x) (nadd_comm r q)).trans (nadd_assoc a q r).symm))

end SimpCup1D

#print axioms SimpCup1D.swap
#print axioms SimpCup1D.len_eq
