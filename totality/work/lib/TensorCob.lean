/-
  lib/TensorCob.lean — T46 shared library: the tensor coboundary of families of bicochains squares to zero
  (agent1 SC S4e, Künneth). tzF β = Aq β + Bq β (lib/KunIso); then δ⊗ (δ⊗ β) = 0:
    dsum_in       Σ_i c_i Σ_j d_j F i j = Σ_i Σ_j c_i d_j F i j
    aa_zero       the a-faces of the a-faces cancel (simplicial identity in the first factor)
    bb_zero       the b-faces of the b-faces cancel
    tz_tz         δ⊗² = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KunIso

namespace LibTensorCob
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCobCob LibKunIso

variable {R : Type} (K : CRing R)

/-- the tensor coboundary of a family. -/
def tzF (β : Nat → Nat → List Nat → List Nat → R) (p q : Nat) (A B : List Nat) : R :=
  K.add (Aq K β p q A B) (Bq K β p q A B)

theorem dsum_in (c d : Nat → R) (F : Nat → Nat → R) (ri rj : List Nat) :
    sum (toSemi K) (fun i => K.mul (c i) (sum (toSemi K) (fun j => K.mul (d j) (F i j)) rj)) ri
      = sum (toSemi K) (fun i => sum (toSemi K) (fun j => K.mul (c i) (K.mul (d j) (F i j))) rj) ri :=
  sum_ext (toSemi K) _ _ (fun i => mul_sum (toSemi K) (c i) _ rj) ri

theorem aa_zero (β : Nat → Nat → List Nat → List Nat → R) : ∀ (p q : Nat) (A B : List Nat),
    sum (toSemi K) (fun i => K.mul (sg K i) (Aq K β p q (del A i) B)) (rng (p + 2)) = K.zero
  | 0, q, A, B => by
    show sum (toSemi K) (fun i => K.mul (sg K i) K.zero) (rng 2) = K.zero
    show K.add (K.mul _ K.zero) (K.add (K.mul _ K.zero) K.zero) = K.zero
    lib_ring
  | p + 1, q, A, B => cob_cob K (p + 1) (fun τ => β p q τ B) A

theorem bb_inner (β : Nat → Nat → List Nat → List Nat → R) : ∀ (p q : Nat) (A B : List Nat),
    sum (toSemi K) (fun j => K.mul (sg K j) (Bq K β p q A (del B j))) (rng (q + 2)) = K.zero
  | p, 0, A, B => by
    show sum (toSemi K) (fun j => K.mul (sg K j) K.zero) (rng 2) = K.zero
    show K.add (K.mul _ K.zero) (K.add (K.mul _ K.zero) K.zero) = K.zero
    lib_ring
  | p, q + 1, A, B => by
    have e : sum (toSemi K) (fun j => K.mul (sg K j) (Bq K β p (q + 1) A (del B j))) (rng (q + 1 + 2))
        = K.mul (sg K p) (cob K (q + 1 + 1) (cob K (q + 1) (fun τ => β p q A τ)) B) := by
      show _ = K.mul (sg K p) (sum (toSemi K) (fun j => K.mul (sg K j) (cob K (q + 1) (fun τ => β p q A τ) (del B j))) (rng (q + 1 + 2)))
      refine Eq.trans ?_ (mul_sum (toSemi K) (sg K p) _ _).symm
      exact sum_ext (toSemi K) _ _ (fun j => by
        show K.mul (sg K j) (K.mul (sg K p) (sum (toSemi K) (fun k => K.mul (sg K k) (β p q A (del (del B j) k))) (rng (q + 2))))
          = K.mul (sg K p) (K.mul (sg K j) (sum (toSemi K) (fun k => K.mul (sg K k) (β p q A (del (del B j) k))) (rng (q + 2))))
        lib_ring) _
    rw [e, cob_cob K (q + 1) (fun τ => β p q A τ) B]
    lib_ring

/-- **δ⊗² = 0.** -/
theorem tz_tz (β : Nat → Nat → List Nat → List Nat → R) :
    ∀ (P Q : Nat) (A B : List Nat), tzF K (tzF K β) P Q A B = K.zero
  | 0, 0, _, _ => by show K.add K.zero K.zero = K.zero; lib_ring
  | p + 1, 0, A, B => by
    have e : Aq K (tzF K β) (p + 1) 0 A B = sum (toSemi K) (fun i => K.mul (sg K i) (Aq K β p 0 (del A i) B)) (rng (p + 2)) :=
      sum_ext (toSemi K) _ _ (fun i => by
        show K.mul (sg K i) (K.add (Aq K β p 0 (del A i) B) K.zero) = K.mul (sg K i) (Aq K β p 0 (del A i) B)
        lib_ring) _
    show K.add (Aq K (tzF K β) (p + 1) 0 A B) K.zero = K.zero
    rw [e, aa_zero K β p 0 A B]; lib_ring
  | 0, q + 1, A, B => by
    have e : Bq K (tzF K β) 0 (q + 1) A B
        = K.mul (sg K 0) (sum (toSemi K) (fun j => K.mul (sg K j) (Bq K β 0 q A (del B j))) (rng (q + 2))) :=
      congrArg (K.mul (sg K 0)) (sum_ext (toSemi K) _ _ (fun j => by
        show K.mul (sg K j) (K.add K.zero (Bq K β 0 q A (del B j))) = K.mul (sg K j) (Bq K β 0 q A (del B j))
        lib_ring) _)
    show K.add K.zero (Bq K (tzF K β) 0 (q + 1) A B) = K.zero
    rw [e, bb_inner K β 0 q A B]; lib_ring
  | p + 1, q + 1, A, B => by
    -- split both halves
    have eA : Aq K (tzF K β) (p + 1) (q + 1) A B
        = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (Aq K β p (q + 1) (del A i) B)) (rng (p + 2)))
            (sum (toSemi K) (fun i => K.mul (sg K i) (Bq K β p (q + 1) (del A i) B)) (rng (p + 2))) := by
      refine Eq.trans ?_ (sum_add (toSemi K) _ _ _)
      exact sum_ext (toSemi K) _ _ (fun i => by
        show K.mul (sg K i) (K.add (Aq K β p (q + 1) (del A i) B) (Bq K β p (q + 1) (del A i) B)) = _
        show _ = K.add (K.mul (sg K i) (Aq K β p (q + 1) (del A i) B)) (K.mul (sg K i) (Bq K β p (q + 1) (del A i) B))
        lib_ring) _
    have eB : Bq K (tzF K β) (p + 1) (q + 1) A B
        = K.mul (sg K (p + 1)) (K.add (sum (toSemi K) (fun j => K.mul (sg K j) (Aq K β (p + 1) q A (del B j))) (rng (q + 2)))
            (sum (toSemi K) (fun j => K.mul (sg K j) (Bq K β (p + 1) q A (del B j))) (rng (q + 2)))) := by
      refine congrArg (K.mul (sg K (p + 1))) (Eq.trans ?_ (sum_add (toSemi K) _ _ _))
      exact sum_ext (toSemi K) _ _ (fun j => by
        show K.mul (sg K j) (K.add (Aq K β (p + 1) q A (del B j)) (Bq K β (p + 1) q A (del B j))) = _
        show _ = K.add (K.mul (sg K j) (Aq K β (p + 1) q A (del B j))) (K.mul (sg K j) (Bq K β (p + 1) q A (del B j)))
        lib_ring) _
    -- the mixed terms
    have eAB : sum (toSemi K) (fun i => K.mul (sg K i) (Bq K β p (q + 1) (del A i) B)) (rng (p + 2))
        = K.mul (sg K p) (sum (toSemi K) (fun i => sum (toSemi K)
            (fun j => K.mul (sg K i) (K.mul (sg K j) (β p q (del A i) (del B j)))) (rng (q + 2))) (rng (p + 2))) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) (sg K p) _ _).symm
      refine sum_ext (toSemi K) _ _ (fun i => ?_) _
      show K.mul (sg K i) (K.mul (sg K p) (sum (toSemi K) (fun j => K.mul (sg K j) (β p q (del A i) (del B j))) (rng (q + 2)))) = _
      have h := mul_sum (toSemi K) (sg K i) (fun j => K.mul (sg K j) (β p q (del A i) (del B j))) (rng (q + 2))
      refine Eq.trans ?_ (congrArg (K.mul (sg K p)) h)
      show K.mul (sg K i) (K.mul (sg K p) (sum (toSemi K) (fun j => K.mul (sg K j) (β p q (del A i) (del B j))) (rng (q + 2))))
        = K.mul (sg K p) (K.mul (sg K i) (sum (toSemi K) (fun j => K.mul (sg K j) (β p q (del A i) (del B j))) (rng (q + 2))))
      lib_ring
    have eBA : sum (toSemi K) (fun j => K.mul (sg K j) (Aq K β (p + 1) q A (del B j))) (rng (q + 2))
        = sum (toSemi K) (fun i => sum (toSemi K)
            (fun j => K.mul (sg K i) (K.mul (sg K j) (β p q (del A i) (del B j)))) (rng (q + 2))) (rng (p + 2)) := by
      refine Eq.trans ?_ (sum_swap (toSemi K) _ _ _).symm
      refine sum_ext (toSemi K) _ _ (fun j => ?_) _
      show K.mul (sg K j) (sum (toSemi K) (fun i => K.mul (sg K i) (β p q (del A i) (del B j))) (rng (p + 2))) = _
      refine Eq.trans (mul_sum (toSemi K) (sg K j) _ _) ?_
      exact sum_ext (toSemi K) _ _ (fun i => by
        show K.mul (sg K j) (K.mul (sg K i) _) = K.mul (sg K i) (K.mul (sg K j) _); lib_ring) _
    show K.add (Aq K (tzF K β) (p + 1) (q + 1) A B) (Bq K (tzF K β) (p + 1) (q + 1) A B) = K.zero
    rw [eA, eB, eAB, eBA, aa_zero K β p (q + 1) A B, bb_inner K β (p + 1) q A B]
    show K.add (K.add K.zero (K.mul (sg K p) _)) (K.mul (K.neg (sg K p)) (K.add _ K.zero)) = K.zero
    lib_ring

end LibTensorCob

#print axioms LibTensorCob.dsum_in
#print axioms LibTensorCob.aa_zero
#print axioms LibTensorCob.bb_inner
#print axioms LibTensorCob.tz_tz
