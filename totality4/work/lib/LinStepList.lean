/-
  lib/LinStepList.lean — T46 shared library (G1021): products of linear factors α_i + β_i t.

  Ordered commutative ring (YMChain.ORing):
    lsl            lsl [] a = a, lsl ((α,β) :: l) a = (α + β t) · lsl l a
    lsl_pos_lc     every α_i > 0, β_i ≥ 0, a positive log-concave ⇒ lsl l a positive log-concave
    lsl_tp2_head   consecutive stages form a TP2 pair
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinStepLC

namespace LibLinStepList
open DetChain LibRing YMChain LibLinStepLC

variable {R : Type} (K : CRing R) (O : ORing K)

def lsl : List (R × R) → (Nat → R) → Nat → R
  | [], a => a
  | p :: l, a => ls K p.1 p.2 (lsl l a)

theorem lsl_pos_lc (a : Nat → R) (hpos : ∀ n, Pos K O (a n))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1)))) :
    ∀ (l : List (R × R)), (∀ p, p ∈ l → Pos K O p.1 ∧ O.le K.zero p.2) →
      (∀ k, Pos K O (lsl K l a k)) ∧
        ∀ k, O.le (K.mul (lsl K l a k) (lsl K l a (k + 2))) (K.mul (lsl K l a (k + 1)) (lsl K l a (k + 1)))
  | [], _ => ⟨hpos, hla⟩
  | p :: l, hl =>
    have ih := lsl_pos_lc a hpos hla l (fun q hq => hl q (List.Mem.tail _ hq))
    ls_pos_lc K O p.1 p.2 (hl p (List.Mem.head _)).1 (hl p (List.Mem.head _)).2 (lsl K l a) ih.1 ih.2

theorem lsl_tp2_head (a : Nat → R) (hpos : ∀ n, Pos K O (a n))
    (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (p : R × R) (l : List (R × R)) (hl : ∀ q, q ∈ p :: l → Pos K O q.1 ∧ O.le K.zero q.2) (k : Nat) :
    O.le (K.mul (lsl K l a (k + 1)) (lsl K (p :: l) a k)) (K.mul (lsl K l a k) (lsl K (p :: l) a (k + 1))) :=
  have ih := lsl_pos_lc K O a hpos hla l (fun q hq => hl q (List.Mem.tail _ hq))
  ls_tp2 K O p.1 p.2 (hl p (List.Mem.head _)).2 (lsl K l a) (fun j => (ih.1 j).1) ih.2 k

end LibLinStepList

#print axioms LibLinStepList.lsl_pos_lc
#print axioms LibLinStepList.lsl_tp2_head
