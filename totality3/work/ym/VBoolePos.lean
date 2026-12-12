/-
  ym/VBoolePos — T45, G56e-4b5f (a), large L: the sign conclusion of a K-step Boole expansion.
      sgn_abs   |a| ≤ B  ⇒  |(−1)^k a| ≤ B
      pos       B ≤ head_k(G, n),  |Alt_n(Δ^k G)| ≤ B  ⇒  0 ≤ 2^k · Alt_n(G)
      pos_const |Δ^k G j| ≤ M for all j,  n·M ≤ B ≤ head_k(G, n)  ⇒  0 ≤ 2^k · Alt_n(G)
  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.R2aAbs
import ym.R2aBoole

namespace VBoolePos

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sgn_abs (B : R) : ∀ (k : Nat) (a : R), (O.le (K.neg B) a ∧ O.le a B) →
    (O.le (K.neg B) (K.mul (AltSplit.sgn K k) a) ∧ O.le (K.mul (AltSplit.sgn K k) a) B)
  | 0, a, h => by
    have e : K.mul (AltSplit.sgn K 0) a = a := by show K.mul K.one a = a; lib_ring
    rw [e]; exact h
  | k + 1, a, h => by
    have e : K.mul (AltSplit.sgn K (k + 1)) a = K.mul (AltSplit.sgn K k) (K.neg a) := by
      rw [AltSplit.sgn_succ]; generalize AltSplit.sgn K k = t; lib_ring
    rw [e]
    apply sgn_abs B k (K.neg a)
    constructor
    · exact R2aAbs.negle K O _ _ h.2
    · exact O.le_trans _ _ _ (R2aAbs.negle K O _ _ h.1) (R2aAbs.leq K O _ _ (by lib_ring))

theorem pos (G : Nat → R) (n k : Nat) (B : R) (hh : O.le B (BooleAlt.head K G n k))
    (hr : O.le (K.neg B) (BooleAlt.alt K (BooleAlt.dltK K G k) n) ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K G k) n) B) :
    O.le K.zero (K.mul (BooleAlt.two K k) (BooleAlt.alt K G n)) := by
  rw [BooleAlt.boole K G n k]
  have s := O.add_le_add _ _ _ _ hh (sgn_abs K O B k _ hr).1
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) s

theorem pos_const (G : Nat → R) (n k : Nat) (B M : R) (hh : O.le B (BooleAlt.head K G n k))
    (hM : ∀ j, O.le (K.neg M) (BooleAlt.dltK K G k j) ∧ O.le (BooleAlt.dltK K G k j) M)
    (hB : O.le (sumN K (fun _ => M) n) B) :
    O.le K.zero (K.mul (BooleAlt.two K k) (BooleAlt.alt K G n)) := by
  have a := R2aBoole.alt_abs K O (BooleAlt.dltK K G k) (fun _ => M) hM n
  exact pos K O G n k B hh ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ hB) a.1, O.le_trans _ _ _ a.2 hB⟩

end VBoolePos

#print axioms VBoolePos.sgn_abs
#print axioms VBoolePos.pos
#print axioms VBoolePos.pos_const
