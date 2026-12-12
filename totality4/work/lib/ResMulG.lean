/-
  lib/ResMulG.lean — T46 shared library: multiplicativity of the resultant in the second argument
  over a split first argument, Res(Π_i (x − a_i), g h) = Res(f, g) · Res(f, h)  (any commutative ring).
    len_mapC, len_addP_ge, len_addP_le', len_mulP      lengths of polynomial products
    prodF_mulP          Π_i (g h)(a_i) = Π_i g(a_i) · Π_i h(a_i)
    res_mul_second      the multiplicativity (lib/ResSwap.res_split_first three times)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResSwap

namespace LibResMulG
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibSylvRes LibResSwap LibResPoisson LibResRoots

variable {R : Type} (K : CRing R)

theorem len_mapC (c : R) : ∀ p : List R, (mulC K c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (len_mapC c p)

theorem len_addP_ge : ∀ (p q : List R), q.length ≤ p.length → (addP K p q).length = p.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [] , _ => rfl
  | _ :: p, _ :: q, h => congrArg Nat.succ (len_addP_ge p q (Nat.le_of_succ_le_succ h))

theorem len_addP_le' : ∀ (p q : List R), p.length ≤ q.length → (addP K p q).length = q.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, _ :: q, h => congrArg Nat.succ (len_addP_le' p q (Nat.le_of_succ_le_succ h))

/-- |p q| = |p| + k for p ≠ [], |q| = k + 1. -/
theorem len_mulP (k : Nat) (q : List R) (hq : q.length = k + 1) : ∀ (a : R) (p : List R),
    (mulP K (a :: p) q).length = p.length + 1 + k
  | a, [] => by
    show (addP K (mulC K a q) [K.zero]).length = 0 + 1 + k
    rw [len_addP_ge K _ _ (by rw [len_mapC, hq]; exact Nat.succ_le_succ (Nat.zero_le k)), len_mapC, hq]; lib_nat
  | a, b :: p => by
    show (addP K (mulC K a q) (K.zero :: mulP K (b :: p) q)).length = p.length + 1 + 1 + k
    have ih := len_mulP k q hq b p
    rw [len_addP_le' K _ _ (by
      rw [len_mapC, hq]; show k + 1 ≤ (mulP K (b :: p) q).length + 1
      rw [ih]; exact Nat.succ_le_succ (Nat.le_add_left k _))]
    show (mulP K (b :: p) q).length + 1 = _
    rw [ih]; lib_nat

theorem prodF_mulP (g h : List R) : ∀ l : List R, prodF K (mulP K g h) l = K.mul (prodF K g l) (prodF K h l)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | b :: l => by
    show K.mul (ev K (mulP K g h) b) (prodF K (mulP K g h) l) = K.mul (K.mul (ev K g b) (prodF K g l)) (K.mul (ev K h b) (prodF K h l))
    rw [ev_mulP, prodF_mulP g h l]; lib_ring

/-- **Res(Π(x − a_i), g h) = Res(Π(x − a_i), g) · Res(Π(x − a_i), h)**, deg g = n1, deg h = n2. -/
theorem res_mul_second (n1 n2 : Nat) (g h : List R) (hg : g.length = n1 + 1) (hh : h.length = n2 + 1)
    (a : R) (as : List R) :
    det K ((n1 + n2) + (as.length + 1)) (sylv K (n1 + n2) (prodLin K (a :: as)) (mulP K g h))
      = K.mul (det K (n1 + (as.length + 1)) (sylv K n1 (prodLin K (a :: as)) g))
          (det K (n2 + (as.length + 1)) (sylv K n2 (prodLin K (a :: as)) h)) := by
  cases g with
  | nil => exact absurd hg (Nat.noConfusion)
  | cons c g' =>
    have hl : (mulP K (c :: g') h).length = (n1 + n2) + 1 := by
      rw [len_mulP K n2 h hh c g']
      have : g'.length = n1 := Nat.succ.inj hg
      rw [this]; lib_nat
    rw [res_split_first K (n1 + n2) _ hl a as, res_split_first K n1 _ hg a as, res_split_first K n2 h hh a as,
      prodF_mulP, show (as.length + 1) * (n1 + n2) = (as.length + 1) * n1 + (as.length + 1) * n2 by lib_nat, sg_add]
    lib_ring

end LibResMulG

#print axioms LibResMulG.len_mapC
#print axioms LibResMulG.len_addP_ge
#print axioms LibResMulG.len_addP_le'
#print axioms LibResMulG.len_mulP
#print axioms LibResMulG.prodF_mulP
#print axioms LibResMulG.res_mul_second
