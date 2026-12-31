/-
  lib/ShermanMorrison.lean — T46 shared library, cycle 352 (G28): Sherman–Morrison.

    idM_symm        δ_ij = δ_ji
    sm_right        c(1 + Σ u_j v_j) = 1 ⇒ (I + v uᵀ)(I − c v uᵀ) = I          (i, k < n)
    sm_left         same hypotheses ⇒ (I − c v uᵀ)(I + v uᵀ) = I
  (Companion of DetRankOne: det(I + v uᵀ) = 1 + uᵀv.)
  Lean 4 core only, no axioms.
-/
import lib.SuperSing

namespace LibSM
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetKernel

variable {R : Type} (K : CRing R)

theorem idM_symm (i j : Nat) : idM K i j = idM K j i := by
  show indK (toSemi K) (decide (i = j)) = indK (toSemi K) (decide (j = i))
  cases Nat.decEq i j with
  | isTrue e => rw [e]
  | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]

theorem pick_l (n i : Nat) (hi : i < n) (f : Nat → R) :
    sum (toSemi K) (fun j => K.mul (idM K i j) (f j)) (rng n) = f i := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.mul (indK (toSemi K) (decide (j = i))) (f j)) (fun j => by rw [idM_symm]; rfl) _) ?_
  exact pick_rng K n i hi f

theorem pick_r (n k : Nat) (hk : k < n) (f : Nat → R) :
    sum (toSemi K) (fun j => K.mul (f j) (idM K j k)) (rng n) = f k := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun j => K.mul (indK (toSemi K) (decide (j = k))) (f j)) (fun j => K.mul_comm _ _) _) ?_
  exact pick_rng K n k hk f

variable (n : Nat) (u v : Nat → R) (c : R)

/-- **(I + v uᵀ)(I − c v uᵀ) = I.** -/
theorem sm_right (hc : K.mul c (K.add K.one (sum (toSemi K) (fun j => K.mul (u j) (v j)) (rng n))) = K.one)
    (i k : Nat) (hi : i < n) (hk : k < n) :
    mmul (toSemi K) n (fun i j => K.add (idM K i j) (K.mul (v i) (u j)))
      (fun j k => K.add (idM K j k) (K.neg (K.mul c (K.mul (v j) (u k))))) i k = idM K i k := by
  let s := sum (toSemi K) (fun j => K.mul (u j) (v j)) (rng n)
  have pt : ∀ j, K.mul (K.add (idM K i j) (K.mul (v i) (u j))) (K.add (idM K j k) (K.neg (K.mul c (K.mul (v j) (u k)))))
      = K.add (K.add (K.mul (idM K i j) (idM K j k)) (K.mul (idM K i j) (K.neg (K.mul c (K.mul (v j) (u k))))))
          (K.add (K.mul (K.mul (v i) (u j)) (idM K j k)) (K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) (K.mul (u j) (v j)))) := by
    intro j; lib_ring
  show sum (toSemi K) (fun j => K.mul (K.add (idM K i j) (K.mul (v i) (u j))) (K.add (idM K j k) (K.neg (K.mul c (K.mul (v j) (u k)))))) (rng n) = _
  rw [sum_ext (toSemi K) _ _ pt, LibDetRow.sum_addK K, LibDetRow.sum_addK K, LibDetRow.sum_addK K]
  rw [pick_l K n i hi (fun j => idM K j k), pick_l K n i hi (fun j => K.neg (K.mul c (K.mul (v j) (u k)))),
    pick_r K n k hk (fun j => K.mul (v i) (u j))]
  rw [show sum (toSemi K) (fun j => K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) (K.mul (u j) (v j))) (rng n)
      = K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) s from (mul_sum (toSemi K) _ _ _).symm]
  have t : K.add (K.add (idM K i k) (K.neg (K.mul c (K.mul (v i) (u k))))) (K.add (K.mul (v i) (u k)) (K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) s))
      = K.add (idM K i k) (K.mul (K.mul (v i) (u k)) (K.add K.one (K.neg (K.mul c (K.add K.one s))))) := by lib_ring
  rw [t, hc]; lib_ring

/-- **(I − c v uᵀ)(I + v uᵀ) = I.** -/
theorem sm_left (hc : K.mul c (K.add K.one (sum (toSemi K) (fun j => K.mul (u j) (v j)) (rng n))) = K.one)
    (i k : Nat) (hi : i < n) (hk : k < n) :
    mmul (toSemi K) n (fun i j => K.add (idM K i j) (K.neg (K.mul c (K.mul (v i) (u j)))))
      (fun j k => K.add (idM K j k) (K.mul (v j) (u k))) i k = idM K i k := by
  let s := sum (toSemi K) (fun j => K.mul (u j) (v j)) (rng n)
  have pt : ∀ j, K.mul (K.add (idM K i j) (K.neg (K.mul c (K.mul (v i) (u j))))) (K.add (idM K j k) (K.mul (v j) (u k)))
      = K.add (K.add (K.mul (idM K i j) (idM K j k)) (K.mul (idM K i j) (K.mul (v j) (u k))))
          (K.add (K.mul (K.neg (K.mul c (K.mul (v i) (u j)))) (idM K j k)) (K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) (K.mul (u j) (v j)))) := by
    intro j; lib_ring
  show sum (toSemi K) (fun j => K.mul (K.add (idM K i j) (K.neg (K.mul c (K.mul (v i) (u j))))) (K.add (idM K j k) (K.mul (v j) (u k)))) (rng n) = _
  rw [sum_ext (toSemi K) _ _ pt, LibDetRow.sum_addK K, LibDetRow.sum_addK K, LibDetRow.sum_addK K]
  rw [pick_l K n i hi (fun j => idM K j k), pick_l K n i hi (fun j => K.mul (v j) (u k)),
    pick_r K n k hk (fun j => K.neg (K.mul c (K.mul (v i) (u j))))]
  rw [show sum (toSemi K) (fun j => K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) (K.mul (u j) (v j))) (rng n)
      = K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) s from (mul_sum (toSemi K) _ _ _).symm]
  have t : K.add (K.add (idM K i k) (K.mul (v i) (u k))) (K.add (K.neg (K.mul c (K.mul (v i) (u k)))) (K.mul (K.neg (K.mul (K.mul c (v i)) (u k))) s))
      = K.add (idM K i k) (K.mul (K.mul (v i) (u k)) (K.add K.one (K.neg (K.mul c (K.add K.one s))))) := by lib_ring
  rw [t, hc]; lib_ring

end LibSM

#print axioms LibSM.sm_right
#print axioms LibSM.sm_left

#print axioms LibSM.idM_symm
#print axioms LibSM.pick_l
#print axioms LibSM.pick_r
