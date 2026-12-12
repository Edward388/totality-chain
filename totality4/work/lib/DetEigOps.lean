/-
  lib/DetEigOps.lean — T46 shared library: more operations on eigenvalues for the determinant trick (agent1 LGL
  TowerExists: primitive elements α + c β and polynomial expressions g(α) as roots of explicit determinants).
    mv_scal        v' = c v ⇒ B v' = c (B v)
    eig_scal       M v = β v ⇒ (c M) v = (c β) v;   eig_neg: (−M) v = (−β) v
    evM            matrix Horner scheme: evM (c :: g) M = c I + M · evM g M  (so evM g M = g(M))
    eig_poly       M v = α v ⇒ g(M) v = g(α) v;     det_poly: v_0 = 1 ⇒ det(g(α) I − g(M)) = 0
    det_lin_alg    α + c β is a root of det(xI − (M ⊗ I + c (I ⊗ N)))
    det_diff_alg   α − β is a root of det(xI − (M ⊗ I − I ⊗ N))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DetKron
import lib.Poly

namespace LibDetEigOps
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibDetTrick LibDetKron LibPoly LibAdj

variable {R : Type} (K : CRing R)

theorem mv_scal (n : Nat) (B : Nat → Nat → R) (c : R) (v v' : Nat → R) (h : ∀ k, k < n → v' k = K.mul c (v k)) (j : Nat) :
    mv K n B v' j = K.mul c (mv K n B v j) := by
  show sum (toSemi K) (fun k => K.mul (B j k) (v' k)) (rng n) = K.mul c (sum (toSemi K) (fun k => K.mul (B j k) (v k)) (rng n))
  refine (sum_ext_mem (toSemi K) _ (fun k => K.mul c (K.mul (B j k) (v k))) (rng n) (fun k hk => ?_)).trans
    (mul_sum (toSemi K) c (fun k => K.mul (B j k) (v k)) _).symm
  show K.mul (B j k) (v' k) = _
  rw [h k (LibBinom.mem_rng hk)]; lib_ring

theorem eig_scal (n : Nat) (M : Nat → Nat → R) (c β : R) (v : Nat → R)
    (hM : ∀ j, j < n → mv K n M v j = K.mul β (v j)) :
    ∀ j, j < n → mv K n (fun a b => K.mul c (M a b)) v j = K.mul (K.mul c β) (v j) := by
  intro j hj
  show sum (toSemi K) (fun k => K.mul (K.mul c (M j k)) (v k)) (rng n) = _
  refine (sum_ext (toSemi K) _ (fun k => K.mul c (K.mul (M j k) (v k))) (fun k => by lib_ring) _).trans ?_
  refine (mul_sum (toSemi K) c (fun k => K.mul (M j k) (v k)) _).symm.trans ?_
  show K.mul c (mv K n M v j) = _
  rw [hM j hj]; lib_ring

theorem eig_neg (n : Nat) (M : Nat → Nat → R) (β : R) (v : Nat → R)
    (hM : ∀ j, j < n → mv K n M v j = K.mul β (v j)) :
    ∀ j, j < n → mv K n (fun a b => K.neg (M a b)) v j = K.mul (K.neg β) (v j) := by
  intro j hj
  have h := eig_scal K n M (K.neg K.one) β v hM j hj
  have e1 : mv K n (fun a b => K.neg (M a b)) v j = mv K n (fun a b => K.mul (K.neg K.one) (M a b)) v j :=
    sum_ext (toSemi K) _ _ (fun k => by show K.mul (K.neg (M j k)) (v k) = K.mul (K.mul (K.neg K.one) (M j k)) (v k); lib_ring) _
  rw [e1, h]; lib_ring

/-- g(M) by Horner: evM [] = 0, evM (c :: g) = c I + M · evM g. -/
def evM (n : Nat) (M : Nat → Nat → R) : List R → Nat → Nat → R
  | [] => fun _ _ => K.zero
  | c :: g => fun a b => K.add (K.mul c (idM K a b)) (mmul (toSemi K) n M (evM n M g) a b)

/-- **M v = α v ⇒ g(M) v = g(α) v.** -/
theorem eig_poly (n : Nat) (M : Nat → Nat → R) (α : R) (v : Nat → R)
    (hM : ∀ j, j < n → mv K n M v j = K.mul α (v j)) :
    ∀ g : List R, ∀ j, j < n → mv K n (evM K n M g) v j = K.mul (ev K g α) (v j)
  | [], j, _ => by
    show sum (toSemi K) (fun k => K.mul K.zero (v k)) (rng n) = K.mul K.zero (v j)
    refine (sum_ext (toSemi K) _ (fun _ => K.zero) (fun k => by lib_ring) _).trans ?_
    refine (sum_zero (toSemi K) _).trans ?_
    show K.zero = K.mul K.zero (v j)
    lib_ring
  | c :: g, j, hj => by
    have ih := eig_poly n M α v hM g
    -- the M · evM g part
    have h1 := mmul_assoc (toSemi K) n M (evM K n M g) (fun k _ => v k) j 0
    have h2 : mmul (toSemi K) n M (mmul (toSemi K) n (evM K n M g) (fun k _ => v k)) j 0
        = mmul (toSemi K) n M (fun k _ => K.mul (ev K g α) (v k)) j 0 :=
      mmul_congr_r K n M _ _ j 0 (fun k hk => ih k hk)
    have h3 : mmul (toSemi K) n M (fun k _ => K.mul (ev K g α) (v k)) j 0 = K.mul (ev K g α) (K.mul α (v j)) := by
      rw [← hM j hj]
      exact mv_scal K n M (ev K g α) v _ (fun _ _ => rfl) j
    have hP : mv K n (mmul (toSemi K) n M (evM K n M g)) v j = K.mul (ev K g α) (K.mul α (v j)) := by
      show mmul (toSemi K) n (mmul (toSemi K) n M (evM K n M g)) (fun k _ => v k) j 0 = _
      rw [h1, h2, h3]
    -- the c I part
    have hI : sum (toSemi K) (fun k => K.mul (K.mul c (idM K j k)) (v k)) (rng n) = K.mul c (v j) :=
      (sum_ext (toSemi K) _ (fun k => K.mul c (K.mul (idM K j k) (v k))) (fun k => by lib_ring) _).trans
        ((mul_sum (toSemi K) c (fun k => K.mul (idM K j k) (v k)) _).symm.trans (congrArg (K.mul c) (sum_idM K n v j hj)))
    show sum (toSemi K) (fun k => K.mul (K.add (K.mul c (idM K j k)) (mmul (toSemi K) n M (evM K n M g) j k)) (v k)) (rng n)
      = K.mul (K.add c (K.mul α (ev K g α))) (v j)
    refine (sum_ext (toSemi K) _ (fun k => K.add (K.mul (K.mul c (idM K j k)) (v k)) (K.mul (mmul (toSemi K) n M (evM K n M g) j k) (v k)))
      (fun k => by lib_ring) _).trans ?_
    refine (sum_add (toSemi K) (fun k => K.mul (K.mul c (idM K j k)) (v k)) (fun k => K.mul (mmul (toSemi K) n M (evM K n M g) j k) (v k)) _).trans ?_
    show K.add (sum (toSemi K) (fun k => K.mul (K.mul c (idM K j k)) (v k)) (rng n)) (mv K n (mmul (toSemi K) n M (evM K n M g)) v j) = _
    rw [hI, hP]; lib_ring

/-- **v_0 = 1 ⇒ g(α) is a root of det(xI − g(M)).** -/
theorem det_poly (n : Nat) (M : Nat → Nat → R) (α : R) (v : Nat → R)
    (hM : ∀ j, j < n + 1 → mv K (n + 1) M v j = K.mul α (v j)) (h0 : v 0 = K.one) (g : List R) :
    det K (n + 1) (shiftM K (ev K g α) (evM K (n + 1) M g)) = K.zero :=
  det_trick_one K n _ _ v (eig_poly K (n + 1) M α v hM g) h0

/-- **α + c β is a root of det(xI − (M ⊗ I + c (I ⊗ N))).** -/
theorem det_lin_alg (n m : Nat) (M N : Nat → Nat → R) (u w : Nat → R) (α β c : R)
    (hM : ∀ i, i < m + 1 → mv K (m + 1) M u i = K.mul α (u i)) (hN : ∀ j, j < n + 1 → mv K (n + 1) N w j = K.mul β (w j))
    (hu : u 0 = K.one) (hw : w 0 = K.one) :
    det K ((n + 1) * (m + 1)) (shiftM K (K.add α (K.mul c β))
      (fun a b => K.add (kl K (n + 1) M a b) (K.mul c (kr K (n + 1) N a b)))) = K.zero := by
  have hpos : (n + 1) * (m + 1) = (n * m + n + m) + 1 := by lib_nat
  have h1 := kl_eig K (n + 1) (m + 1) (Nat.succ_pos n) M u w α hM
  have h2 := eig_scal K _ _ c β _ (kr_eig K (n + 1) (m + 1) (Nat.succ_pos n) N u w β hN)
  rw [hpos] at h1 h2 ⊢
  exact det_add K _ _ _ α (K.mul c β) (vv K (n + 1) u w) h1 h2 (vv_zero K (n + 1) (Nat.succ_pos n) u w hu hw)

/-- **α − β is a root of det(xI − (M ⊗ I − I ⊗ N)).** -/
theorem det_diff_alg (n m : Nat) (M N : Nat → Nat → R) (u w : Nat → R) (α β : R)
    (hM : ∀ i, i < m + 1 → mv K (m + 1) M u i = K.mul α (u i)) (hN : ∀ j, j < n + 1 → mv K (n + 1) N w j = K.mul β (w j))
    (hu : u 0 = K.one) (hw : w 0 = K.one) :
    det K ((n + 1) * (m + 1)) (shiftM K (K.add α (K.neg β))
      (fun a b => K.add (kl K (n + 1) M a b) (K.neg (kr K (n + 1) N a b)))) = K.zero := by
  have hpos : (n + 1) * (m + 1) = (n * m + n + m) + 1 := by lib_nat
  have h1 := kl_eig K (n + 1) (m + 1) (Nat.succ_pos n) M u w α hM
  have h2 := eig_neg K _ _ β _ (kr_eig K (n + 1) (m + 1) (Nat.succ_pos n) N u w β hN)
  rw [hpos] at h1 h2 ⊢
  exact det_add K _ _ _ α (K.neg β) (vv K (n + 1) u w) h1 h2 (vv_zero K (n + 1) (Nat.succ_pos n) u w hu hw)

end LibDetEigOps

#print axioms LibDetEigOps.mv_scal
#print axioms LibDetEigOps.eig_scal
#print axioms LibDetEigOps.eig_neg
#print axioms LibDetEigOps.eig_poly
#print axioms LibDetEigOps.det_poly
#print axioms LibDetEigOps.det_lin_alg
#print axioms LibDetEigOps.det_diff_alg
