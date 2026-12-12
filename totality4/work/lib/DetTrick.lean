/-
  lib/DetTrick.lean — T46 shared library: the determinant trick over any commutative ring (integrality: an element
  acting on a finite vector with first entry 1 is a root of det(xI − M); agent1 LGL TowerExists, zero tests of
  sums and products of algebraic elements).
    idM_symm      [j = i] = [i = j]
    sum_idM       Σ_j [j = i] v_j = v_i   (i < n)
    det_kill      B v = 0  ⇒  det B · v_i = 0
    det_trick     M v = γ v  ⇒  det(γI − M) · v_i = 0;  with v_0 = 1: det(γI − M) = 0
    det_trick_nzd v_i not a zero divisor (instead of 1)
    eig_add, eig_mul   M v = α v, N v = β v  ⇒  (M + N) v = (α + β) v,  (M N) v = α β v
    det_add, det_mul_eig   hence det((α + β)I − (M + N)) = 0 and det(αβ I − MN) = 0 when v_0 = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Adjugate

namespace LibDetTrick
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibAdj

variable {R : Type} (K : CRing R)

/-- matrix times vector, (B v)_j = Σ_k B_jk v_k. -/
def mv (n : Nat) (B : Nat → Nat → R) (v : Nat → R) (j : Nat) : R := sum (toSemi K) (fun k => K.mul (B j k) (v k)) (rng n)

theorem idM_symm (i j : Nat) : idM K j i = idM K i j := by
  show indK (toSemi K) (decide (j = i)) = indK (toSemi K) (decide (i = j))
  cases Nat.decEq i j with
  | isTrue e => rw [e]
  | isFalse e => rw [decide_eq_false e, decide_eq_false (fun h => e h.symm)]

theorem sum_idM (n : Nat) (v : Nat → R) (i : Nat) (hi : i < n) :
    sum (toSemi K) (fun j => K.mul (idM K i j) (v j)) (rng n) = v i :=
  mmul_ident_l (toSemi K) n (fun k _ => v k) hi 0

theorem sum_zero_mul (n : Nat) (f : Nat → R) : sum (toSemi K) (fun j => K.mul (f j) K.zero) (rng n) = K.zero :=
  (sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by lib_ring) _).trans (sum_zero (toSemi K) _)

/-- **B v = 0 ⇒ det B · v_i = 0.** -/
theorem det_kill (n : Nat) (B : Nat → Nat → R) (v : Nat → R) (hB : ∀ j, j < n → mv K n B v j = K.zero)
    (i : Nat) (hi : i < n) : K.mul (det K n B) (v i) = K.zero := by
  have h1 := mmul_assoc (toSemi K) n (adjL K n B) B (fun k _ => v k) i 0
  have hr : mmul (toSemi K) n (adjL K n B) (mmul (toSemi K) n B (fun k _ => v k)) i 0 = K.zero :=
    (mmul_congr_r K n (adjL K n B) _ (fun _ _ => K.zero) i 0 (fun j hj => hB j hj)).trans (sum_zero_mul K n _)
  have hl : mmul (toSemi K) n (mmul (toSemi K) n (adjL K n B) B) (fun k _ => v k) i 0 = K.mul (det K n B) (v i) := by
    refine (mmul_congr_l K n (mmul (toSemi K) n (adjL K n B) B) (fun a b => K.mul (det K n B) (idM K a b))
      (fun k _ => v k) i 0 (fun j hj => ?_)).trans ?_
    · rw [adjL_left K n B i j hi hj, idM_symm]; lib_ring
    show sum (toSemi K) (fun j => K.mul (K.mul (det K n B) (idM K i j)) (v j)) (rng n) = _
    rw [← sum_idM K n v i hi]
    exact (sum_ext (toSemi K) _ (fun j => K.mul (det K n B) (K.mul (idM K i j) (v j))) (fun j => by lib_ring) _).trans
      (mul_sum (toSemi K) (det K n B) (fun j => K.mul (idM K i j) (v j)) _).symm
  rw [← hl, h1, hr]

/-- γI − M. -/
def shiftM (γ : R) (M : Nat → Nat → R) : Nat → Nat → R := fun j k => K.add (K.mul γ (idM K j k)) (K.neg (M j k))

/-- **M v = γ v ⇒ det(γI − M) · v_i = 0.** -/
theorem det_trick (n : Nat) (M : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hM : ∀ j, j < n → mv K n M v j = K.mul γ (v j)) (i : Nat) (hi : i < n) :
    K.mul (det K n (shiftM K γ M)) (v i) = K.zero := by
  refine det_kill K n _ v (fun j hj => ?_) i hi
  show sum (toSemi K) (fun k => K.mul (K.add (K.mul γ (idM K j k)) (K.neg (M j k))) (v k)) (rng n) = K.zero
  refine (sum_ext (toSemi K) _ (fun k => K.add (K.mul γ (K.mul (idM K j k) (v k))) (K.neg (K.mul (M j k) (v k))))
      (fun k => by lib_ring) _).trans ?_
  refine (sum_add (toSemi K) (fun k => K.mul γ (K.mul (idM K j k) (v k))) (fun k => K.neg (K.mul (M j k) (v k))) _).trans ?_
  have a1 : sum (toSemi K) (fun k => K.mul γ (K.mul (idM K j k) (v k))) (rng n) = K.mul γ (v j) :=
    (mul_sum (toSemi K) γ (fun k => K.mul (idM K j k) (v k)) _).symm.trans (congrArg (K.mul γ) (sum_idM K n v j hj))
  have a2 : sum (toSemi K) (fun k => K.neg (K.mul (M j k) (v k))) (rng n) = K.neg (K.mul γ (v j)) :=
    (sum_neg K (fun k => K.mul (M j k) (v k)) _).trans (congrArg K.neg (hM j hj))
  show K.add (sum (toSemi K) (fun k => K.mul γ (K.mul (idM K j k) (v k))) (rng n)) (sum (toSemi K) (fun k => K.neg (K.mul (M j k) (v k))) (rng n)) = K.zero
  rw [a1, a2]; lib_ring

/-- **with v_0 = 1: det(γI − M) = 0.** -/
theorem det_trick_one (n : Nat) (M : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hM : ∀ j, j < n + 1 → mv K (n + 1) M v j = K.mul γ (v j)) (h0 : v 0 = K.one) :
    det K (n + 1) (shiftM K γ M) = K.zero := by
  have h := det_trick K (n + 1) M γ v hM 0 (Nat.succ_pos n)
  rw [h0] at h
  have e : det K (n + 1) (shiftM K γ M) = K.mul (det K (n + 1) (shiftM K γ M)) K.one := by lib_ring
  rw [e, h]

/-- **v_i not a zero divisor: det(γI − M) = 0.** -/
theorem det_trick_nzd (n : Nat) (M : Nat → Nat → R) (γ : R) (v : Nat → R)
    (hM : ∀ j, j < n → mv K n M v j = K.mul γ (v j)) (i : Nat) (hi : i < n)
    (hv : ∀ a, K.mul a (v i) = K.zero → a = K.zero) : det K n (shiftM K γ M) = K.zero :=
  hv _ (det_trick K n M γ v hM i hi)

theorem eig_add (n : Nat) (M N : Nat → Nat → R) (α β : R) (v : Nat → R)
    (hM : ∀ j, j < n → mv K n M v j = K.mul α (v j)) (hN : ∀ j, j < n → mv K n N v j = K.mul β (v j)) :
    ∀ j, j < n → mv K n (fun a b => K.add (M a b) (N a b)) v j = K.mul (K.add α β) (v j) := by
  intro j hj
  show sum (toSemi K) (fun k => K.mul (K.add (M j k) (N j k)) (v k)) (rng n) = _
  refine (sum_ext (toSemi K) _ (fun k => K.add (K.mul (M j k) (v k)) (K.mul (N j k) (v k))) (fun k => by lib_ring) _).trans ?_
  refine (sum_add (toSemi K) (fun k => K.mul (M j k) (v k)) (fun k => K.mul (N j k) (v k)) _).trans ?_
  show K.add (sum (toSemi K) (fun k => K.mul (M j k) (v k)) (rng n)) (sum (toSemi K) (fun k => K.mul (N j k) (v k)) (rng n)) = _
  have h1 : sum (toSemi K) (fun k => K.mul (M j k) (v k)) (rng n) = K.mul α (v j) := hM j hj
  have h2 : sum (toSemi K) (fun k => K.mul (N j k) (v k)) (rng n) = K.mul β (v j) := hN j hj
  rw [h1, h2]; lib_ring

theorem eig_mul (n : Nat) (M N : Nat → Nat → R) (α β : R) (v : Nat → R)
    (hM : ∀ j, j < n → mv K n M v j = K.mul α (v j)) (hN : ∀ j, j < n → mv K n N v j = K.mul β (v j)) :
    ∀ j, j < n → mv K n (mmul (toSemi K) n M N) v j = K.mul (K.mul α β) (v j) := by
  intro j hj
  have h1 := mmul_assoc (toSemi K) n M N (fun k _ => v k) j 0
  have h2 : mmul (toSemi K) n M (mmul (toSemi K) n N (fun k _ => v k)) j 0
      = mmul (toSemi K) n M (fun k _ => K.mul β (v k)) j 0 :=
    mmul_congr_r K n M _ _ j 0 (fun k hk => hN k hk)
  have h3 : mmul (toSemi K) n M (fun k _ => K.mul β (v k)) j 0 = K.mul β (mv K n M v j) := by
    show sum (toSemi K) (fun k => K.mul (M j k) (K.mul β (v k))) (rng n) = K.mul β (sum (toSemi K) (fun k => K.mul (M j k) (v k)) (rng n))
    exact (sum_ext (toSemi K) _ (fun k => K.mul β (K.mul (M j k) (v k))) (fun k => by lib_ring) _).trans
      (mul_sum (toSemi K) β (fun k => K.mul (M j k) (v k)) _).symm
  show mmul (toSemi K) n (mmul (toSemi K) n M N) (fun k _ => v k) j 0 = _
  rw [h1, h2, h3, hM j hj]; lib_ring

/-- **α + β is a root of det(xI − (M + N)).** -/
theorem det_add (n : Nat) (M N : Nat → Nat → R) (α β : R) (v : Nat → R)
    (hM : ∀ j, j < n + 1 → mv K (n + 1) M v j = K.mul α (v j)) (hN : ∀ j, j < n + 1 → mv K (n + 1) N v j = K.mul β (v j))
    (h0 : v 0 = K.one) : det K (n + 1) (shiftM K (K.add α β) (fun a b => K.add (M a b) (N a b))) = K.zero :=
  det_trick_one K n _ _ v (eig_add K (n + 1) M N α β v hM hN) h0

/-- **α β is a root of det(xI − M N).** -/
theorem det_mul_eig (n : Nat) (M N : Nat → Nat → R) (α β : R) (v : Nat → R)
    (hM : ∀ j, j < n + 1 → mv K (n + 1) M v j = K.mul α (v j)) (hN : ∀ j, j < n + 1 → mv K (n + 1) N v j = K.mul β (v j))
    (h0 : v 0 = K.one) : det K (n + 1) (shiftM K (K.mul α β) (mmul (toSemi K) (n + 1) M N)) = K.zero :=
  det_trick_one K n _ _ v (eig_mul K (n + 1) M N α β v hM hN) h0

end LibDetTrick

#print axioms LibDetTrick.idM_symm
#print axioms LibDetTrick.sum_idM
#print axioms LibDetTrick.sum_zero_mul
#print axioms LibDetTrick.det_kill
#print axioms LibDetTrick.det_trick
#print axioms LibDetTrick.det_trick_one
#print axioms LibDetTrick.det_trick_nzd
#print axioms LibDetTrick.eig_add
#print axioms LibDetTrick.eig_mul
#print axioms LibDetTrick.det_add
#print axioms LibDetTrick.det_mul_eig
