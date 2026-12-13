/-
  lang/SCKron — SC_MAP step S11-B4c-1: correspondences on a product act through the Kronecker product of the
  Künneth matrices (the coordinate form of H^*(X × Y) = H^*(X) ⊗ H^*(Y) for B(X) ∧ B(Y) ⇒ B(X × Y)).
  A basis index i < n_X (m + 1) of the product stands for the pair dec m i = (a, b), a < n_X, b ≤ m, with
  i = a (m + 1) + b (dec_pair; dec is computed by counting, without division). With
      (v ⊗ w) i = v a · w b,      (A ⊗ B) i k = A a a′ · B b b′      (dec m k = (a′, b′))
  the row-vector product and the action of lang/SCKun factor:
      (v ⊗ w) · (A ⊗ B) = (v · A) ⊗ (w · B)                                                     (vm_tensor)
      act (P_X ⊗ P_Y) (κ_X ⊗ κ_Y) (v ⊗ w) = act P_X κ_X v ⊗ act P_Y κ_Y w                      (act_tensor)
  and for Künneth matrices κ_L, κ_Δ of L and the diagonal on each factor, κ_L ⊗ κ_Δ + κ_Δ ⊗ κ_L acts on v ⊗ w as
  L v ⊗ w + v ⊗ L w, the Lefschetz operator of the product polarization (act_lsum; the factor identities are
  asked below n_X and m + 1, and the conclusion holds at basis indices of the product). Signs follow the convention of
  lang/SCKun (standard bases, even-degree pairing).
    step, dec, beq_self, beq_lt, dec_inner, dec_base, dec_pair, sum_inner, sum_pair, tv, km, mul4,
    vm_tensor, act_tensor, act_lsum
  Lean 4 core plus lang/SCBDef, lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.SCBDef
import lib.Semi

namespace SCKron

open LibSemi LibSum SCKun

/-- one counting step of i ↦ (i div (m + 1), i mod (m + 1)). -/
def step (m : Nat) (p : Nat × Nat) : Nat × Nat := cond (Nat.beq p.2 m) (p.1 + 1, 0) (p.1, p.2 + 1)

/-- the pair index of i. -/
def dec (m : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 => step m (dec m i)

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_lt : ∀ b m : Nat, b < m → Nat.beq b m = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | b + 1, m + 1, h => beq_lt b m (Nat.lt_of_succ_lt_succ h)

theorem dec_inner (m a : Nat) (h0 : dec m (a * (m + 1) + 0) = (a, 0)) :
    ∀ b, b ≤ m → dec m (a * (m + 1) + b) = (a, b)
  | 0, _ => h0
  | b + 1, hb => by
    show step m (dec m (a * (m + 1) + b)) = (a, b + 1)
    rw [dec_inner m a h0 b (Nat.le_of_succ_le hb)]
    show cond (Nat.beq b m) (a + 1, 0) (a, b + 1) = (a, b + 1)
    rw [beq_lt b m hb]
    rfl

theorem dec_base (m : Nat) : ∀ a, dec m (a * (m + 1) + 0) = (a, 0)
  | 0 => congrArg (dec m) (show 0 * (m + 1) + 0 = 0 by lib_nat)
  | a + 1 => by
    rw [show (a + 1) * (m + 1) + 0 = (a * (m + 1) + m) + 1 by lib_nat]
    show step m (dec m (a * (m + 1) + m)) = (a + 1, 0)
    rw [dec_inner m a (dec_base m a) m (Nat.le_refl m)]
    show cond (Nat.beq m m) (a + 1, 0) (a, m + 1) = (a + 1, 0)
    rw [beq_self m]
    rfl

/-- **the index a (m + 1) + b decodes to (a, b)** for b ≤ m. -/
theorem dec_pair (m a b : Nat) (hb : b ≤ m) : dec m (a * (m + 1) + b) = (a, b) :=
  dec_inner m a (dec_base m a) b hb

section
variable {R : Type} (K : CSemi R)

theorem sum_inner (m a : Nat) (F : Nat × Nat → R) : ∀ c, c ≤ m + 1 →
    sum K (fun b => F (dec m (a * (m + 1) + b))) (rng c) = sum K (fun b => F (a, b)) (rng c)
  | 0, _ => rfl
  | c + 1, hc => by
    rw [sum_rng_succ, sum_rng_succ, sum_inner m a F c (Nat.le_of_succ_le hc)]
    show K.add _ (F (dec m (a * (m + 1) + c))) = K.add _ (F (a, c))
    rw [dec_pair m a c (Nat.le_of_succ_le_succ hc)]

/-- **a sum over the product basis is a double sum.** -/
theorem sum_pair (m : Nat) (F : Nat × Nat → R) : ∀ n,
    sum K (fun i => F (dec m i)) (rng (n * (m + 1)))
      = sum K (fun a => sum K (fun b => F (a, b)) (rng (m + 1))) (rng n)
  | 0 => congrArg (fun t => sum K (fun i => F (dec m i)) (rng t)) (show 0 * (m + 1) = 0 by lib_nat)
  | n + 1 => by
    rw [show (n + 1) * (m + 1) = n * (m + 1) + (m + 1) by lib_nat, sum_rng_add, sum_pair m F n,
      sum_rng_succ K (fun a => sum K (fun b => F (a, b)) (rng (m + 1))) n]
    show K.add _ (sum K (fun j => F (dec m (n * (m + 1) + j))) (rng (m + 1)))
      = K.add _ (sum K (fun b => F (n, b)) (rng (m + 1)))
    rw [sum_inner K m n F (m + 1) (Nat.le_refl _)]

/-- the tensor product of two coordinate vectors. -/
def tv (m : Nat) (v w : Nat → R) : Nat → R := fun i => K.mul (v (dec m i).1) (w (dec m i).2)

/-- the Kronecker product of two matrices. -/
def km (m : Nat) (A B : Nat → Nat → R) : Nat → Nat → R :=
  fun i k => K.mul (A (dec m i).1 (dec m k).1) (B (dec m i).2 (dec m k).2)

theorem mul4 (a b c d : R) : K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
  rw [K.mul_assoc a b (K.mul c d), ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d,
    ← K.mul_assoc a c (K.mul b d)]

/-- **(v ⊗ w) · (A ⊗ B) = (v · A) ⊗ (w · B).** -/
theorem vm_tensor (nX m : Nat) (v w : Nat → R) (A B : Nat → Nat → R) (k : Nat) :
    vm K (nX * (m + 1)) (tv K m v w) (km K m A B) k
      = K.mul (vm K nX v A (dec m k).1) (vm K (m + 1) w B (dec m k).2) := by
  refine (sum_pair K m (fun p => K.mul (K.mul (v p.1) (w p.2)) (K.mul (A p.1 (dec m k).1) (B p.2 (dec m k).2))) nX).trans ?_
  show _ = K.mul (sum K (fun a => K.mul (v a) (A a (dec m k).1)) (rng nX))
    (sum K (fun b => K.mul (w b) (B b (dec m k).2)) (rng (m + 1)))
  rw [sum_mul_sum]
  exact sum_ext K _ _ (fun a => sum_ext K _ _ (fun b => mul4 K _ _ _ _) _) _

/-- **a product correspondence acts as the tensor product of the actions.** -/
theorem act_tensor (nX m : Nat) (PX PY κX κY : Nat → Nat → R) (v w : Nat → R) (k : Nat) :
    act K (nX * (m + 1)) (km K m PX PY) (km K m κX κY) (tv K m v w) k
      = tv K m (act K nX PX κX v) (act K (m + 1) PY κY w) k := by
  have e : vm K (nX * (m + 1)) (vm K (nX * (m + 1)) (tv K m v w) (km K m PX PY)) (km K m κX κY) k
      = vm K (nX * (m + 1)) (tv K m (vm K nX v PX) (vm K (m + 1) w PY)) (km K m κX κY) k :=
    sum_ext K _ _ (fun i => by
      show K.mul (vm K (nX * (m + 1)) (tv K m v w) (km K m PX PY) i) (km K m κX κY i k)
        = K.mul (K.mul (vm K nX v PX (dec m i).1) (vm K (m + 1) w PY (dec m i).2)) (km K m κX κY i k)
      rw [vm_tensor]) (rng _)
  exact e.trans (vm_tensor K nX m _ _ κX κY k)

/-- **the Lefschetz operator of the product**: κ_L ⊗ κ_Δ + κ_Δ ⊗ κ_L acts as L v ⊗ w + v ⊗ L w. -/
theorem act_lsum (nX m : Nat) (PX PY κL1 κD1 κD2 κL2 : Nat → Nat → R) (L1 L2 : (Nat → R) → Nat → R)
    (hL1 : ∀ v k, k < nX → act K nX PX κL1 v k = L1 v k) (hD1 : ∀ v k, k < nX → act K nX PX κD1 v k = v k)
    (hD2 : ∀ w k, k < m + 1 → act K (m + 1) PY κD2 w k = w k)
    (hL2 : ∀ w k, k < m + 1 → act K (m + 1) PY κL2 w k = L2 w k)
    (v w : Nat → R) (k : Nat) (hk1 : (dec m k).1 < nX) (hk2 : (dec m k).2 < m + 1) :
    act K (nX * (m + 1)) (km K m PX PY) (SCBDef.addM K (km K m κL1 κD2) (km K m κD1 κL2)) (tv K m v w) k
      = K.add (tv K m (L1 v) w k) (tv K m v (L2 w) k) := by
  rw [SCBDef.act_add, act_tensor, act_tensor]
  show K.add (K.mul (act K nX PX κL1 v (dec m k).1) (act K (m + 1) PY κD2 w (dec m k).2))
      (K.mul (act K nX PX κD1 v (dec m k).1) (act K (m + 1) PY κL2 w (dec m k).2))
    = K.add (K.mul (L1 v (dec m k).1) (w (dec m k).2)) (K.mul (v (dec m k).1) (L2 w (dec m k).2))
  rw [hL1 v _ hk1, hD2 w _ hk2, hD1 v _ hk1, hL2 w _ hk2]

end

end SCKron

#print axioms SCKron.step
#print axioms SCKron.dec
#print axioms SCKron.beq_self
#print axioms SCKron.beq_lt
#print axioms SCKron.dec_inner
#print axioms SCKron.dec_base
#print axioms SCKron.dec_pair
#print axioms SCKron.sum_inner
#print axioms SCKron.sum_pair
#print axioms SCKron.tv
#print axioms SCKron.km
#print axioms SCKron.mul4
#print axioms SCKron.vm_tensor
#print axioms SCKron.act_tensor
#print axioms SCKron.act_lsum
