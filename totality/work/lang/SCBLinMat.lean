/-
  lang/SCBLinMat — SC_MAP step S11-B1 tool (operators as matrices): a linear operator X on vectors Nat → R (Lin1 of
  lang/SCBLag) that is local to the first n coordinates (Loc: X v k for k < n depends only on v below n) is the action
  of its matrix matOf X (j, k) = X(e_j)_k:
      X v k = Σ_(j<n) v_j X(e_j)_k   for k < n                                (lin_trunc, lin_vm)
      act n δ (matOf X) v k = X v k  for k < n, δ = matOf id                   (act_matOf)
  so such an X "acts like" the correspondence with Künneth matrix matOf X in the sense of lang/SCBDef.AlgOp with
  Poincaré matrix δ: the bridge from the exterior-algebra operators L, Λ, σ (local by lang/SCBExtFin) to CorrData.
    ev, matOf, trunc, Loc, ev_self, ev_lt, ev_gt, lt_succ_cases, trunc_ge, trunc_lt, trunc_zero, lin_zero, lin_trunc, lin_vm, sum_congr,
    id_lin, act_matOf
  Lean 4 core plus lang/SCBLag and lib/Sum; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBLag

namespace SCBLinMat

open DetChain LibRing LibSum SCBDef SCBLag SCKun

section
variable {R : Type} (K : CRing R)

/-- the unit vector e_j (as a function of the index). -/
def ev : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | j + 1, i + 1 => ev j i

/-- the matrix of X: (j, k) ↦ X(e_j)_k. -/
def matOf (X : (Nat → R) → Nat → R) : Nat → Nat → R := fun j k => X (ev K j) k

/-- v cut off at m: Σ_(j<m) v_j e_j. -/
def trunc (v : Nat → R) : Nat → Nat → R
  | 0 => fun _ => K.zero
  | m + 1 => fun i => K.add (trunc v m i) (K.mul (v m) (ev K m i))

/-- X is local to the first n coordinates. -/
def Loc (n : Nat) (X : (Nat → R) → Nat → R) : Prop :=
  ∀ v w : Nat → R, (∀ j, j < n → v j = w j) → ∀ k, k < n → X v k = X w k

theorem ev_self : ∀ m : Nat, ev K m m = K.one
  | 0 => rfl
  | m + 1 => ev_self m

theorem ev_lt : ∀ m i : Nat, i < m → ev K m i = K.zero
  | 0, i, h => (Nat.not_lt_zero i h).elim
  | _ + 1, 0, _ => rfl
  | m + 1, i + 1, h => ev_lt m i (Nat.lt_of_succ_lt_succ h)

theorem ev_gt : ∀ m i : Nat, m < i → ev K m i = K.zero
  | _, 0, h => (Nat.not_lt_zero _ h).elim
  | 0, _ + 1, _ => rfl
  | m + 1, i + 1, h => ev_gt m i (Nat.lt_of_succ_lt_succ h)

theorem lt_succ_cases : ∀ j n : Nat, j < n + 1 → Or (j < n) (j = n)
  | 0, 0, _ => Or.inr rfl
  | 0, n + 1, _ => Or.inl (Nat.succ_pos n)
  | j + 1, 0, h => (Nat.not_succ_le_zero j (Nat.le_of_succ_le_succ h)).elim
  | j + 1, n + 1, h =>
    match lt_succ_cases j n (Nat.lt_of_succ_lt_succ h) with
    | Or.inl a => Or.inl (Nat.succ_lt_succ a)
    | Or.inr e => Or.inr (congrArg Nat.succ e)

theorem trunc_ge (v : Nat → R) : ∀ n i : Nat, n ≤ i → trunc K v n i = K.zero
  | 0, _, _ => rfl
  | n + 1, i, h => by
    show K.add (trunc K v n i) (K.mul (v n) (ev K n i)) = K.zero
    rw [trunc_ge v n i (Nat.le_of_succ_le h), ev_gt K n i h]
    lib_ring

theorem trunc_lt (v : Nat → R) : ∀ n j : Nat, j < n → trunc K v n j = v j
  | 0, j, h => (Nat.not_lt_zero j h).elim
  | n + 1, j, h => by
    show K.add (trunc K v n j) (K.mul (v n) (ev K n j)) = v j
    exact match lt_succ_cases j n h with
    | Or.inl a => by
      rw [trunc_lt v n j a, ev_lt K n j a]
      lib_ring
    | Or.inr e => by
      rw [e, trunc_ge K v n n (Nat.le_refl n), ev_self K n]
      lib_ring

theorem trunc_zero (v : Nat → R) (i : Nat) : trunc K v 0 i = K.mul K.zero (v i) := by
  show K.zero = K.mul K.zero (v i)
  lib_ring

theorem lin_zero (X : (Nat → R) → Nat → R) (hX : Lin1 K X) (v : Nat → R) (k : Nat) :
    X (trunc K v 0) k = K.zero := by
  rw [hX.2.2 (trunc K v 0) (fun j => K.mul K.zero (v j)) (trunc_zero K v) k, hX.2.1 K.zero v k]
  lib_ring

/-- **X on a truncation is the matrix sum.** -/
theorem lin_trunc (X : (Nat → R) → Nat → R) (hX : Lin1 K X) (v : Nat → R) (k : Nat) :
    ∀ m, X (trunc K v m) k = sum (toSemi K) (fun j => K.mul (v j) (matOf K X j k)) (rng m)
  | 0 => lin_zero K X hX v k
  | m + 1 => by
    rw [sum_rng_succ (toSemi K), ← lin_trunc X hX v k m]
    have e1 := hX.2.2 (trunc K v (m + 1)) (fun j => K.add (trunc K v m j) (K.mul (v m) (ev K m j))) (fun _ => rfl) k
    have e2 := hX.1 (trunc K v m) (fun j => K.mul (v m) (ev K m j)) k
    have e3 := hX.2.1 (v m) (ev K m) k
    exact e1.trans (e2.trans (congrArg (K.add (X (trunc K v m) k)) e3))

/-- **a local linear operator is its matrix.** -/
theorem lin_vm (n : Nat) (X : (Nat → R) → Nat → R) (hX : Lin1 K X) (hL : Loc n X) (v : Nat → R) (k : Nat) (hk : k < n) :
    X v k = vm (toSemi K) n v (matOf K X) k := by
  rw [hL v (trunc K v n) (fun j hj => (trunc_lt K v n j hj).symm) k hk]
  exact lin_trunc K X hX v k n

theorem sum_congr (f g : Nat → R) : ∀ n, (∀ j, j < n → f j = g j) → sum (toSemi K) f (rng n) = sum (toSemi K) g (rng n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum_rng_succ (toSemi K), sum_rng_succ (toSemi K), sum_congr f g n (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h n (Nat.lt_succ_self n)]

theorem id_lin : Lin1 K (fun v => v) :=
  And.intro (fun _ _ _ => rfl) (And.intro (fun _ _ _ => rfl) (fun _ _ h k => h k))

/-- **act with the identity Poincaré matrix and matOf X is X, below n.** -/
theorem act_matOf (n : Nat) (X : (Nat → R) → Nat → R) (hX : Lin1 K X) (hL : Loc n X) (v : Nat → R) (k : Nat)
    (hk : k < n) : act (toSemi K) n (matOf K (fun w => w)) (matOf K X) v k = X v k := by
  have hid : ∀ j, j < n → vm (toSemi K) n v (matOf K (fun w => w)) j = v j := fun j hj =>
    (lin_vm K n (fun w => w) (id_lin K) (fun _ _ h k hk => h k hk) v j hj).symm
  show sum (toSemi K) (fun j => K.mul (vm (toSemi K) n v (matOf K (fun w => w)) j) (matOf K X j k)) (rng n) = X v k
  rw [sum_congr K (fun j => K.mul (vm (toSemi K) n v (matOf K (fun w => w)) j) (matOf K X j k))
    (fun j => K.mul (v j) (matOf K X j k)) n (fun j hj => by rw [hid j hj])]
  exact (lin_vm K n X hX hL v k hk).symm

end

end SCBLinMat

#print axioms SCBLinMat.ev
#print axioms SCBLinMat.matOf
#print axioms SCBLinMat.trunc
#print axioms SCBLinMat.Loc
#print axioms SCBLinMat.ev_self
#print axioms SCBLinMat.ev_lt
#print axioms SCBLinMat.ev_gt
#print axioms SCBLinMat.lt_succ_cases
#print axioms SCBLinMat.trunc_ge
#print axioms SCBLinMat.trunc_zero
#print axioms SCBLinMat.lin_zero
#print axioms SCBLinMat.lin_trunc
#print axioms SCBLinMat.trunc_lt
#print axioms SCBLinMat.lin_vm
#print axioms SCBLinMat.sum_congr
#print axioms SCBLinMat.id_lin
#print axioms SCBLinMat.act_matOf
