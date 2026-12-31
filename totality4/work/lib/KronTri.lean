/-
  lib/KronTri.lean — T46 shared library, cycle 523 (G188): tensor local factor of upper triangular matrices.

  Any commutative ring, T (n×n), U (m×m, m = m'+1) upper triangular:
    prodN_add / prodN_ext / prodN_flat   splitting, congruence and flattening of products (Π_{p<n·m} g p = Π_a Π_b g(a·m + b))
    fl_tri          flattened T⊗U is also upper triangular (lexicographic order)
    kron_tri_euler  det(I − x·fl(T⊗U)) = Π_{a<n} Π_{b<m} (1 − T_aa U_bb x)
  (Upper triangularity of the flattening, for TriEuler; Rankin–Selberg local factor of Borel-form Satake matrices.)
  Lean 4 core only, no axioms.
-/
import lib.TracePow4d

namespace LibKronTri
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibDivModOwn LibTriEuler

variable {R : Type} (K : CRing R)

theorem prodN_add (g : Nat → R) (N : Nat) : ∀ M, prodN K g (N + M) = K.mul (prodN K g N) (prodN K (fun k => g (N + k)) M)
  | 0 => by show prodN K g N = K.mul (prodN K g N) K.one; lib_ring
  | M + 1 => by
    show prodN K g ((N + M) + 1) = _
    rw [prodN_last, prodN_add g N M, prodN_last K M (fun k => g (N + k))]
    show K.mul (K.mul (prodN K g N) (prodN K (fun k => g (N + k)) M)) (g (N + M))
      = K.mul (prodN K g N) (K.mul (prodN K (fun k => g (N + k)) M) (g (N + M)))
    generalize prodN K g N = a; generalize prodN K (fun k => g (N + k)) M = b; lib_ring

theorem prodN_ext : ∀ (N : Nat) (f g : Nat → R), (∀ i, i < N → f i = g i) → prodN K f N = prodN K g N
  | 0, _, _, _ => rfl
  | N + 1, f, g, h => by
    show K.mul (f 0) (prodN K (fun k => f (k + 1)) N) = K.mul (g 0) (prodN K (fun k => g (k + 1)) N)
    rw [h 0 (Nat.zero_lt_succ N), prodN_ext N (fun k => f (k + 1)) (fun k => g (k + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem prodN_flat (g : Nat → R) (m : Nat) : ∀ n,
    prodN K g (n * m) = prodN K (fun a => prodN K (fun b => g (a * m + b)) m) n
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
    rw [Nat.succ_mul, prodN_add, prodN_flat g m n, prodN_last K n (fun a => prodN K (fun b => g (a * m + b)) m)]

theorem fl_tri (n m' : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n → T i j = K.zero) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) :
    ∀ p q, q < p → p < n * (m' + 1) → fl (m' + 1) (kron K T U) p q = K.zero := by
  intro p q hqp hp
  have ⟨hp1, hp2⟩ := dm_inv m' p
  have ⟨hq1, hq2⟩ := dm_inv m' q
  have ha : (dm (m' + 1) p).1 < n := dm_lt m' n p hp
  show K.mul (T (dm (m' + 1) p).1 (dm (m' + 1) q).1) (U (dm (m' + 1) p).2 (dm (m' + 1) q).2) = K.zero
  generalize (dm (m' + 1) p).1 = a at hp1 ha ⊢
  generalize (dm (m' + 1) p).2 = b at hp1 hp2 ⊢
  generalize (dm (m' + 1) q).1 = a' at hq1 ⊢
  generalize (dm (m' + 1) q).2 = b' at hq1 hq2 ⊢
  subst hp1; subst hq1
  cases Nat.decLt a' a with
  | isTrue h => rw [hT a a' h ha]; lib_ring
  | isFalse h =>
    cases Nat.decLt a a' with
    | isTrue h2 =>
      exfalso
      have e1 : a * (m' + 1) + b < (a + 1) * (m' + 1) := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hp2 _
      have e2 : (a + 1) * (m' + 1) ≤ a' * (m' + 1) + b' :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h2)) (Nat.le_add_right _ _)
      exact Nat.lt_irrefl _ (Nat.lt_trans hqp (Nat.lt_of_lt_of_le e1 e2))
    | isFalse h2 =>
      have e : a' = a := Nat.le_antisymm (Nat.le_of_not_lt h2) (Nat.le_of_not_lt h)
      subst e
      rw [hU b b' (Nat.lt_of_add_lt_add_left hqp) hp2]; lib_ring

/-- **L(T⊗U) = Π_{a,b}(1 − T_aa U_bb x)** (T, U upper triangular). -/
theorem kron_tri_euler (n m' : Nat) (T U : Nat → Nat → R) (x : R)
    (hT : ∀ i j, j < i → i < n → T i j = K.zero) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) :
    det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K T U)) x)
      = prodN K (fun a => prodN K (fun b => K.add K.one (K.neg (K.mul (K.mul (T a a) (U b b)) x))) (m' + 1)) n := by
  rw [tri_euler K _ x _ (fl_tri K n m' T U hT hU), prodN_flat]
  refine prodN_ext K n _ _ (fun a _ => prodN_ext K (m' + 1) _ _ (fun b hb => ?_))
  show K.add K.one (K.neg (K.mul (K.mul (T (dm (m' + 1) (a * (m' + 1) + b)).1 (dm (m' + 1) (a * (m' + 1) + b)).1)
    (U (dm (m' + 1) (a * (m' + 1) + b)).2 (dm (m' + 1) (a * (m' + 1) + b)).2)) x)) = _
  rw [dm_spec m' a b hb]

end LibKronTri

#print axioms LibKronTri.prodN_flat
#print axioms LibKronTri.fl_tri
#print axioms LibKronTri.kron_tri_euler

#print axioms LibKronTri.prodN_add
#print axioms LibKronTri.prodN_ext
