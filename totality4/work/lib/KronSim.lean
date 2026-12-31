/-
  lib/KronSim.lean — T46 shared library, cycle 495 (G153, G154): similarity invariance of tensor local factors and diagonalizable Rankin–Selberg.

  Any commutative ring, A, P, Q (n×n), B, P', Q' (m×m), n = n'+1, m = m'+1, N = m·n, flattening fl (m'+1):
    flk_mul      fl(X⊗Y)·fl(Z⊗W) = fl(XZ ⊗ YW)
    sim_tensor   PQ = I, P'Q' = I ⇒ det(I − x fl(PAQ ⊗ P'BQ')) = det(I − x fl(A⊗B))           (G153)
    rs_diag_gen  PAQ = diag α, P'BQ' = diag β (within range) ⇒ det(I − x fl(A⊗B)) = Π_p (1 − α_{i(p)}β_{j(p)} x)   (G154)
  Lean 4 core only, no axioms.
-/
import lib.SatakeForms

namespace LibKronSim
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibDivModOwn LibKronDetGen LibEulerSum LibCircDet

variable {R : Type} (K : CRing R) (n' m' : Nat)

theorem flk_mul (X Y Z W : Nat → Nat → R) (p q : Nat) :
    mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K X Y)) (fl (m' + 1) (kron K Z W)) p q
      = fl (m' + 1) (kron K (mmul (toSemi K) (n' + 1) X Z) (mmul (toSemi K) (m' + 1) Y W)) p q :=
  (fl_mul K n' m' (kron K X Y) (kron K Z W) p q).trans (mixed K (n' + 1) (m' + 1) X Y Z W _ _ _ _)

theorem rng2 (p : Nat) (hp : p < (m' + 1) * (n' + 1)) : (dm (m' + 1) p).1 < n' + 1 ∧ (dm (m' + 1) p).2 < m' + 1 :=
  ⟨dm_lt m' (n' + 1) p (by rw [Nat.mul_comm]; exact hp), (dm_inv m' p).2⟩

variable (A P Q B P' Q' : Nat → Nat → R)
  (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
  (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j)

include hPQ hPQ' in
/-- **det(I − x fl(PAQ ⊗ P'BQ')) = det(I − x fl(A⊗B)).** -/
theorem sim_tensor (x : R) :
    det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K (mmul (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) P A) Q)
        (mmul (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) P' B) Q'))) x)
      = det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K A B)) x) := by
  have h1 : ∀ p q, p < (m' + 1) * (n' + 1) → q < (m' + 1) * (n' + 1) →
      mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K P P')) (fl (m' + 1) (kron K Q Q')) p q = idM K p q := by
    intro p q hp hq
    rw [flk_mul]
    have ⟨hp1, hp2⟩ := rng2 n' m' p hp
    have ⟨hq1, hq2⟩ := rng2 n' m' q hq
    show K.mul (mmul (toSemi K) (n' + 1) P Q (dm (m' + 1) p).1 (dm (m' + 1) q).1)
      (mmul (toSemi K) (m' + 1) P' Q' (dm (m' + 1) p).2 (dm (m' + 1) q).2) = _
    rw [hPQ _ _ hp1 hq1, hPQ' _ _ hp2 hq2, LibKronEuler.id_split K m' p q]
  rw [← LibSimInv.det_sim K _ (fl (m' + 1) (kron K P P')) (fl (m' + 1) (kron K A B)) (fl (m' + 1) (kron K Q Q')) x h1]
  apply det_ext K _; intro p q _ _
  show K.add (idM K p q) (K.neg (K.mul x (fl (m' + 1) _ p q))) = K.add (idM K p q) (K.neg (K.mul x (mmul (toSemi K) _ _ _ p q)))
  rw [show mmul (toSemi K) ((m' + 1) * (n' + 1)) (mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K P P')) (fl (m' + 1) (kron K A B)))
        (fl (m' + 1) (kron K Q Q')) p q
      = fl (m' + 1) (kron K (mmul (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) P A) Q)
          (mmul (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) P' B) Q')) p q from
    (LibAdj.mmul_congr_l K _ _ (fl (m' + 1) (kron K (mmul (toSemi K) (n' + 1) P A) (mmul (toSemi K) (m' + 1) P' B))) _ p q
      (fun l _ => flk_mul K n' m' P P' A B p l)).trans (flk_mul K n' m' _ _ Q Q' p q)]

include hPQ hPQ' in
/-- **PAQ = diag α, P'BQ' = diag β ⇒ det(I − x fl(A⊗B)) = Π_p(1 − α_{i(p)}β_{j(p)}x).** -/
theorem rs_diag_gen (α β : Nat → R)
    (hD : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) P A) Q i j = dg K α i j)
    (hD' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) P' B) Q' i j = dg K β i j) (x : R) :
    det K ((m' + 1) * (n' + 1)) (imx K (fl (m' + 1) (kron K A B)) x)
      = prodN K (fun p => K.add K.one (K.neg (K.mul (LibRSDiag.γ K (m' + 1) α β p) x))) ((m' + 1) * (n' + 1)) := by
  rw [← sim_tensor K n' m' A P Q B P' Q' hPQ hPQ' x, ← LibRSDiag.rs_euler K n' m' α β x]
  apply det_ext K _; intro p q hp hq
  have ⟨hp1, hp2⟩ := rng2 n' m' p hp
  have ⟨hq1, hq2⟩ := rng2 n' m' q hq
  show K.add (idM K p q) (K.neg (K.mul x (K.mul (mmul (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) P A) Q (dm (m' + 1) p).1 (dm (m' + 1) q).1)
      (mmul (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) P' B) Q' (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
    = K.add (idM K p q) (K.neg (K.mul x (K.mul (dg K α (dm (m' + 1) p).1 (dm (m' + 1) q).1) (dg K β (dm (m' + 1) p).2 (dm (m' + 1) q).2))))
  rw [hD _ _ hp1 hq1, hD' _ _ hp2 hq2]

end LibKronSim

#print axioms LibKronSim.flk_mul
#print axioms LibKronSim.sim_tensor
#print axioms LibKronSim.rs_diag_gen

#print axioms LibKronSim.rng2
