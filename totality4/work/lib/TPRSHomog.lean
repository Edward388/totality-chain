/-
  lib/TPRSHomog.lean — T46 shared library, cycle 766 (G678): Dirichlet coefficients of the Rankin–Selberg local factor (triangularizable case).

    hseq_ext       h agrees if t_i agree for i < n
    pq_big         fl(P⊗P')·fl(Q⊗Q') = I       (within size)
    conj_big       fl(P⊗P')·fl(A⊗B)·fl(Q⊗Q') = fl(PAQ ⊗ P'BQ')
    coeff_inv_rs   [X^k] det(I − X·fl(A⊗B))⁻¹ = h_k(t_iu_j)   (PAQ, P'BQ' upper triangular, any n, m, k ≤ N)
  Lean 4 core only, no axioms.
-/
import lib.TPHomog

namespace LibTPRSHomog
open DetChain LibRing LibSum LibDet LibMat LibKron LibKronDetGen LibDivModOwn LibNewton LibTPoly LibTPChar LibTPInv

variable {R : Type} (K : CRing R)

theorem hseq_ext : ∀ (n : Nat) (t t' : Nat → R), (∀ i, i < n → t i = t' i) → ∀ k,
    LibTPHomog.hseq K t n k = LibTPHomog.hseq K t' n k
  | 0, _, _, _, _ => rfl
  | n + 1, t, t', h, k => by
    show cv K (pw K (t 0)) (LibTPHomog.hseq K (fun i => t (i + 1)) n) k = cv K (pw K (t' 0)) (LibTPHomog.hseq K (fun i => t' (i + 1)) n) k
    rw [h 0 (Nat.zero_lt_succ n)]
    exact cv_ext K k _ _ _ _ (fun _ => rfl) (hseq_ext n _ _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

theorem pq_big (n' m' : Nat) (P Q P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
    (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j)
    (p q : Nat) (hp : p < (m' + 1) * (n' + 1)) (hq : q < (m' + 1) * (n' + 1)) :
    mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K P P')) (fl (m' + 1) (kron K Q Q')) p q = idM K p q := by
  rw [LibKronSim.flk_mul]
  have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
  have ⟨hq1, hq2⟩ := LibKronSim.rng2 n' m' q hq
  show K.mul (mmul (toSemi K) (n' + 1) P Q (dm (m' + 1) p).1 (dm (m' + 1) q).1)
    (mmul (toSemi K) (m' + 1) P' Q' (dm (m' + 1) p).2 (dm (m' + 1) q).2) = _
  rw [hPQ _ _ hp1 hq1, hPQ' _ _ hp2 hq2, LibKronEuler.id_split K m' p q]

theorem conj_big (n' m' : Nat) (A P Q B P' Q' : Nat → Nat → R) (p q : Nat) :
    mmul (toSemi K) ((m' + 1) * (n' + 1)) (mmul (toSemi K) ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K P P')) (fl (m' + 1) (kron K A B)))
        (fl (m' + 1) (kron K Q Q')) p q
      = fl (m' + 1) (kron K (mmul (toSemi K) (n' + 1) (mmul (toSemi K) (n' + 1) P A) Q)
          (mmul (toSemi K) (m' + 1) (mmul (toSemi K) (m' + 1) P' B) Q')) p q :=
  (LibAdj.mmul_congr_l K _ _ (fl (m' + 1) (kron K (mmul (toSemi K) (n' + 1) P A) (mmul (toSemi K) (m' + 1) P' B))) _ p q
    (fun l _ => LibKronSim.flk_mul K n' m' P P' A B p l)).trans (LibKronSim.flk_mul K n' m' _ _ Q Q' p q)

/-- **RS Dirichlet coefficients: [X^k] det(I − X·(A⊗B))⁻¹ = h_k(t_iu_j).** -/
theorem coeff_inv_rs (N n' m' k : Nat) (hk : k ≤ N) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n' + 1 → LibCharTrz.cj K (n' + 1) P A Q i j = K.zero)
    (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j)
    (hU : ∀ i j, j < i → i < m' + 1 → LibCharTrz.cj K (m' + 1) P' B Q' i j = K.zero) :
    coeff K N (tinv K N (det (tpR K N) ((m' + 1) * (n' + 1))
        (LibEulerSum.imx (tpR K N) (fun i j => iota K N (fl (m' + 1) (kron K A B) i j)) (X K N)))) k
      = LibTPHomog.hseq K (LibRSDiag.γ K (m' + 1) (fun i => LibCharTrz.cj K (n' + 1) P A Q i i)
          (fun j => LibCharTrz.cj K (m' + 1) P' B Q' j j)) ((m' + 1) * (n' + 1)) k := by
  have hbig : ∀ p q, q < p → p < (m' + 1) * (n' + 1) →
      LibCharTrz.cj K ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K P P')) (fl (m' + 1) (kron K A B)) (fl (m' + 1) (kron K Q Q')) p q = K.zero := by
    intro p q hqp hp
    have hq := Nat.lt_trans hqp hp
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
    refine (conj_big K n' m' A P Q B P' Q' p q).trans ?_
    have e : fl (m' + 1) (kron K (LibCharTrz.cj K (n' + 1) P A Q) (LibCharTrz.cj K (m' + 1) P' B Q')) p q
        = fl (m' + 1) (kron K (LibCharTrz.mk K (LibCharTrz.cj K (n' + 1) P A Q)) (LibCharTrz.mk K (LibCharTrz.cj K (m' + 1) P' B Q'))) p q := by
      show K.mul (LibCharTrz.cj K (n' + 1) P A Q (dm (m' + 1) p).1 (dm (m' + 1) q).1) (LibCharTrz.cj K (m' + 1) P' B Q' (dm (m' + 1) p).2 (dm (m' + 1) q).2)
        = K.mul (LibCharTrz.mk K _ (dm (m' + 1) p).1 (dm (m' + 1) q).1) (LibCharTrz.mk K _ (dm (m' + 1) p).2 (dm (m' + 1) q).2)
      rw [LibCharTrz.mk_eq K _ _ hT _ _ hp1, LibCharTrz.mk_eq K _ _ hU _ _ hp2]
    exact e.trans (LibKronCoef.kron_upper K m' _ _ (LibCharTrz.mk_low K _) (LibCharTrz.mk_low K _) p q hqp)
  rw [LibTPHomog.coeff_inv_det K N _ k hk _ _ _ (pq_big K n' m' P Q P' Q' hPQ hPQ') hbig]
  apply hseq_ext; intro p hp
  exact conj_big K n' m' A P Q B P' Q' p p

end LibTPRSHomog

#print axioms LibTPRSHomog.coeff_inv_rs

#print axioms LibTPRSHomog.hseq_ext
#print axioms LibTPRSHomog.pq_big
#print axioms LibTPRSHomog.conj_big
