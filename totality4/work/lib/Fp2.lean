/-
  lib/Fp2.lean — T46 shared library, cycle 42: 𝔽_{p²} = 𝔽_p[√n] (n a non-residue) is a field and has an element list.

  p = 2m + 3 prime, n a non-square (∀ b, b² ≠ n; obtained from LibNonRes.nonsquare_exists), Q = LibQuad.qR (znR (k m)) n:
    norm_zero          N(x) = 0 ⇒ x = 0
    q_noZD             Q has no zero divisors
    q_inv              x ≠ 0 ⇒ x · (x̄ · N(x)⁻¹) = 1
    allQ               list of all elements (list of pairs), each element once (onehot), distinct, length p²
    unitsQ             list of nonzero elements: distinct, length p² − 1
  So LibPoly.roots_lt etc. can be used directly over 𝔽_{p²} (LANGLANDS_LOG "distinct list of the units of 𝔽_{p²}").

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadExt
import lib.Distinct
import lib.Jacobsthal

namespace LibFp2
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibQuad LibDist LibJac

variable (m : Nat) (hp : Prime1 (k m)) (n : ZN (k m)) (hn : ∀ b, (znR (k m)).mul b b ≠ n)
include hp hn

abbrev F := znR (k m)
abbrev Q := qR (znR (k m)) n

/-- N(x) = 0 ⇒ x = 0. -/
theorem norm_zero (x : ZN (k m) × ZN (k m)) (h : norm (F m) n x = (F m).zero) : x = (Q m n).zero := by
  let K := F m
  have h' : K.mul x.1 x.1 = K.mul n (K.mul x.2 x.2) := LibVieta.sub_zero_eq K _ _ h
  by_cases hv : x.2 = K.zero
  · -- u² = 0 ⇒ u = 0
    rw [hv] at h'
    have hu : K.mul x.1 x.1 = K.zero := by rw [h']; lib_ring
    have hu0 : x.1 = K.zero := by
      cases zp_noZD (k m) hp _ _ hu with
      | inl e => exact e
      | inr e => exact e
    exact pext hu0 hv
  · -- n = (u v⁻¹)² is a contradiction
    obtain ⟨vi, hvi⟩ := zp_inv (k m) hp x.2 hv
    exfalso
    apply hn (K.mul x.1 vi)
    have : K.mul (K.mul x.1 vi) (K.mul x.1 vi) = K.mul (K.mul n (K.mul x.2 x.2)) (K.mul vi vi) := by
      rw [← h']; lib_ring
    rw [this]
    lib_lc K [hvi] [K.mul n (K.add (K.mul x.2 vi) K.one)]

/-- **No zero divisors.** -/
theorem q_noZD : NoZD (Q m n) := by
  intro x y h
  let K := F m
  have hN : K.mul (norm K n x) (norm K n y) = K.zero := by
    rw [← norm_mul, h]
    show sub K (K.add (K.mul K.zero K.zero) (K.mul n (K.mul K.zero K.zero)))
      (K.mul n (K.mul (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)))) = K.zero
    lib_ring
  cases zp_noZD (k m) hp _ _ hN with
  | inl e => exact Or.inl (norm_zero m hp n hn x e)
  | inr e => exact Or.inr (norm_zero m hp n hn y e)

/-- **Inverse.** x ≠ 0 ⇒ x · (x̄ · (N x)⁻¹) = 1. -/
theorem q_inv (x : ZN (k m) × ZN (k m)) (hx : x ≠ (Q m n).zero) : ∃ y, (Q m n).mul x y = (Q m n).one := by
  let K := F m
  have hN : norm K n x ≠ K.zero := fun e => hx (norm_zero m hp n hn x e)
  obtain ⟨Ni, hNi⟩ := zp_inv (k m) hp _ hN
  refine ⟨(Q m n).mul (conj K x) (Ni, K.zero), ?_⟩
  rw [← (Q m n).mul_assoc, mul_conj]
  apply pext
  · show K.add (K.mul (norm K n x) Ni) (K.mul n (K.mul K.zero K.zero)) = K.one
    rw [hNi]; lib_ring
  · show K.add (K.mul (norm K n x) K.zero) (K.mul K.zero Ni) = K.zero
    lib_ring

omit hp hn in
theorem len_prodL {A : Type} : ∀ (ls l0 : List A),
    (LibBurnside.join (ls.map (fun x => l0.map (fun y => (x, y))))).length = ls.length * l0.length
  | [], l0 => by show 0 = 0 * l0.length; lib_nat
  | a :: ls, l0 => by
    show (l0.map (fun y => (a, y)) ++ LibBurnside.join (ls.map (fun x => l0.map (fun y => (x, y))))).length = (ls.length + 1) * l0.length
    rw [DetN.len_app', len_map'', len_prodL ls l0]; lib_nat

/-- List of all elements. -/
def allQ : List (ZN (k m) × ZN (k m)) := prodL (allZN m)

omit hp hn in
theorem onehot_allQ (z : ZN (k m) × ZN (k m)) : OneHotK natS (allQ m) z :=
  onehot_prodL natS (allZN m) (onehot_allZN m natS) z

omit hp hn in
theorem dist_allQ : LibPoly.Dist (allQ m) := onehot_dist (allQ m) (onehot_allQ m)

omit hp hn in
theorem len_allQ : (allQ m).length = (k m + 1) * (k m + 1) := by
  show (LibBurnside.join ((allZN m).map (fun x => (allZN m).map (fun y => (x, y))))).length = _
  rw [len_prodL, len_allZN m]

/-- List of nonzero elements (units). -/
def unitsQ : List (ZN (k m) × ZN (k m)) := filt (fun x => !decide (x = (Q m n).zero)) (allQ m)

omit hp hn in
theorem dist_unitsQ : LibPoly.Dist (unitsQ m n) := dist_filt _ (dist_allQ m)

omit hp hn in
theorem len_unitsQ : (unitsQ m n).length + 1 = (k m + 1) * (k m + 1) := by
  rw [← len_allQ m]
  exact len_filt_ne _ (allQ m) (onehot_allQ m _)

omit hp hn in
theorem mem_unitsQ {x : ZN (k m) × ZN (k m)} (h : x ∈ unitsQ m n) : x ≠ (Q m n).zero := by
  have := (mem_filt h).2
  intro e; rw [e, decide_eq_true rfl] at this; exact Bool.noConfusion this

end LibFp2

#print axioms LibFp2.norm_zero
#print axioms LibFp2.q_noZD
#print axioms LibFp2.q_inv
#print axioms LibFp2.dist_allQ
#print axioms LibFp2.len_allQ
#print axioms LibFp2.len_unitsQ

#print axioms LibFp2.len_prodL
#print axioms LibFp2.onehot_allQ
#print axioms LibFp2.dist_unitsQ
#print axioms LibFp2.mem_unitsQ
