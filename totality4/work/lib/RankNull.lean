/-
  lib/RankNull.lean — T46 shared library: rank–nullity in certificate form over a commutative ring without zero divisors.
  A : R^(r+f) → R^r with pivot columns 0..r−1 (the r × r block has nonzero determinant) and f kernel vectors k_j
  in identity form on the free columns (k_j(r + i) = δ_ij). Then ker A is exactly the span of the k_j and they are
  independent: dim ker A = f = (r + f) − r.
    mvec_comb               A(Σ_j a_j k_j) = Σ_j a_j (A k_j)
    comb, comb_free         (Σ_j a_j k_j)(r + i) = a_i
    comb_ker                span k ⊆ ker A
    comb_indep              Σ_j a_j k_j = 0 ⇒ a = 0
    ker_span                x ∈ ker A ⇒ x = Σ_j x(r + j) k_j on [0, r + f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MinorIndep
import lib.SplitExact

namespace LibRankNull
open DetChain LibSemi LibSum LibLegSum LibMat LibDet LibModFin LibKronVec

variable {R : Type} (K : CRing R)

/-- Σ_{j<f} a_j k_j. -/
def comb (f : Nat) (a : Nat → R) (k : Nat → Nat → R) : Nat → R := fun c => sum (toSemi K) (fun j => K.mul (a j) (k j c)) (rng f)

theorem mvec_comb (n f : Nat) (A : Nat → Nat → R) (a : Nat → R) (k : Nat → Nat → R) (i : Nat) :
    mvec (toSemi K) n A (comb K f a k) i = sum (toSemi K) (fun j => K.mul (a j) (mvec (toSemi K) n A (k j) i)) (rng f) := by
  show sum (toSemi K) (fun c => K.mul (A i c) (sum (toSemi K) (fun j => K.mul (a j) (k j c)) (rng f))) (rng n) = _
  refine (sum_ext (toSemi K) _ (fun c => sum (toSemi K) (fun j => K.mul (A i c) (K.mul (a j) (k j c))) (rng f))
    (fun c => mul_sum (toSemi K) _ _ _) (rng n)).trans ?_
  refine (sum_swap (toSemi K) (fun c j => K.mul (A i c) (K.mul (a j) (k j c))) (rng f) (rng n)).trans ?_
  apply sum_ext (toSemi K); intro j
  refine Eq.trans ?_ (mul_sum (toSemi K) (a j) (fun c => K.mul (A i c) (k j c)) (rng n)).symm
  apply sum_ext (toSemi K); intro c
  show K.mul (A i c) (K.mul (a j) (k j c)) = K.mul (a j) (K.mul (A i c) (k j c))
  lib_ring

theorem comb_free (r f : Nat) (a : Nat → R) (k : Nat → Nat → R)
    (hk : ∀ j i, j < f → i < f → k j (r + i) = ident (toSemi K) i j) (i : Nat) (hi : i < f) :
    comb K f a k (r + i) = a i := by
  show sum (toSemi K) (fun j => K.mul (a j) (k j (r + i))) (rng f) = a i
  rw [sum_ext_mem (toSemi K) _ (fun j => K.mul (ident (toSemi K) i j) (a j)) (rng f) (fun j hj => by
    rw [hk j i (LibBinom.mem_rng hj) hi]; exact K.mul_comm _ _)]
  exact pick K f a i hi

theorem comb_ker (r f : Nat) (A : Nat → Nat → R) (k : Nat → Nat → R)
    (hker : ∀ j, j < f → Ker K r (r + f) A (k j)) (a : Nat → R) : Ker K r (r + f) A (comb K f a k) := fun i hi => by
  rw [mvec_comb, sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng f) (fun j hj => by
    show K.mul (a j) _ = K.zero
    rw [hker j (LibBinom.mem_rng hj) i hi]; lib_ring)]
  exact sum_zero (toSemi K) _

/-- **The kernel vectors are independent.** -/
theorem comb_indep (r f : Nat) (a : Nat → R) (k : Nat → Nat → R)
    (hk : ∀ j i, j < f → i < f → k j (r + i) = ident (toSemi K) i j)
    (h0 : VEq (r + f) (comb K f a k) (vzero K)) : ∀ i, i < f → a i = K.zero := fun i hi => by
  rw [← comb_free K r f a k hk i hi]
  exact h0 (r + i) (Nat.add_lt_add_left hi r)

/-- **Rank–nullity: the kernel is spanned by the k_j.** -/
theorem ker_span (hz : NoZD K) (r f : Nat) (A : Nat → Nat → R) (k : Nat → Nat → R)
    (hd : det K r (fun i c => A c i) ≠ K.zero)
    (hk : ∀ j i, j < f → i < f → k j (r + i) = ident (toSemi K) i j)
    (hker : ∀ j, j < f → Ker K r (r + f) A (k j))
    (x : Nat → R) (hx : Ker K r (r + f) A x) :
    VEq (r + f) x (comb K f (fun j => x (r + j)) k) := by
  let y : Nat → R := vadd K x (vneg K (comb K f (fun j => x (r + j)) k))
  have hy : Ker K r (r + f) A y := sub_sub K (ker_sub K r (r + f) A) _ _ hx (comb_ker K r f A k hker _)
  have yfree : ∀ i, i < f → y (r + i) = K.zero := fun i hi => by
    show K.add (x (r + i)) (K.neg (comb K f (fun j => x (r + j)) k (r + i))) = K.zero
    rw [comb_free K r f _ k hk i hi]; lib_ring
  have rel : ∀ i, i < r → sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r) = K.zero := fun i hi => by
    have t := hy i hi
    have sp : mvec (toSemi K) (r + f) A y i = K.add (sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r)) K.zero := by
      show sum (toSemi K) (fun c => K.mul (A i c) (y c)) (rng (r + f)) = _
      rw [sum_rng_add (toSemi K)]
      have z : sum (toSemi K) (fun j => K.mul (A i (r + j)) (y (r + j))) (rng f) = K.zero := by
        rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng f) (fun j hj => by
          show K.mul (A i (r + j)) (y (r + j)) = K.zero
          rw [yfree j (LibBinom.mem_rng hj)]; lib_ring)]
        exact sum_zero (toSemi K) _
      rw [z]
      have e : sum (toSemi K) (fun c => K.mul (A i c) (y c)) (rng r) = sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r) :=
        sum_ext (toSemi K) _ _ (fun c => K.mul_comm _ _) (rng r)
      rw [e]; rfl
    rw [sp] at t
    have q : K.add (sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r)) K.zero
        = sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r) := by lib_ring
    rw [q] at t; exact t
  have ypiv := LibMinorIndep.cols_indep K hz r A y hd rel
  intro c hc
  have yc : y c = K.zero := by
    cases Nat.lt_or_ge c r with
    | inl hl => exact ypiv c hl
    | inr hg =>
      obtain ⟨i, hi⟩ := Nat.le.dest hg
      have hif : i < f := by
        have : r + i < r + f := by rw [hi]; exact hc
        exact Nat.lt_of_add_lt_add_left this
      rw [← hi]; exact yfree i hif
  have q : x c = K.add (y c) (comb K f (fun j => x (r + j)) k c) := by
    show _ = K.add (K.add (x c) (K.neg (comb K f (fun j => x (r + j)) k c))) _
    lib_ring
  rw [q, yc]; lib_ring

end LibRankNull

#print axioms LibRankNull.mvec_comb
#print axioms LibRankNull.comb_free
#print axioms LibRankNull.comb_ker
#print axioms LibRankNull.comb_indep
#print axioms LibRankNull.ker_span
