/-
  lib/RankNullCert.lean — T46 shared library: rank–nullity certificates for integer matrices given as row lists
  (the rank ≤ r direction for agent1 T21; MinorCert gives rank ≥ r).
    ker_span_ci             RankNull.ker_span with the pivot hypothesis "the first r columns are independent"
    kerB, identB, trB       Boolean checks: A k_j = 0; k_j(r + i) = δ_ij; P is the transposed pivot block
    rank_null_cert          A (r rows, r + f columns), kernel list Ks (f rows), a Smith certificate for the transposed
                            r × r pivot block: every integer x with A x = 0 is x = Σ_j x(r + j) k_j on [0, r + f),
                            and the k_j are independent.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RankNull
import lib.MinorCert

namespace LibRankNullCert
open DetChain LibSemi LibSum LibLegSum LibMat LibDet LibModFin LibRankNull LibSmithCheck LibMinorCert LibInt

section gen
variable {R : Type} (K : CRing R)

/-- RankNull.ker_span with the pivot hypothesis stated as column independence. -/
theorem ker_span_ci (r f : Nat) (A : Nat → Nat → R) (k : Nat → Nat → R)
    (hci : ∀ y : Nat → R, (∀ i, i < r → sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r) = K.zero) →
      ∀ c, c < r → y c = K.zero)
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
  have ypiv := hci y rel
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

end gen

/-- A k_j = 0 for every j < f (rows of A: r, columns r + f, kernel vectors: rows of Ks). -/
def kerB (A Ks : List (List Int)) (r f : Nat) : Bool :=
  allLt (fun j => allLt (fun i => decide (mvec (toSemi intR) (r + f) (matL A) (matL Ks j) i = 0)) r) f

/-- k_j(r + i) = δ_ij. -/
def identB (Ks : List (List Int)) (r f : Nat) : Bool :=
  allLt (fun j => allLt (fun i => decide (matL Ks j (r + i) = ident (toSemi intR) i j)) f) f

/-- P is the transpose of the leading r × r block of A. -/
def trB (A P : List (List Int)) (r : Nat) : Bool :=
  allLt (fun i => allLt (fun k => decide (matL P i k = matL A k i)) r) r

/-- **Rank–nullity certificate over ℤ.** -/
theorem rank_null_cert (A Ks P U U' V V' W D : List (List Int)) (r f : Nat)
    (hK : kerB A Ks r f = true) (hI : identB Ks r f = true) (hT : trB A P r = true)
    (hS : smithB r U U' P V V' W D = true) (hD : diagNZ D r = true)
    (x : Nat → Int) (hx : Ker intR r (r + f) (matL A) x) :
    VEq (r + f) x (comb intR f (fun j => x (r + j)) (matL Ks)) ∧
    (∀ a : Nat → Int, VEq (r + f) (comb intR f a (matL Ks)) (vzero intR) → ∀ i, i < f → a i = 0) := by
  have hk : ∀ j i, j < f → i < f → matL Ks j (r + i) = ident (toSemi intR) i j := fun j i hj hi =>
    of_decide_eq_true (allLt_spec _ f (allLt_spec _ f hI j hj) i hi)
  have hker : ∀ j, j < f → Ker intR r (r + f) (matL A) (matL Ks j) := fun j hj i hi =>
    of_decide_eq_true (allLt_spec _ r (allLt_spec _ f hK j hj) i hi)
  have hci : ∀ y : Nat → Int, (∀ i, i < r → sum (toSemi intR) (fun c => intR.mul (y c) (matL A i c)) (rng r) = intR.zero) →
      ∀ c, c < r → y c = intR.zero := fun y hy => by
    apply rows_indep_cert r U U' P V V' W D hS hD y
    intro k hk'
    rw [sum_ext_mem (toSemi intR) _ (fun c => intR.mul (y c) (matL A k c)) (rng r) (fun c hc => by
      show intR.mul (y c) (matL P c k) = intR.mul (y c) (matL A k c)
      rw [of_decide_eq_true (allLt_spec _ r (allLt_spec _ r hT c (LibBinom.mem_rng hc)) k hk')])]
    exact hy k hk'
  exact ⟨ker_span_ci intR r f (matL A) (matL Ks) hci hk hker x hx, fun a h0 => comb_indep intR r f a (matL Ks) hk h0⟩

/-- Example: A = [[1, 2, 3]] (r = 1, f = 2): the kernel is spanned by (−2, 1, 0) and (−3, 0, 1). -/
def exA : List (List Int) := [[1, 2, 3]]
def exK : List (List Int) := [[-2, 1, 0], [-3, 0, 1]]

theorem ex_checks : kerB exA exK 1 2 = true ∧ identB exK 1 2 = true ∧ trB exA [[1]] 1 = true :=
  ⟨by decide, by decide, by decide⟩

end LibRankNullCert

#print axioms LibRankNullCert.ker_span_ci
#print axioms LibRankNullCert.rank_null_cert
#print axioms LibRankNullCert.ex_checks
