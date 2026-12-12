/-
  lib/KerCompare.lean — T46 shared library: comparing kernel certificates (RankNull form), any commutative ring.
    comb_ident              Σ_i δ_ij k_i = k_j
    ker_basis_unique        two kernel bases in identity form on the same free columns agree: k'_j = k_j on [0, r + f)
                            (pivot hypothesis as column independence, as in RankNullCert.ker_span_ci)
    comb_change             any x in ker A has coordinates x(r + j) in every such basis, so changing the basis is the identity
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RankNullCert

namespace LibKerCompare
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibRankNull LibRankNullCert

variable {R : Type} (K : CRing R)

theorem comb_ident (f : Nat) (k : Nat → Nat → R) (j : Nat) (hj : j < f) (c : Nat) :
    comb K f (fun i => ident (toSemi K) i j) k c = k j c := by
  show sum (toSemi K) (fun i => K.mul (ident (toSemi K) i j) (k i c)) (rng f) = k j c
  rw [sum_ext (toSemi K) _ (fun i => K.mul (k i c) (ident (toSemi K) i j)) (fun i => K.mul_comm _ _)]
  exact mmul_ident_r (toSemi K) f (fun _ i => k i c) 0 hj

/-- **A kernel basis in identity form is unique.** -/
theorem ker_basis_unique (r f : Nat) (A : Nat → Nat → R) (k k' : Nat → Nat → R)
    (hci : ∀ y : Nat → R, (∀ i, i < r → sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r) = K.zero) →
      ∀ c, c < r → y c = K.zero)
    (hk : ∀ j i, j < f → i < f → k j (r + i) = ident (toSemi K) i j)
    (hker : ∀ j, j < f → Ker K r (r + f) A (k j))
    (hk' : ∀ j i, j < f → i < f → k' j (r + i) = ident (toSemi K) i j)
    (hker' : ∀ j, j < f → Ker K r (r + f) A (k' j)) :
    ∀ j, j < f → VEq (r + f) (k' j) (k j) := fun j hj c hc => by
  have e := ker_span_ci K r f A k hci hk hker (k' j) (hker' j hj) c hc
  refine e.trans ?_
  show sum (toSemi K) (fun i => K.mul (k' j (r + i)) (k i c)) (rng f) = k j c
  rw [sum_ext_mem (toSemi K) _ (fun i => K.mul (ident (toSemi K) i j) (k i c)) (rng f) (fun i hi => by
    rw [hk' j i hj (LibBinom.mem_rng hi)])]
  exact comb_ident K f k j hj c

/-- Coordinates in two such bases agree: x = Σ x(r+j) k_j = Σ x(r+j) k'_j. -/
theorem comb_change (r f : Nat) (A : Nat → Nat → R) (k k' : Nat → Nat → R)
    (hci : ∀ y : Nat → R, (∀ i, i < r → sum (toSemi K) (fun c => K.mul (y c) (A i c)) (rng r) = K.zero) →
      ∀ c, c < r → y c = K.zero)
    (hk : ∀ j i, j < f → i < f → k j (r + i) = ident (toSemi K) i j)
    (hker : ∀ j, j < f → Ker K r (r + f) A (k j))
    (hk' : ∀ j i, j < f → i < f → k' j (r + i) = ident (toSemi K) i j)
    (hker' : ∀ j, j < f → Ker K r (r + f) A (k' j))
    (x : Nat → R) (hx : Ker K r (r + f) A x) :
    VEq (r + f) (comb K f (fun j => x (r + j)) k) (comb K f (fun j => x (r + j)) k') := fun c hc =>
  (ker_span_ci K r f A k hci hk hker x hx c hc).symm.trans (ker_span_ci K r f A k' hci hk' hker' x hx c hc)

end LibKerCompare

#print axioms LibKerCompare.comb_ident
#print axioms LibKerCompare.ker_basis_unique
#print axioms LibKerCompare.comb_change
