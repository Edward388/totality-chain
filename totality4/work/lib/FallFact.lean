/-
  lib/FallFact.lean — T46 shared library (G1421 prep): falling factorials in a commutative ring.

    ff x i          x (x − 1) ⋯ (x − (i − 1))   (ff x 0 = 1)
    ff_nn_add       ff (castN (i + d)) i ≥ 0 (induction on i, shifting d)
    ff_zero_of_lt   u < i ⇒ ff (castN u) i = 0
    ff_nn           ff (castN u) i ≥ 0 for every natural u (ordered ring)
  So Σ c · ff(u,i) ff(v,j) ff(w,k) with c ≥ 0 is nonnegative at all natural points: the binomial basis
  C(u,i) = ff(u,i)/i! of the G61 r = 3 certificates (work/certs/g61_r2/CERT3_*.txt) without division.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCHeat
import lib.PascalLC
import lib.RingZ

namespace LibFallFact
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def ff (x : R) : Nat → R
  | 0 => K.one
  | i + 1 => K.mul (ff x i) (sub K x (castN K i))

theorem le_ex : ∀ i u : Nat, i ≤ u → ∃ d, u = i + d
  | 0, u, _ => ⟨u, (Nat.zero_add u).symm⟩
  | i + 1, 0, h => absurd h (Nat.not_succ_le_zero i)
  | i + 1, u + 1, h =>
    match le_ex i u (Nat.le_of_succ_le_succ h) with
    | ⟨d, hd⟩ => ⟨d, by rw [hd, Nat.succ_add]⟩

theorem sub_cast (i d : Nat) : sub K (castN K (i + d)) (castN K i) = castN K d := by
  rw [LibRingZ.castN_add' K i d]
  unfold sub
  lib_ring

theorem ff_self_succ (x : R) (u : Nat) (hx : x = castN K u) : ff K x (u + 1) = K.zero := by
  show K.mul (ff K x u) (sub K x (castN K u)) = K.zero
  rw [hx]
  have e : sub K (castN K u) (castN K u) = K.zero := by unfold sub; lib_ring
  rw [e]
  lib_ring

theorem ff_zero_add (x : R) (u : Nat) (hx : x = castN K u) : ∀ k, ff K x (u + 1 + k) = K.zero
  | 0 => ff_self_succ K x u hx
  | k + 1 => by
    show K.mul (ff K x (u + 1 + k)) (sub K x (castN K (u + 1 + k))) = K.zero
    rw [ff_zero_add x u hx k]
    lib_ring

theorem ff_zero_of_lt (u i : Nat) (h : u < i) : ff K (castN K u) i = K.zero :=
  match le_ex (u + 1) i h with
  | ⟨k, hk⟩ => by rw [hk]; exact ff_zero_add K (castN K u) u rfl k

theorem ff_nn_add : ∀ i d : Nat, O.le K.zero (ff K (castN K (i + d)) i)
  | 0, _ => by
    have h := LibLCHeat.castN_nonneg K O 1
    exact congr_le K O rfl (by show K.add K.one K.zero = K.one; lib_ring) h
  | i + 1, d => by
    show O.le K.zero (K.mul (ff K (castN K (i + 1 + d)) i) (sub K (castN K (i + 1 + d)) (castN K i)))
    have e1 : i + 1 + d = i + (d + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 d]
    have e2 : sub K (castN K (i + (d + 1))) (castN K i) = castN K (d + 1) := sub_cast K i (d + 1)
    rw [e1, e2]
    exact O.mul_nonneg _ _ (ff_nn_add i (d + 1)) (LibLCHeat.castN_nonneg K O (d + 1))

theorem ff_nn (u i : Nat) : O.le K.zero (ff K (castN K u) i) :=
  match Nat.lt_or_ge u i with
  | Or.inl h => by rw [ff_zero_of_lt K u i h]; exact O.le_refl _
  | Or.inr h =>
    match le_ex i u h with
    | ⟨d, hd⟩ => by rw [hd]; exact ff_nn_add K O i d

end LibFallFact

#print axioms LibFallFact.le_ex
#print axioms LibFallFact.sub_cast
#print axioms LibFallFact.ff_self_succ
#print axioms LibFallFact.ff_zero_add
#print axioms LibFallFact.ff_zero_of_lt
#print axioms LibFallFact.ff_nn_add
#print axioms LibFallFact.ff_nn
