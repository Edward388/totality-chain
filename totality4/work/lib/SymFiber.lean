/-
  lib/SymFiber.lean — T46 shared library (G1770–G1774): fibres and kernel of the ℓ-th power residue symbol
  in a finite field (LibKumTower.FFData, |K^×| = ℓE, ℓ = n + 2).

    ff_inv          x ≠ 0 ⇒ ∃ x′, x x′ = 1
    ker_mul         x^E = 1, y^E = 1 ⇒ (xy)^E = 1;   ker_inv   x^E = 1, x x′ = 1 ⇒ x′^E = 1
    sym_fiber       y ≠ 0, y y′ = 1: x^E = y^E ⇔ x y′ is an ℓ-th power
    pow_fiber       z ≠ 0: y^ℓ = z^ℓ ⇔ ∃ j < ℓ, y = z w^j
    sym_quad        ℓ = 2: x^E = 1 ∨ x^E = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymCrit
import lib.SymSurj

namespace LibSymFiber
open DetChain LibRing LibKumTower LibKumUnits

variable {T : Type} (G : FFData T)

theorem len_pos {A : Type} {x : A} : ∀ {l : List A}, x ∈ l → ∃ L, l.length = L + 1
  | [], h => absurd h List.not_mem_nil
  | _ :: l, _ => ⟨l.length, rfl⟩

/-- **Inverses in a finite field.** -/
theorem ff_inv (x : T) (hx : x ≠ G.K.zero) : ∃ x', G.K.mul x x' = G.K.one := by
  letI := G.dec
  have e := LibSymCrit.fer' G x hx
  obtain ⟨L, hL⟩ := len_pos (mem_erase G.dec G.K.zero hx (G.comp x))
  rw [hL] at e
  exact ⟨pw G.K x L, by rw [← e]; show _ = G.K.mul (pw G.K x L) x; lib_ring⟩

theorem ker_mul (E : Nat) (x y : T) (hx : pw G.K x E = G.K.one) (hy : pw G.K y E = G.K.one) :
    pw G.K (G.K.mul x y) E = G.K.one := by
  rw [LibEuler.mul_pw_r, hx, hy]; lib_ring

theorem ker_inv (E : Nat) (x x' : T) (hx : pw G.K x E = G.K.one) (hxx : G.K.mul x x' = G.K.one) :
    pw G.K x' E = G.K.one := by
  have e : G.K.mul (pw G.K x E) (pw G.K x' E) = G.K.one := by rw [← LibEuler.mul_pw_r, hxx]; exact LibFermat.pw_one G.K E
  rw [hx] at e; rw [← e]; lib_ring

variable (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

include hU in
/-- **Fibres of the symbol are ℓ-th power cosets.** -/
theorem sym_fiber (x y y' : T) (hx : x ≠ G.K.zero) (hyy : G.K.mul y y' = G.K.one) :
    pw G.K x E = pw G.K y E ↔ ∃ z, G.K.mul x y' = pw G.K z (n + 2) := by
  have hy1 : G.K.mul (pw G.K y E) (pw G.K y' E) = G.K.one := by
    rw [← LibEuler.mul_pw_r, hyy]; exact LibFermat.pw_one G.K E
  have hy0 : y' ≠ G.K.zero := fun h => G.one_ne (by rw [← hyy, h]; lib_ring)
  have hxy0 : G.K.mul x y' ≠ G.K.zero := fun h => by
    cases G.nozd _ _ h with
    | inl h1 => exact hx h1
    | inr h2 => exact hy0 h2
  refine Iff.trans ?_ (LibSymCrit.sym_triv_crit G n E hU _ hxy0)
  rw [LibEuler.mul_pw_r]
  refine ⟨fun h => by rw [h, hy1], fun h => ?_⟩
  have : pw G.K x E = G.K.mul (G.K.mul (pw G.K x E) (pw G.K y' E)) (pw G.K y E) := by
    rw [show G.K.mul (G.K.mul (pw G.K x E) (pw G.K y' E)) (pw G.K y E)
        = G.K.mul (pw G.K x E) (G.K.mul (pw G.K y E) (pw G.K y' E)) by lib_ring, hy1]; lib_ring
  rw [this, h]; lib_ring

/-- **y^ℓ = z^ℓ ⇔ y = z w^j.** -/
theorem pow_fiber (w : T) (hw : pw G.K w (n + 2) = G.K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one)
    (y z : T) (hz : z ≠ G.K.zero) :
    pw G.K y (n + 2) = pw G.K z (n + 2) ↔ ∃ j, j < n + 2 ∧ y = G.K.mul z (pw G.K w j) := by
  letI := G.dec
  obtain ⟨z', hzz⟩ := ff_inv G z hz
  have hz1 : G.K.mul (pw G.K z (n + 2)) (pw G.K z' (n + 2)) = G.K.one := by
    rw [← LibEuler.mul_pw_r, hzz]; exact LibFermat.pw_one G.K _
  refine ⟨fun h => ?_, fun ⟨j, _, hj⟩ => ?_⟩
  · have e : pw G.K (G.K.mul y z') (n + 2) = G.K.one := by rw [LibEuler.mul_pw_r, h, hz1]
    obtain ⟨j, hj, ej⟩ := LibFieldSym.field_roots G.K G.nozd n w hw ho G.one_ne _ e
    refine ⟨j, hj, ?_⟩
    rw [← ej, show G.K.mul z (G.K.mul y z') = G.K.mul y (G.K.mul z z') by lib_ring, hzz]; lib_ring
  · rw [hj, LibEuler.mul_pw_r, ← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw, LibFermat.pw_one]; lib_ring

/-- **ℓ = 2: x^E = ±1.** -/
theorem sym_quad (E : Nat) (hU2 : (erase G.dec G.K.zero G.els).length = 2 * E) (x : T) (hx : x ≠ G.K.zero) :
    pw G.K x E = G.K.one ∨ pw G.K x E = G.K.neg G.K.one := by
  have e := LibSymCrit.fer' G x hx
  rw [hU2, Nat.mul_comm, LibEuler.pw_mul_r] at e
  have e2 : G.K.mul (G.K.add (pw G.K x E) (G.K.neg G.K.one)) (G.K.add (pw G.K x E) G.K.one) = G.K.zero := by
    have : pw G.K (pw G.K x E) 2 = G.K.mul (G.K.mul G.K.one (pw G.K x E)) (pw G.K x E) := rfl
    rw [this] at e
    rw [show G.K.mul (G.K.add (pw G.K x E) (G.K.neg G.K.one)) (G.K.add (pw G.K x E) G.K.one)
        = G.K.add (G.K.mul (G.K.mul G.K.one (pw G.K x E)) (pw G.K x E)) (G.K.neg G.K.one) by lib_ring, e]; lib_ring
  cases G.nozd _ _ e2 with
  | inl h => exact Or.inl (by
      rw [show pw G.K x E = G.K.add (G.K.add (pw G.K x E) (G.K.neg G.K.one)) G.K.one by lib_ring, h]; lib_ring)
  | inr h => exact Or.inr (by
      rw [show pw G.K x E = G.K.add (G.K.add (pw G.K x E) G.K.one) (G.K.neg G.K.one) by lib_ring, h]; lib_ring)

end LibSymFiber

#print axioms LibSymFiber.len_pos
#print axioms LibSymFiber.ff_inv
#print axioms LibSymFiber.ker_mul
#print axioms LibSymFiber.ker_inv
#print axioms LibSymFiber.sym_fiber
#print axioms LibSymFiber.pow_fiber
#print axioms LibSymFiber.sym_quad
