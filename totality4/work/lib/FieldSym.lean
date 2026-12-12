/-
  lib/FieldSym.lean — T46 shared library (G1740–G1744): ℓ-th power residue symbols in an integral domain / finite field
  containing an element w of order ℓ (ℓ = n + 2).

    w_ne_zero, w_inj      w ≠ 0;  w^i = w^j (i, j < ℓ) ⇒ i = j
    search                decide whether y is among w^0, …, w^(N−1)
    dist_pow_w            [w^0, …, w^(ℓ−1)] is duplicate-free
    field_roots           y^ℓ = 1 ⇒ y = w^j for some j < ℓ
    sym_field             finite field with |K^×| = ℓE: x ≠ 0 ⇒ ∃ j < ℓ, x^E = w^j
    sym_mul_field         x^E y^E = w^(i + j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FFSum
import lib.GaussTwo
import lib.GaussTwo2
import lib.KumTower

namespace LibFieldSym
open DetChain LibRing LibSum LibSemi LibPoly LibDist

theorem len_map {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

variable {R : Type} [DecidableEq R] (K : CRing R) (hK : NoZD K) (n : Nat) (w : R)
  (hw : pw K w (n + 2) = K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw K w i ≠ K.one)

omit [DecidableEq R] in
include hw in
theorem w_ne_zero (h10 : K.one ≠ K.zero) : w ≠ K.zero := fun h => by
  rw [h, show pw K K.zero (n + 2) = K.zero by show K.mul (pw K K.zero (n + 1)) K.zero = K.zero; lib_ring] at hw
  exact h10 hw.symm

omit [DecidableEq R] in
include hK hw in
theorem pw_w_ne_zero (h10 : K.one ≠ K.zero) : ∀ i, pw K w i ≠ K.zero
  | 0 => h10
  | i + 1 => fun h => by
    cases hK _ _ h with
    | inl h1 => exact pw_w_ne_zero h10 i h1
    | inr h2 => exact w_ne_zero K n w hw h10 h2

omit [DecidableEq R] in
include hK hw ho in
theorem w_inj (h10 : K.one ≠ K.zero) (i j : Nat) (hi : i < n + 2) (hj : j < n + 2) (e : pw K w i = pw K w j) : i = j := by
  have key : ∀ a b, a < n + 2 → b < n + 2 → a < b → pw K w a ≠ pw K w b := fun a b _ hb hab e' => by
    obtain ⟨d, hd⟩ := Nat.le.dest hab
    have e2 : K.mul (pw K w a) (K.add (pw K w (d + 1)) (K.neg K.one)) = K.zero := by
      have : pw K w b = K.mul (pw K w a) (pw K w (d + 1)) := by
        rw [← hd, show a + 1 + d = a + (d + 1) by lib_nat, LibEuler.pw_add_r]
      rw [show K.mul (pw K w a) (K.add (pw K w (d + 1)) (K.neg K.one))
          = K.add (K.mul (pw K w a) (pw K w (d + 1))) (K.neg (pw K w a)) by lib_ring, ← this, ← e']; lib_ring
    cases hK _ _ e2 with
    | inl h1 => exact pw_w_ne_zero K hK n w hw h10 a h1
    | inr h2 =>
      have hdb : d + 1 ≤ b := by rw [← hd]; exact Nat.le.intro (show d + 1 + a = a + 1 + d by lib_nat)
      have hlt : d + 1 < n + 2 := Nat.lt_of_le_of_lt hdb hb
      exact ho (d + 1) (Nat.succ_pos d) hlt (by
        have : pw K w (d + 1) = K.add (K.add (pw K w (d + 1)) (K.neg K.one)) K.one := by lib_ring
        rw [this, h2]; lib_ring)
  cases Nat.lt_or_ge i j with
  | inl h => exact absurd e (key i j hi hj h)
  | inr h =>
    cases Nat.lt_or_ge j i with
    | inl h' => exact absurd e.symm (key j i hj hi h')
    | inr h' => exact Nat.le_antisymm h' h

theorem search (y : R) : ∀ N, (∃ j, j < N ∧ y = pw K w j) ∨ (∀ j, j < N → y ≠ pw K w j)
  | 0 => Or.inr (fun j hj => absurd hj (Nat.not_succ_le_zero j))
  | N + 1 => by
    cases search y N with
    | inl h => obtain ⟨j, hj, e⟩ := h; exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, e⟩
    | inr h =>
      by_cases e : y = pw K w N
      · exact Or.inl ⟨N, Nat.lt_succ_self N, e⟩
      · exact Or.inr (fun j hj => by
          cases Nat.lt_or_ge j N with
          | inl hl => exact h j hl
          | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hg]; exact e)

include hK hw ho in
theorem dist_pow_w (h10 : K.one ≠ K.zero) : Dist ((rng (n + 2)).map (pw K w)) :=
  dist_map (pw K w) (rng (n + 2)) (LibGaussTwo.dist_rng (n + 2))
    (fun x y hx hy e => w_inj K hK n w hw ho h10 x y (LibBinom.mem_rng hx) (LibBinom.mem_rng hy) e)

include hK hw ho in
/-- **y^ℓ = 1 ⇒ y = w^j.** -/
theorem field_roots (h10 : K.one ≠ K.zero) (y : R) (hy : pw K y (n + 2) = K.one) : ∃ j, j < n + 2 ∧ y = pw K w j := by
  cases search K w y (n + 2) with
  | inl h => exact h
  | inr h =>
    have hd : Dist (y :: (rng (n + 2)).map (pw K w)) := ⟨fun b hb e => by
      obtain ⟨j, hj, rfl⟩ := LibDist.mem_map' hb
      exact h j (LibBinom.mem_rng hj) e.symm, dist_pow_w K hK n w hw ho h10⟩
    have hr : ∀ x, x ∈ y :: (rng (n + 2)).map (pw K w) → pw K x (n + 1 + 1) = K.one := fun x hx => by
      cases hx with
      | head => exact hy
      | tail _ hx' =>
        obtain ⟨j, _, rfl⟩ := LibDist.mem_map' hx'
        rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hw, LibFermat.pw_one]
    have hl := LibFFSum.roots_le K hK (n + 1) K.one h10 _ hd hr
    have : (y :: (rng (n + 2)).map (pw K w)).length = n + 2 + 1 := by
      show ((rng (n + 2)).map (pw K w)).length + 1 = _
      rw [len_map, LibGaussTwo2.len_rng']
    rw [this] at hl
    exact absurd hl (Nat.lt_irrefl _)

/-- **Symbol in a finite field: x ≠ 0 ⇒ x^E = w^j.** -/
theorem sym_field {T : Type} (G : LibKumTower.FFData T) (n : Nat) (w : T) (hw : pw G.K w (n + 2) = G.K.one)
    (ho : ∀ i, 0 < i → i < n + 2 → pw G.K w i ≠ G.K.one) (E : Nat)
    (hU : (LibKumUnits.erase G.dec G.K.zero G.els).length = (n + 2) * E) (x : T) (hx : x ≠ G.K.zero) :
    ∃ j, j < n + 2 ∧ pw G.K x E = pw G.K w j := by
  letI := G.dec
  refine field_roots G.K G.nozd n w hw ho G.one_ne _ ?_
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← hU]
  exact G.fer x (LibKumUnits.mem_erase G.dec G.K.zero hx (G.comp x))

omit [DecidableEq R] in
/-- **x^E y^E = w^(i+j).** -/
theorem sym_mul_field (x y w : R) (E i j : Nat) (hx : pw K x E = pw K w i) (hy : pw K y E = pw K w j) :
    pw K (K.mul x y) E = pw K w (i + j) := by
  rw [LibEuler.mul_pw_r, hx, hy, LibEuler.pw_add_r]

end LibFieldSym

#print axioms LibFieldSym.len_map
#print axioms LibFieldSym.w_ne_zero
#print axioms LibFieldSym.pw_w_ne_zero
#print axioms LibFieldSym.w_inj
#print axioms LibFieldSym.search
#print axioms LibFieldSym.dist_pow_w
#print axioms LibFieldSym.field_roots
#print axioms LibFieldSym.sym_field
#print axioms LibFieldSym.sym_mul_field
