/-
  ns/HalfBasis.lean — T37 goal NS-CN1c-9e4j (3a) (the cross basis on the box, nondegeneracy): for every mode k of
  box R an auxiliary integer axis a(k) with e1(k) = k × a(k) ≠ 0 (a = (0, 0, 1) unless k is on the third axis, then
  a = (1, 0, 0)), and |k|² ≠ 0, |e1(k)|² ≠ 0 as integers — the hypotheses of ns/ModeBesselZ.mode_bessel_z.
    auxA, e1                      the axis and the first basis vector (the second is k × e1)
    nz_x, nz_y, nz_z              an integer sum of three squares with one square = a positive natural is ≠ 0
    sq_succ, sq_negsucc           (n+1)² and (−(n+1))² are positive naturals
    k_nz, e1_nz                   the statements
  Lean 4 core plus ns/CrossBasis, ns/HalfBox, lib/IntOrder. Proofs by hand.
-/
import ns.CrossBasis
import lib.IntOrder
import ns.HalfBox

namespace HalfBasis
open LibRat LibRing LibInt GalerkinQ CrossBasis TriZero HalfBox

/-- An integer axis not parallel to k (for k ≠ 0). -/
def auxA : K3 → K3
  | (.ofNat (_ + 1), _, _) => (0, 0, 1)
  | (.negSucc _, _, _) => (0, 0, 1)
  | (.ofNat 0, .ofNat (_ + 1), _) => (0, 0, 1)
  | (.ofNat 0, .negSucc _, _) => (0, 0, 1)
  | (.ofNat 0, .ofNat 0, _) => (1, 0, 0)

/-- The first cross basis vector e1(k) = k × a(k). -/
def e1 (k : K3) : K3 := crossI k (auxA k)

theorem ne_succ (s m : Nat) : Int.ofNat (s + (m + 1)) ≠ 0 := by
  intro h
  exact Int.noConfusion h (fun h' => Nat.noConfusion h')

theorem nz_y (x y z : Int) (hy : ∃ m, y * y = Int.ofNat (m + 1)) : x * x + y * y + z * z ≠ 0 := by
  obtain ⟨a, ha⟩ := LibIntOrder.sq_nonneg' x
  obtain ⟨c, hc⟩ := LibIntOrder.sq_nonneg' z
  obtain ⟨m, hm⟩ := hy
  have ha' : x * x = Int.ofNat a := ha
  have hc' : z * z = Int.ofNat c := hc
  rw [ha', hm, hc']
  show Int.ofNat (a + (m + 1) + c) ≠ 0
  rw [Nat.add_right_comm]
  exact ne_succ (a + c) m

theorem nz_x (x y z : Int) (hx : ∃ m, x * x = Int.ofNat (m + 1)) : x * x + y * y + z * z ≠ 0 := by
  have e : x * x + y * y + z * z = y * y + x * x + z * z := by lib_int
  rw [e]
  exact nz_y y x z hx

theorem nz_z (x y z : Int) (hz : ∃ m, z * z = Int.ofNat (m + 1)) : x * x + y * y + z * z ≠ 0 := by
  have e : x * x + y * y + z * z = x * x + z * z + y * y := by lib_int
  rw [e]
  exact nz_y x z y hz

theorem sq_succ (n : Nat) : ∃ m, Int.ofNat (n + 1) * Int.ofNat (n + 1) = Int.ofNat (m + 1) :=
  ⟨(n + 1) * n + n, rfl⟩

theorem sq_negsucc (n : Nat) : ∃ m, Int.negSucc n * Int.negSucc n = Int.ofNat (m + 1) :=
  ⟨(n + 1) * n + n, rfl⟩

theorem sq_neg_succ (n : Nat) : ∃ m, (-Int.ofNat (n + 1)) * (-Int.ofNat (n + 1)) = Int.ofNat (m + 1) :=
  sq_negsucc n

theorem sq_neg_negsucc (n : Nat) : ∃ m, (-Int.negSucc n) * (-Int.negSucc n) = Int.ofNat (m + 1) :=
  sq_succ n

/-- **|k|² ≠ 0 on the box.** -/
theorem k_nz (R : Nat) : ∀ k : K3, inBox R k = true → dot3 k k ≠ 0
  | (.ofNat (n + 1), _, _), _ => nz_x _ _ _ (sq_succ n)
  | (.negSucc n, _, _), _ => nz_x _ _ _ (sq_negsucc n)
  | (.ofNat 0, .ofNat (n + 1), _), _ => nz_y _ _ _ (sq_succ n)
  | (.ofNat 0, .negSucc n, _), _ => nz_y _ _ _ (sq_negsucc n)
  | (.ofNat 0, .ofNat 0, .ofNat (n + 1)), _ => nz_z _ _ _ (sq_succ n)
  | (.ofNat 0, .ofNat 0, .negSucc n), _ => nz_z _ _ _ (sq_negsucc n)
  | (.ofNat 0, .ofNat 0, .ofNat 0), h => Bool.noConfusion ((box_zero R).symm.trans h)

/-- **|e1(k)|² ≠ 0 on the box.** -/
theorem e1_nz (R : Nat) : ∀ k : K3, inBox R k = true → dot3 (e1 k) (e1 k) ≠ 0
  | (.ofNat (n + 1), b, c), _ => by
    have e : e1 (.ofNat (n + 1), b, c) = (b, -Int.ofNat (n + 1), 0) :=
      k_ext (by show b * 1 - c * 0 = b; lib_int) (by show c * 0 - Int.ofNat (n + 1) * 1 = -Int.ofNat (n + 1); lib_int)
        (by show Int.ofNat (n + 1) * 0 - b * 0 = 0; lib_int)
    rw [e]
    exact nz_y _ _ _ (sq_neg_succ n)
  | (.negSucc n, b, c), _ => by
    have e : e1 (.negSucc n, b, c) = (b, -Int.negSucc n, 0) :=
      k_ext (by show b * 1 - c * 0 = b; lib_int) (by show c * 0 - Int.negSucc n * 1 = -Int.negSucc n; lib_int)
        (by show Int.negSucc n * 0 - b * 0 = 0; lib_int)
    rw [e]
    exact nz_y _ _ _ (sq_neg_negsucc n)
  | (.ofNat 0, .ofNat (n + 1), c), _ => by
    have e : e1 (.ofNat 0, .ofNat (n + 1), c) = (Int.ofNat (n + 1), 0, 0) :=
      k_ext (by show Int.ofNat (n + 1) * 1 - c * 0 = Int.ofNat (n + 1); lib_int)
        (by show c * 0 - Int.ofNat 0 * 1 = 0; lib_int) (by show Int.ofNat 0 * 0 - Int.ofNat (n + 1) * 0 = 0; lib_int)
    rw [e]
    exact nz_x _ _ _ (sq_succ n)
  | (.ofNat 0, .negSucc n, c), _ => by
    have e : e1 (.ofNat 0, .negSucc n, c) = (Int.negSucc n, 0, 0) :=
      k_ext (by show Int.negSucc n * 1 - c * 0 = Int.negSucc n; lib_int)
        (by show c * 0 - Int.ofNat 0 * 1 = 0; lib_int) (by show Int.ofNat 0 * 0 - Int.negSucc n * 0 = 0; lib_int)
    rw [e]
    exact nz_x _ _ _ (sq_negsucc n)
  | (.ofNat 0, .ofNat 0, .ofNat (n + 1)), _ => by
    have e : e1 (.ofNat 0, .ofNat 0, .ofNat (n + 1)) = (0, Int.ofNat (n + 1), 0) :=
      k_ext (by show Int.ofNat 0 * 0 - Int.ofNat (n + 1) * 0 = 0; lib_int)
        (by show Int.ofNat (n + 1) * 1 - Int.ofNat 0 * 0 = Int.ofNat (n + 1); lib_int)
        (by show Int.ofNat 0 * 0 - Int.ofNat 0 * 1 = 0; lib_int)
    rw [e]
    exact nz_y _ _ _ (sq_succ n)
  | (.ofNat 0, .ofNat 0, .negSucc n), _ => by
    have e : e1 (.ofNat 0, .ofNat 0, .negSucc n) = (0, Int.negSucc n, 0) :=
      k_ext (by show Int.ofNat 0 * 0 - Int.negSucc n * 0 = 0; lib_int)
        (by show Int.negSucc n * 1 - Int.ofNat 0 * 0 = Int.negSucc n; lib_int)
        (by show Int.ofNat 0 * 0 - Int.ofNat 0 * 1 = 0; lib_int)
    rw [e]
    exact nz_y _ _ _ (sq_negsucc n)
  | (.ofNat 0, .ofNat 0, .ofNat 0), h => Bool.noConfusion ((box_zero R).symm.trans h)

end HalfBasis

#print axioms HalfBasis.auxA
#print axioms HalfBasis.e1
#print axioms HalfBasis.ne_succ
#print axioms HalfBasis.nz_y
#print axioms HalfBasis.nz_x
#print axioms HalfBasis.nz_z
#print axioms HalfBasis.sq_succ
#print axioms HalfBasis.sq_negsucc
#print axioms HalfBasis.sq_neg_succ
#print axioms HalfBasis.sq_neg_negsucc
#print axioms HalfBasis.k_nz
#print axioms HalfBasis.e1_nz
