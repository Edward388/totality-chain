/-
  ns/NormCompare.lean — T37 cycle 975 (goal G638, piece b): sup norm against Euclidean norm for integer modes cast
  into a commutative ring with a nonnegative cone. For kz ∈ ℤ³ with ring vector kv = (castZ kz₁, castZ kz₂, castZ kz₃):
    sq_castZ      castZ x · castZ x = castN |x| · castN |x|
    nrm_le_dot    |kz|_∞² ≤ |kv|²                (as ring elements)
    nrm4_le       |kz|_∞⁴ ≤ |kv|⁴
  so H_μ(u) = Σ |kz_p|_∞⁴|u_p|² ≤ Σ |k_p|⁴|u_p|² = ‖Δu‖² in ForceUniform.

  Lean 4 core plus ns/ModeCount (nrm, mx), ns/FourierGalerkin (V3, dot3), ns/ForceSob (le_mul_right').
-/
import ns.ModeCount
import ns.ForceSob

namespace NormCompare
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ModeCount CubeCount

theorem mx_cases (a b : Nat) : mx a b = a ∨ mx a b = b := by
  show cond (Nat.ble a b) b a = a ∨ cond (Nat.ble a b) b a = b
  cases Nat.ble a b with
  | true => exact Or.inr rfl
  | false => exact Or.inl rfl

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def kvec (k : Mode) : V3 R := ⟨castZ K k.1, castZ K k.2.1, castZ K k.2.2⟩

theorem sq_castZ (x : Int) : K.mul (castZ K x) (castZ K x) = K.mul (castN K x.natAbs) (castN K x.natAbs) := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    show K.mul (K.neg (castN K (n + 1))) (K.neg (castN K (n + 1))) = K.mul (castN K (n + 1)) (castN K (n + 1))
    lib_ring

theorem nrm_le_dot (k : Mode) :
    Le K P (K.mul (castN K (nrm k)) (castN K (nrm k))) (dot3 K (kvec K k) (kvec K k)) := by
  show Le K P _ (K.add (K.add (K.mul (castZ K k.1) (castZ K k.1)) (K.mul (castZ K k.2.1) (castZ K k.2.1)))
    (K.mul (castZ K k.2.2) (castZ K k.2.2)))
  rw [sq_castZ, sq_castZ, sq_castZ]
  generalize hx : k.1.natAbs = x
  generalize hy : k.2.1.natAbs = y
  generalize hz : k.2.2.natAbs = z
  have hn : nrm k = mx x (mx y z) := by rw [← hx, ← hy, ← hz]; rfl
  rw [hn]
  have sx := P.nn_sq (castN K x)
  have sy := P.nn_sq (castN K y)
  have sz := P.nn_sq (castN K z)
  cases mx_cases x (mx y z) with
  | inl e =>
    rw [e]
    exact ⟨K.add (K.mul (castN K y) (castN K y)) (K.mul (castN K z) (castN K z)), P.nn_add _ _ sy sz, by lib_ring⟩
  | inr e =>
    rw [e]
    cases mx_cases y z with
    | inl e2 =>
      rw [e2]
      exact ⟨K.add (K.mul (castN K x) (castN K x)) (K.mul (castN K z) (castN K z)), P.nn_add _ _ sx sz, by lib_ring⟩
    | inr e2 =>
      rw [e2]
      exact ⟨K.add (K.mul (castN K x) (castN K x)) (K.mul (castN K y) (castN K y)), P.nn_add _ _ sx sy, by lib_ring⟩

theorem nrm4_le (k : Mode) :
    Le K P (K.mul (K.mul (castN K (nrm k)) (castN K (nrm k))) (K.mul (castN K (nrm k)) (castN K (nrm k))))
      (K.mul (dot3 K (kvec K k) (kvec K k)) (dot3 K (kvec K k) (kvec K k))) := by
  have h := nrm_le_dot K P k
  have hs := P.nn_sq (castN K (nrm k))
  generalize K.mul (castN K (nrm k)) (castN K (nrm k)) = s at h hs
  generalize dot3 K (kvec K k) (kvec K k) = d at h
  cases h with
  | intro e he =>
    -- (s + e)² = s² + (2se + e²), s = n² ≥ 0
    exact ⟨K.add (K.mul (K.add s s) e) (K.mul e e), P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ hs hs) he.1) (P.nn_sq e),
      by rw [← he.2]; lib_ring⟩

end Gen

end NormCompare

#print axioms NormCompare.sq_castZ
#print axioms NormCompare.nrm_le_dot
#print axioms NormCompare.nrm4_le
