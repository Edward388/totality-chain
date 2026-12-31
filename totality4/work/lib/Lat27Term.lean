/-
  lib/Lat27Term.lean — T46 shared library (G1093b): the 27a lattice summand and its parity reparametrizations.

    e27 s w = (3s+1)² − 3(3s+1)w + 9w²   (= x² − xy + y², x = 3s+1, y = 3w)
    two_e_ge_x : x² ≤ 2·e27,   two_e_ge_y : 9w² ≤ 2·e27,   e27_nonneg
    even27     e27 (s+v) (2v)   = (3s+1)² + 27v²
    odd27      e27 (s+v) (2v+1) = 3s(3s−1) + 27v(v+1) + 7
    L27 q s w = (3s+1)·q^{e27 s w}  (q^{toNat}),  L27_even, L27_odd (Nat-exponent forms)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintProd
import lib.IntLe

namespace LibLat27Term
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibQuintTerm LibCastZ LibIntLe

def e27 (s w : Int) : Int := (3 * s + 1) * (3 * s + 1) - 3 * (3 * s + 1) * w + 9 * w * w

theorem sq_nonneg' : ∀ a : Int, 0 ≤ a * a
  | Int.ofNat n => le_mk (n * n) (by show Int.ofNat n * Int.ofNat n - 0 = Int.ofNat (n * n); lib_int)
  | Int.negSucc n => le_mk ((n + 1) * (n + 1)) (by
      show -(Int.ofNat n + 1) * -(Int.ofNat n + 1) - 0 = Int.ofNat ((n + 1) * (n + 1))
      show _ = (Int.ofNat n + 1) * (Int.ofNat n + 1); lib_int)

theorem two_e_ge_x (s w : Int) : (3 * s + 1) * (3 * s + 1) ≤ 2 * e27 s w := by
  apply le_of_sub_nonneg
  have h := add_le_add' (sq_nonneg' ((3 * s + 1) - 3 * w)) (sq_nonneg' (3 * w))
  rw [show (0 : Int) + 0 = 0 by lib_int] at h
  rw [show 2 * e27 s w - (3 * s + 1) * (3 * s + 1) = ((3 * s + 1) - 3 * w) * ((3 * s + 1) - 3 * w) + 3 * w * (3 * w) by unfold e27; lib_int]
  exact h

theorem two_e_ge_y (s w : Int) : 9 * w * w ≤ 2 * e27 s w := by
  apply le_of_sub_nonneg
  have h := add_le_add' (sq_nonneg' (3 * s + 1)) (sq_nonneg' ((3 * s + 1) - 3 * w))
  rw [show (0 : Int) + 0 = 0 by lib_int] at h
  rw [show 2 * e27 s w - 9 * w * w = (3 * s + 1) * (3 * s + 1) + ((3 * s + 1) - 3 * w) * ((3 * s + 1) - 3 * w) by unfold e27; lib_int]
  exact h

def od27 : Int → Nat
  | Int.ofNat n => 3 * n * (3 * n - 1)
  | Int.negSucc n => 3 * (n + 1) * (3 * n + 4)

theorem c_od27 : ∀ s : Int, Int.ofNat (od27 s) = 3 * s * (3 * s - 1)
  | Int.ofNat 0 => by show (0 : Int) = 3 * 0 * (3 * 0 - 1); lib_int
  | Int.ofNat (n + 1) => by
    show Int.ofNat (3 * (n + 1) * (3 * n + 2)) = 3 * (Int.ofNat n + 1) * (3 * (Int.ofNat n + 1) - 1)
    show 3 * (Int.ofNat n + 1) * (3 * Int.ofNat n + 2) = _; lib_int
  | Int.negSucc n => by
    show 3 * (Int.ofNat n + 1) * (3 * Int.ofNat n + 4) = 3 * -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) - 1); lib_int

theorem even27 (s v : Int) : e27 (s + v) (2 * v) = Int.ofNat (sqN (3 * s + 1) + 27 * sqN v) := by
  show _ = Int.ofNat (sqN (3 * s + 1)) + 27 * Int.ofNat (sqN v)
  rw [c_sqN, c_sqN]; unfold e27; lib_int

theorem odd27 (s v : Int) : e27 (s + v) (2 * v + 1) = Int.ofNat (od27 s + 27 * prN v + 7) := by
  show _ = Int.ofNat (od27 s) + 27 * Int.ofNat (prN v) + 7
  rw [c_od27, c_prN]; unfold e27; lib_int

theorem toNat_big (e : Int) (B : Nat) (h : Int.ofNat (B + B) ≤ 2 * e) : B ≤ Int.toNat e := by
  obtain ⟨a, ha⟩ := le_ex h
  cases e with
  | ofNat N =>
    show B ≤ N
    have h2 : Int.ofNat (N + N) = Int.ofNat (B + B + a) := by
      show Int.ofNat N + Int.ofNat N = Int.ofNat B + Int.ofNat B + Int.ofNat a
      have : 2 * Int.ofNat N - (Int.ofNat B + Int.ofNat B) = Int.ofNat a := ha
      calc Int.ofNat N + Int.ofNat N = (2 * Int.ofNat N - (Int.ofNat B + Int.ofNat B)) + (Int.ofNat B + Int.ofNat B) := by lib_int
        _ = Int.ofNat a + (Int.ofNat B + Int.ofNat B) := by rw [this]
        _ = _ := by lib_int
    have h3 : N + N = B + B + a := Int.ofNat.inj h2
    cases Nat.lt_or_ge N B with
    | inl hlt =>
      have : N + N < B + B := Nat.add_lt_add hlt hlt
      rw [h3] at this
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ a) this) (Nat.lt_irrefl _)
    | inr hge => exact hge
  | negSucc N =>
    exfalso
    have : 2 * Int.negSucc N - Int.ofNat (B + B) = Int.ofNat a := ha
    have e2 : 2 * Int.negSucc N - Int.ofNat (B + B) = - Int.ofNat (2 * N + 2 + (B + B)) := by
      show 2 * -(Int.ofNat N + 1) - (Int.ofNat B + Int.ofNat B) = -(2 * Int.ofNat N + 2 + (Int.ofNat B + Int.ofNat B)); lib_int
    rw [e2] at this
    have e3 : - Int.ofNat (2 * N + 2 + (B + B)) = Int.negSucc (2 * N + 1 + (B + B)) := by
      rw [show 2 * N + 2 + (B + B) = (2 * N + 1 + (B + B)) + 1 by lib_nat]; rfl
    rw [e3] at this
    exact Int.noConfusion this

section L
variable {R : Type} (K : CRing R) (q : R)

def L27 (s w : Int) : R := K.mul (castZ K (3 * s + 1)) (pz K q (e27 s w))

theorem L27_even (s v : Int) : L27 K q (s + v) (2 * v)
    = K.mul (K.add (castZ K (3 * s + 1)) (castZ K (3 * v))) (K.mul (pw K q (sqN (3 * s + 1))) (pw K q (27 * sqN v))) := by
  unfold L27
  rw [even27, pz_ofNat, LibLucasDbl.pw_add' K q, ← castZ_add, show 3 * (s + v) + 1 = 3 * s + 1 + 3 * v by lib_int]

theorem L27_odd (s v : Int) : L27 K q (s + v) (2 * v + 1)
    = K.mul (castZ K (3 * s + 3 * v + 1)) (K.mul (pw K q (od27 s)) (K.mul (pw K q (27 * prN v)) (pw K q 7))) := by
  unfold L27
  rw [odd27, pz_ofNat, LibLucasDbl.pw_add' K q, LibLucasDbl.pw_add' K q, show 3 * (s + v) + 1 = 3 * s + 3 * v + 1 by lib_int]
  lib_ring

variable (r : Nat) (hP : ∀ e, r < e → pw K q e = K.zero)

include hP in
theorem L27_zero_x (s w : Int) (h : Int.ofNat (r + 1 + (r + 1)) ≤ (3 * s + 1) * (3 * s + 1)) : L27 K q s w = K.zero := by
  unfold L27 pz
  rw [hP _ (toNat_big _ (r + 1) (le_trans' h (two_e_ge_x s w)))]; lib_ring

include hP in
theorem L27_zero_y (s w : Int) (h : Int.ofNat (r + 1 + (r + 1)) ≤ 9 * w * w) : L27 K q s w = K.zero := by
  unfold L27 pz
  rw [hP _ (toNat_big _ (r + 1) (le_trans' h (two_e_ge_y s w)))]; lib_ring

end L

end LibLat27Term

#print axioms LibLat27Term.two_e_ge_x
#print axioms LibLat27Term.two_e_ge_y
#print axioms LibLat27Term.L27_even
#print axioms LibLat27Term.L27_odd
#print axioms LibLat27Term.toNat_big
#print axioms LibLat27Term.L27_zero_x

#print axioms LibLat27Term.sq_nonneg'
#print axioms LibLat27Term.c_od27
#print axioms LibLat27Term.even27
#print axioms LibLat27Term.odd27
#print axioms LibLat27Term.L27_zero_y
