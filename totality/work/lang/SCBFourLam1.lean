/-
  lang/SCBFourLam1 — SC_MAP step S11-B6, Fourier route (g = 1): the dual Lefschetz operator is F L F for the operator
  F of the correspondence exp θ computed in lang/SCBFourExp1 (corr (expT)), not for an abstract digit map. On
  coordinate vectors v of H^*(E) = Λ(x, y) (indices 0 = 1, 1 = x, 2 = y, 3 = x ∧ y; the dual curve identified with
  E by the digit labels)
      (F v)_c = Σ_a corr(a, c) v_a,   (L v)_3 = v_0 (cup with ω = x ∧ y),   (Λ v)_0 = v_3
  and F (L (F v)) = Λ v in every coordinate (flf_0 … flf_3). So for an elliptic curve Λ is the composite of the
  exp θ correspondence, L and exp θ again; its algebraicity reduces to that of exp θ (FourAlg), not assumed here.
    is0, Fv, Lv, Lam, is3_0, is3_1, is3_2, is3_3, is0_0, is0_1, is0_2, is0_3, Fv_def, Fv0, Lv_Fv, flf_0, flf_1, flf_2, flf_3
  Lean 4 core plus lang/SCBFourExp1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourExp1

namespace SCBFourLam1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

/-- 1 on index 0, 0 elsewhere. -/
def is0 : Nat → R
  | 0 => K.one
  | _ + 1 => K.zero

/-- the action of exp θ. -/
def Fv (v : Nat → R) (c : Nat) : R :=
  K.add (K.add (K.add (K.mul (corr K (expT K) 0 c) (v 0)) (K.mul (corr K (expT K) 1 c) (v 1)))
    (K.mul (corr K (expT K) 2 c) (v 2))) (K.mul (corr K (expT K) 3 c) (v 3))

/-- L = cup with x ∧ y. -/
def Lv (v : Nat → R) (c : Nat) : R := K.mul (is3 K c) (v 0)

/-- Λ (the inverse of L on H^0 → H^2, zero elsewhere). -/
def Lam (v : Nat → R) (c : Nat) : R := K.mul (is0 K c) (v 3)

theorem is3_0 : is3 K 0 = K.zero := rfl
theorem is3_1 : is3 K 1 = K.zero := rfl
theorem is3_2 : is3 K 2 = K.zero := rfl
theorem is3_3 : is3 K 3 = K.one := rfl
theorem is0_0 : is0 K 0 = K.one := rfl
theorem is0_1 : is0 K 1 = K.zero := rfl
theorem is0_2 : is0 K 2 = K.zero := rfl
theorem is0_3 : is0 K 3 = K.zero := rfl

theorem Fv_def (w : Nat → R) (c : Nat) : Fv K w c
    = K.add (K.add (K.add (K.mul (corr K (expT K) 0 c) (w 0)) (K.mul (corr K (expT K) 1 c) (w 1)))
        (K.mul (corr K (expT K) 2 c) (w 2))) (K.mul (corr K (expT K) 3 c) (w 3)) := rfl

/-- (F v)_0 = v_3. -/
theorem Fv0 (v : Nat → R) : Fv K v 0 = v 3 := by
  rw [Fv_def K v 0, four_00, four_10, four_20, four_30]
  lib_ring

theorem Lv_Fv (v : Nat → R) (a : Nat) : Lv K (Fv K v) a = K.mul (is3 K a) (v 3) := by
  unfold Lv
  rw [Fv0]

theorem flf_0 (v : Nat → R) : Fv K (Lv K (Fv K v)) 0 = Lam K v 0 := by
  rw [Fv_def K (Lv K (Fv K v)) 0, Lv_Fv K v 0, Lv_Fv K v 1, Lv_Fv K v 2, Lv_Fv K v 3, four_00, four_10, four_20, four_30,
    is3_0, is3_1, is3_2, is3_3]
  unfold Lam
  rw [is0_0]
  lib_ring

theorem flf_1 (v : Nat → R) : Fv K (Lv K (Fv K v)) 1 = Lam K v 1 := by
  rw [Fv_def K (Lv K (Fv K v)) 1, Lv_Fv K v 0, Lv_Fv K v 1, Lv_Fv K v 2, Lv_Fv K v 3, four_01, four_11, four_21, four_31,
    is3_0, is3_1, is3_2, is3_3]
  unfold Lam
  rw [is0_1]
  lib_ring

theorem flf_2 (v : Nat → R) : Fv K (Lv K (Fv K v)) 2 = Lam K v 2 := by
  rw [Fv_def K (Lv K (Fv K v)) 2, Lv_Fv K v 0, Lv_Fv K v 1, Lv_Fv K v 2, Lv_Fv K v 3, four_02, four_12, four_22, four_32,
    is3_0, is3_1, is3_2, is3_3]
  unfold Lam
  rw [is0_2]
  lib_ring

theorem flf_3 (v : Nat → R) : Fv K (Lv K (Fv K v)) 3 = Lam K v 3 := by
  rw [Fv_def K (Lv K (Fv K v)) 3, Lv_Fv K v 0, Lv_Fv K v 1, Lv_Fv K v 2, Lv_Fv K v 3, four_03, four_13, four_23, four_33,
    is3_0, is3_1, is3_2, is3_3]
  unfold Lam
  rw [is0_3]
  lib_ring
end

end SCBFourLam1

#print axioms SCBFourLam1.is0
#print axioms SCBFourLam1.Fv
#print axioms SCBFourLam1.Lv
#print axioms SCBFourLam1.Lam
#print axioms SCBFourLam1.is3_0
#print axioms SCBFourLam1.is3_1
#print axioms SCBFourLam1.is3_2
#print axioms SCBFourLam1.is3_3
#print axioms SCBFourLam1.is0_0
#print axioms SCBFourLam1.is0_1
#print axioms SCBFourLam1.is0_2
#print axioms SCBFourLam1.is0_3
#print axioms SCBFourLam1.Fv_def
#print axioms SCBFourLam1.Fv0
#print axioms SCBFourLam1.Lv_Fv
#print axioms SCBFourLam1.flf_0
#print axioms SCBFourLam1.flf_1
#print axioms SCBFourLam1.flf_2
#print axioms SCBFourLam1.flf_3
