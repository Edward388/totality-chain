/-
  lib/AutoFactor.lean — T46 shared library: weight-k automorphy under SL_2(ℤ) is checked on S and T.
  Abstract setting: a set H with a left action of integer 2 × 2 matrices and a factor j : M2 ℤ → H → V (V a commutative
  ring) satisfying the cocycle law j(PQ, z) = j(P, Qz) j(Q, z) and j(I, z) = 1 (lib/Mobius gives these for
  z ↦ (az + b)/(cz + d), j = cz + d where the denominators do not vanish).
    Auto k f M        f(M z) = j(M, z)^k f(z) for all z
    auto_one, auto_mul, auto_inv     Auto holds for I, is closed under products, passes to a right inverse
    auto_gen          Auto f S, Auto f T ⇒ Auto f M for every M in ⟨S, T⟩
    auto_sl2z         Auto f S, Auto f T ⇒ Auto f M for every M with det M = 1   (modular of weight k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SL2ZInv

namespace LibAutoFactor
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSL2ZInv

variable {H V : Type} (K : CRing V) (act : M2 Int → H → H) (j : M2 Int → H → V)
  (hact : ∀ P Q z, act (mmul Z P Q) z = act P (act Q z)) (hone : ∀ z, act (id2 Z) z = z)
  (hj : ∀ P Q z, j (mmul Z P Q) z = K.mul (j P (act Q z)) (j Q z)) (hj1 : ∀ z, j (id2 Z) z = K.one)

theorem pw_mul' (a b : V) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul' a b n]; lib_ring

theorem pw_one' : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [pw_one' n]; lib_ring

/-- Weight-k automorphy of f : H → V under M. -/
def Auto (k : Nat) (f : H → V) (M : M2 Int) : Prop := ∀ z, f (act M z) = K.mul (pw K (j M z) k) (f z)

include hone hj1 in
theorem auto_one (k : Nat) (f : H → V) : Auto K act j k f (id2 Z) := fun z => by
  rw [hone, hj1, pw_one']; lib_ring

include hact hj in
theorem auto_mul (k : Nat) (f : H → V) {P Q : M2 Int} (hP : Auto K act j k f P) (hQ : Auto K act j k f Q) :
    Auto K act j k f (mmul Z P Q) := fun z => by
  rw [hact, hP, hQ, hj, pw_mul']; lib_ring

include hact hone hj hj1 in
/-- Automorphy passes from P to P' when P P' = I. -/
theorem auto_inv (k : Nat) (f : H → V) {P P' : M2 Int} (hPP : mmul Z P P' = id2 Z) (hP : Auto K act j k f P) :
    Auto K act j k f P' := fun z => by
  have e1 : f z = K.mul (pw K (j P (act P' z)) k) (f (act P' z)) := by
    rw [← hP, ← hact, hPP, hone]
  have e2 : K.mul (j P (act P' z)) (j P' z) = K.one := by rw [← hj, hPP, hj1]
  calc f (act P' z) = K.mul (pw K K.one k) (f (act P' z)) := by rw [pw_one']; lib_ring
    _ = K.mul (pw K (K.mul (j P (act P' z)) (j P' z)) k) (f (act P' z)) := by rw [e2]
    _ = K.mul (pw K (j P' z) k) (K.mul (pw K (j P (act P' z)) k) (f (act P' z))) := by rw [pw_mul']; lib_ring
    _ = _ := by rw [← e1]

theorem t_ti : mmul Z (e12 Z Z.one) (e12 Z (Z.neg Z.one)) = id2 Z := by
  rw [e12_add]; apply m2_ext <;> (dsimp only [e12, id2]; try lib_ring)

include hact hone hj hj1 in
theorem auto_gen (k : Nat) (f : H → V) (hS : Auto K act j k f sS) (hT : Auto K act j k f (e12 Z Z.one)) :
    ∀ {M : M2 Int}, Gen M → Auto K act j k f M
  | _, Gen.one => auto_one K act j hone hj1 k f
  | _, Gen.s => hS
  | _, Gen.t => hT
  | _, Gen.ti => auto_inv K act j hact hone hj hj1 k f t_ti hT
  | _, Gen.mul hP hQ => auto_mul K act j hact hj k f (auto_gen k f hS hT hP) (auto_gen k f hS hT hQ)

include hact hone hj hj1 in
/-- **Modularity is checked on S and T**: weight-k automorphy under S and T gives it under SL_2(ℤ). -/
theorem auto_sl2z (k : Nat) (f : H → V) (hS : Auto K act j k f sS) (hT : Auto K act j k f (e12 Z Z.one))
    (M : M2 Int) (hdet : det2 Z M = Z.one) : Auto K act j k f M :=
  auto_gen K act j hact hone hj hj1 k f hS hT (sl2z_gen M hdet)

end LibAutoFactor

#print axioms LibAutoFactor.pw_mul'
#print axioms LibAutoFactor.pw_one'
#print axioms LibAutoFactor.auto_one
#print axioms LibAutoFactor.auto_mul
#print axioms LibAutoFactor.auto_inv
#print axioms LibAutoFactor.t_ti
#print axioms LibAutoFactor.auto_gen
#print axioms LibAutoFactor.auto_sl2z
