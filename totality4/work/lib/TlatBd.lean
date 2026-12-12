/-
  lib/TlatBd.lean — T46 shared library: the level-raising operator B_d f(ω) = f(diag(d, 1) ω) on lattice functions
  (the map from oldforms of level N to level N d), and its interaction with U_p.
    bd_move       diag(d,1) [[a, b], [d c', e]] = [[a, d b], [c', e]] diag(d,1)
    bd_G0         f Gamma_0(N)-invariant ⇒ B_d f Gamma_0(N d)-invariant
    bd_bd         B_d (B_e f) = B_(e d) f
    bd_Tinv       f invariant under all T^t ⇒ so is B_d f
    sum_const_rng Σ_{b<n} c = n c
    up_bd         f invariant under all T^t ⇒ U_n (B_n f)(ω) = n f(n ω)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUp2

namespace LibTlatBd
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibHeckeLattice LibGamma0 LibHeckeAct
  LibTlatUp2 LibHeckePPs LibCastZ

theorem bd_move (d : Nat) (a b c' e : Int) :
    mmul Z (U d 0 1) ⟨a, b, Z.mul (d : Int) c', e⟩ = mmul Z ⟨a, Z.mul (d : Int) b, c', e⟩ (U d 0 1) := by
  apply m2_ext
  · show Z.add (Z.mul (d : Int) a) (Z.mul Z.zero (Z.mul (d : Int) c')) = Z.add (Z.mul a (d : Int)) (Z.mul (Z.mul (d : Int) b) Z.zero)
    lib_ring
  · show Z.add (Z.mul (d : Int) b) (Z.mul Z.zero e) = Z.add (Z.mul a Z.zero) (Z.mul (Z.mul (d : Int) b) Z.one); lib_ring
  · show Z.add (Z.mul Z.zero a) (Z.mul Z.one (Z.mul (d : Int) c')) = Z.add (Z.mul c' (d : Int)) (Z.mul e Z.zero); lib_ring
  · show Z.add (Z.mul Z.zero b) (Z.mul Z.one e) = Z.add (Z.mul c' Z.zero) (Z.mul e Z.one); lib_ring

theorem u_diag (d e : Nat) : mmul Z (U e 0 1) (U d 0 1) = U (e * d) 0 1 := by
  apply m2_ext
  · show Z.add (Z.mul (e : Int) (d : Int)) (Z.mul Z.zero Z.zero) = ((e * d : Nat) : Int)
    rw [Int.natCast_mul]; show _ = Z.mul (e : Int) (d : Int); lib_ring
  · show Z.add (Z.mul (e : Int) Z.zero) (Z.mul Z.zero Z.one) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero (d : Int)) (Z.mul Z.one Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero Z.zero) (Z.mul Z.one Z.one) = Z.one; lib_ring

theorem diag_T (d : Nat) (t : Int) : mmul Z (U d 0 1) (e12 Z t) = mmul Z (e12 Z (Z.mul (d : Int) t)) (U d 0 1) := by
  apply m2_ext
  · show Z.add (Z.mul (d : Int) Z.one) (Z.mul Z.zero Z.zero) = Z.add (Z.mul Z.one (d : Int)) (Z.mul (Z.mul (d : Int) t) Z.zero)
    lib_ring
  · show Z.add (Z.mul (d : Int) t) (Z.mul Z.zero Z.one) = Z.add (Z.mul Z.one Z.zero) (Z.mul (Z.mul (d : Int) t) Z.one); lib_ring
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul Z.one Z.zero) = Z.add (Z.mul Z.zero (d : Int)) (Z.mul Z.one Z.zero); lib_ring
  · show Z.add (Z.mul Z.zero t) (Z.mul Z.one Z.one) = Z.add (Z.mul Z.zero Z.zero) (Z.mul Z.one Z.one); lib_ring

theorem diag_U (n b : Nat) : mmul Z (U n 0 1) (U 1 b n) = mmul Z (U n 0 n) (e12 Z (b : Int)) := by
  apply m2_ext
  · show Z.add (Z.mul (n : Int) Z.one) (Z.mul Z.zero Z.zero) = Z.add (Z.mul (n : Int) Z.one) (Z.mul Z.zero Z.zero); rfl
  · show Z.add (Z.mul (n : Int) (b : Int)) (Z.mul Z.zero (n : Int)) = Z.add (Z.mul (n : Int) (b : Int)) (Z.mul Z.zero Z.one); lib_ring
  · show Z.add (Z.mul Z.zero Z.one) (Z.mul Z.one Z.zero) = Z.add (Z.mul Z.zero Z.one) (Z.mul (n : Int) Z.zero); lib_ring
  · show Z.add (Z.mul Z.zero (b : Int)) (Z.mul Z.one (n : Int)) = Z.add (Z.mul Z.zero (b : Int)) (Z.mul (n : Int) Z.one); lib_ring

section
variable {V : Type} (K : CRing V)

/-- The level-raising operator B_d. -/
def Bd (d : Nat) (f : V × V → V) (ω : V × V) : V := f (actC K (U d 0 1) ω)

/-- **B_d maps Gamma_0(N)-invariant functions to Gamma_0(N d)-invariant ones.** -/
theorem bd_G0 (Nl d : Nat) (f : V × V → V) (hf : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z ((Nl * d : Nat) : Int) γ) (ω : V × V) : Bd K d f (actC K γ ω) = Bd K d f ω := by
  obtain ⟨a, b, c, e⟩ := γ
  obtain ⟨k, hk⟩ := hγ.2
  have hc : c = Z.mul (d : Int) (Z.mul (Nl : Int) k) := by
    rw [show c = Z.mul ((Nl * d : Nat) : Int) k from hk, Int.natCast_mul]; show Z.mul (Z.mul _ _) k = _; lib_ring
  have hdet : Z.add (Z.mul a e) (Z.neg (Z.mul b c)) = Z.one := hγ.1
  unfold Bd
  rw [← actC_mul, hc, bd_move, actC_mul]
  refine hf _ ⟨?_, ⟨k, rfl⟩⟩ _
  show Z.add (Z.mul a e) (Z.neg (Z.mul (Z.mul (d : Int) b) (Z.mul (Nl : Int) k))) = Z.one
  rw [← hdet, hc]; lib_ring

theorem bd_bd (d e : Nat) (f : V × V → V) (ω : V × V) : Bd K d (Bd K e f) ω = Bd K (e * d) f ω := by
  unfold Bd
  rw [← actC_mul, u_diag]

theorem bd_Tinv (d : Nat) (f : V × V → V) (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (t : Int) (ω : V × V) :
    Bd K d f (actC K (e12 Z t) ω) = Bd K d f ω := by
  unfold Bd
  rw [← actC_mul, diag_T, actC_mul, hfT]

theorem sum_const_rng (c : V) : ∀ n, sum (toSemi K) (fun _ => c) (rng n) = K.mul (castZ K (n : Int)) c
  | 0 => by show K.zero = K.mul (castZ K 0) c; rw [castZ_zero']; lib_ring
  | n + 1 => by
    rw [sum_rng_succ, sum_const_rng c n]
    show K.add (K.mul (castZ K (n : Int)) c) c = K.mul (castZ K ((n : Int) + 1)) c
    rw [castZ_add, castZ_one']; lib_ring

theorem act_scalar (n : Nat) (ω : V × V) : actC K (U n 0 n) ω = scl K (castZ K (n : Int)) ω := by
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K (n : Int)) ω.1) (K.mul (castZ K 0) ω.2) = K.mul (castZ K (n : Int)) ω.1
    rw [castZ_zero']; lib_ring
  · show K.add (K.mul (castZ K 0) ω.1) (K.mul (castZ K (n : Int)) ω.2) = K.mul (castZ K (n : Int)) ω.2
    rw [castZ_zero']; lib_ring

/-- **U_n B_n = n · (scaling by n)** on translation-invariant functions. -/
theorem up_bd (n : Nat) (f : V × V → V) (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (ω : V × V) :
    Uq K n (Bd K n f) ω = K.mul (castZ K (n : Int)) (f (scl K (castZ K (n : Int)) ω)) := by
  unfold Uq Bd
  rw [sum_ext (toSemi K) _ (fun _ => f (scl K (castZ K (n : Int)) ω)) (fun b => by
    rw [← actC_mul, diag_U, actC_mul, act_scalar, ← LibTlatHomog.actC_scl, hfT]), sum_const_rng]
end

end LibTlatBd

#print axioms LibTlatBd.bd_move
#print axioms LibTlatBd.u_diag
#print axioms LibTlatBd.diag_T
#print axioms LibTlatBd.diag_U
#print axioms LibTlatBd.bd_G0
#print axioms LibTlatBd.bd_bd
#print axioms LibTlatBd.bd_Tinv
#print axioms LibTlatBd.sum_const_rng
#print axioms LibTlatBd.act_scalar
#print axioms LibTlatBd.up_bd
