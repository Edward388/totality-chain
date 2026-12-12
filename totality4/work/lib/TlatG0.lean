/-
  lib/TlatG0.lean — T46 shared library: Hecke operators of index prime to the level preserve Gamma_0(N)-invariance
  (lattice form, lib/HeckeLattice), and they multiply on Gamma_0(N)-invariant functions.
    g0_move           U_x γ = γ' U_y, γ ∈ Gamma_0(N), det γ' = 1, gcd(n, N) = 1 ⇒ γ' ∈ Gamma_0(N)
                      (lower-left entries: D_x c = c' A_y, and A_y | n is prime to N)
    hecke_lattice_G0  f Gamma_0(N)-invariant, gcd(n, N) = 1 ⇒ T_n f Gamma_0(N)-invariant
    hecke_mul_G0      f Gamma_0(N)-invariant, gcd(m, n) = 1 ⇒ T_m (T_n f) = T_mn f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatLin

namespace LibTlatG0
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeBox LibHeckeSum
  LibHeckeLattice LibHeckeMul LibCRTList LibCopDiv LibGamma0

theorem nat_dvd_int (N : Nat) (c : Int) (h : N ∣ c.natAbs) : dv Z (N : Int) c := by
  obtain ⟨t, ht⟩ := h
  cases Int.natAbs_eq c with
  | inl e => exact ⟨(t : Int), by rw [e, ht, Int.natCast_mul]; rfl⟩
  | inr e => exact ⟨Z.neg (t : Int), by
      rw [e, ht, Int.natCast_mul]; show Z.neg (Z.mul (N : Int) (t : Int)) = _; lib_ring⟩

/-- **Hecke moves stay in Gamma_0(N)** when the index is prime to N. -/
theorem g0_move (n N : Nat) (hc : cop (n + 1) N) {γ γ' : M2 Int} {x y : Tri} (hy : validB n y = true)
    (hγ : G0 Z (N : Int) γ) (hγ' : det2 Z γ' = Z.one) (e : mmul Z (Ut x) γ = mmul Z γ' (Ut y)) :
    G0 Z (N : Int) γ' := by
  refine ⟨hγ', ?_⟩
  obtain ⟨_, k, hk⟩ := hγ
  have e10 : Z.add (Z.mul Z.zero γ.m00) (Z.mul (x.2.2 : Int) γ.m10) = Z.add (Z.mul γ'.m10 (y.1 : Int)) (Z.mul γ'.m11 Z.zero) :=
    congrArg M2.m10 e
  have hc' : Z.mul γ'.m10 (y.1 : Int) = Z.mul (N : Int) (Z.mul (x.2.2 : Int) k) := by
    rw [← show Z.add (Z.mul γ'.m10 (y.1 : Int)) (Z.mul γ'.m11 Z.zero) = Z.mul γ'.m10 (y.1 : Int) by lib_ring, ← e10, hk]
    lib_ring
  have hd : N ∣ γ'.m10.natAbs * y.1 := ⟨(Z.mul (x.2.2 : Int) k).natAbs, by
    calc γ'.m10.natAbs * y.1 = γ'.m10.natAbs * (y.1 : Int).natAbs := by rw [Int.natAbs_natCast]
      _ = (Z.mul γ'.m10 (y.1 : Int)).natAbs := (LibNormPiA.natAbs_mul _ _).symm
      _ = (Z.mul (N : Int) (Z.mul (x.2.2 : Int) k)).natAbs := by rw [hc']
      _ = (N : Int).natAbs * (Z.mul (x.2.2 : Int) k).natAbs := LibNormPiA.natAbs_mul _ _
      _ = N * (Z.mul (x.2.2 : Int) k).natAbs := by rw [Int.natAbs_natCast]⟩
  have hcop : cop N y.1 := cop_sub (cop_symm hc) ⟨1, (Nat.mul_one N).symm⟩ ⟨y.2.2, (valid_spec hy).1.symm⟩
  exact nat_dvd_int N _ (LibGcd.gauss hcop hd)

section
variable {V : Type} (K : CRing V)

/-- **T_n preserves Gamma_0(N)-invariance** for gcd(n, N) = 1 (lattice form). -/
theorem hecke_lattice_G0 (n N : Nat) (hc : cop (n + 1) N) (f : V × V → V)
    (hf : ∀ γ, G0 Z (N : Int) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (N : Int) γ) (ω : V × V) : Tlat K n f (actC K γ ω) = Tlat K n f ω := by
  unfold Tlat
  rw [sum_ext (toSemi K) _ (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (mmul Z (Ut x) γ) ω)))
    (fun x => by rw [actC_mul])]
  refine rel_sum' (toSemi K) (rB n γ) (box (n + 2)) (box (n + 2)) _ _ (fun x => ?_) (fun y => ?_) (fun x y hr => ?_)
  · cases hv : validB n x with
    | true => rw [count_x n γ hγ.1 x hv (toSemi K)]; exact (toSemi K).one_mul _
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
  · cases hv : validB n y with
    | true => rw [count_y n γ hγ.1 y hv (toSemi K)]; exact (toSemi K).one_mul _
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
  · obtain ⟨g1, hg1, e1⟩ := rel_of_rB hγ.1 hr
    have hg0 := g0_move n N hc (and_l (and_r hr)) hγ hg1 e1
    rw [and_l hr, and_l (and_r hr), e1, actC_mul, hf g1 hg0]

/-- **Multiplicativity on Gamma_0(N)-invariant functions.** -/
theorem hecke_mul_G0 (m' n' M' N : Nat) (hM : (m' + 1) * (n' + 1) = M' + 1) (hc : cop (m' + 1) (n' + 1))
    (f : V × V → V) (hf : ∀ γ, G0 Z (N : Int) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tlat K m' (fun w => Tlat K n' f w) ω = Tlat K M' f ω :=
  hecke_mul_T K m' n' M' hM hc f (fun b ω => hf _ (g0_e12 Z (N : Int) b) ω) ω
end

end LibTlatG0

#print axioms LibTlatG0.nat_dvd_int
#print axioms LibTlatG0.g0_move
#print axioms LibTlatG0.hecke_lattice_G0
#print axioms LibTlatG0.hecke_mul_G0
