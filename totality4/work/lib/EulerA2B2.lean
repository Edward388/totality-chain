/-
  lib/EulerA2B2.lean — T46 shared library (G1715, G1716, G1718, G1719): consequences of the cubic Jacobi sum
  for primes p ≡ 1 (mod 3).

    rep_even       x² − xy + y² = (x − c)² + 3c²  when y = 2c
    euler_a2_3b2   p = a² + 3b²
    gauss_four_p_nat  4p = L² + 27M² with L ≡ 1 (mod 3) and M = ofNat M′
    sig_one_phi    σ₁ = id on ℤ[ζ_ℓ]
    norm_J_cubic   ℓ = 3: the primary J has N(J) = p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussFourP
import lib.Hensel2
import lib.NormModEll

namespace LibEulerA2B2
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibEulerCrit LibZp

def two : Int := LibInt.intR.add LibInt.intR.one LibInt.intR.one
def three : Int := LibInt.intR.add LibInt.intR.one two

/-- x² − xy + y² -/
def Q (x y : Int) : Int := LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul x x) (LibInt.intR.neg (LibInt.intR.mul x y))) (LibInt.intR.mul y y)

/-- a² + 3b² -/
def E (a b : Int) : Int := LibInt.intR.add (LibInt.intR.mul a a) (LibInt.intR.mul three (LibInt.intR.mul b b))

theorem rep_even (x c : Int) : Q x (LibInt.intR.mul two c) = E (LibInt.intR.add x (LibInt.intR.neg c)) c := by
  unfold Q E three two; lib_ring

theorem Q_swap (x y : Int) : Q x y = Q y x := by unfold Q; lib_ring

theorem Q_shift (x y : Int) : Q x y = Q y (LibInt.intR.add y (LibInt.intR.neg x)) := by unfold Q; lib_ring

theorem parity' (z : Int) : ∃ d, z = LibInt.intR.mul two d ∨ z = LibInt.intR.add (LibInt.intR.mul two d) LibInt.intR.one := by
  obtain ⟨d, h⟩ := LibHensel2.int_parity z
  exact ⟨d, h⟩

/-- **Every value of x² − xy + y² is of the form a² + 3b².** -/
theorem Q_to_E (x y : Int) : ∃ a b : Int, Q x y = E a b := by
  obtain ⟨b, hb⟩ := parity' y
  cases hb with
  | inl hy => exact ⟨_, _, hy ▸ rep_even x b⟩
  | inr hy =>
    obtain ⟨a, ha⟩ := parity' x
    cases ha with
    | inl hx => exact ⟨_, _, (Q_swap x y).trans (hx ▸ rep_even y a)⟩
    | inr hx =>
      have e : LibInt.intR.add y (LibInt.intR.neg x) = LibInt.intR.mul two (LibInt.intR.add b (LibInt.intR.neg a)) := by
        rw [hx, hy]; unfold two; lib_ring
      exact ⟨_, _, (Q_shift x y).trans ((congrArg (Q y) e).trans (rep_even y (LibInt.intR.add b (LibInt.intR.neg a))))⟩

/-- **p ≡ 1 (mod 3) prime ⇒ p = a² + 3b².** -/
theorem euler_a2_3b2 (m : Nat) (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) :
    ∃ a b : Int, Int.ofNat (k m + 1) = E a b := by
  obtain ⟨r, s, h⟩ := LibGaussFourP.cubic_rep m hp M hM
  obtain ⟨a, b, hab⟩ := Q_to_E (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) r))
    (LibInt.intR.mul (Int.ofNat 3) s)
  exact ⟨a, b, h.trans hab⟩

/-- **M ≥ 0 in 4p = L² + 27M².** -/
theorem gauss_four_p_nat (m : Nat) (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) :
    ∃ (L : Int) (N : Nat), (∃ r : Int, L = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (Int.ofNat 3) r)) ∧
      LibInt.intR.mul (Int.ofNat 4) (Int.ofNat (k m + 1))
        = LibInt.intR.add (LibInt.intR.mul L L) (LibInt.intR.mul (Int.ofNat 27) (LibInt.intR.mul (Int.ofNat N) (Int.ofNat N))) := by
  obtain ⟨L, N, hL, h⟩ := LibGaussFourP.gauss_four_p m hp M hM
  cases N with
  | ofNat n => exact ⟨L, n, hL, h⟩
  | negSucc n => exact ⟨L, n + 1, hL, h⟩

/-- **σ₁ = id.** -/
theorem sig_one_phi (n : Nat) (hn : 1 ≤ n) (A : TP Int n) : sig n 1 A = A :=
  LibNormModEll.hom_ext n hn (phiR n) (sig n 1) (fun X => X) (sig_hom n hn 1 1 0 (by lib_nat))
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun c => LibNormGal.sig_c' n 1 c)
    ((sig_t n hn 1).trans (show (phiR n).mul (phiR n).one (tt LibInt.intR n) = tt LibInt.intR n by lib_ring)) A

/-- **ℓ = 3: J·σ₂J = p ⇒ N(J) = p.** -/
theorem norm_J_cubic (J : TP Int 1) (p : Int) (hJ : (phiR 1).mul J (sig 1 2 J) = mono LibInt.intR 1 0 p) :
    LibNormPhi.nP 1 J = p := by
  have e := LibConjProd.conj_prod 1 (Nat.le_refl 1) LibPair59.P3 J
  have e2 : LibConjProd.cprod 1 J = (phiR 1).mul J (sig 1 2 J) := by
    show (phiR 1).mul (sig 1 1 J) ((phiR 1).mul (sig 1 2 J) (phiR 1).one) = _
    rw [sig_one_phi 1 (Nat.le_refl 1)]; generalize sig 1 2 J = S; lib_ring
  rw [e2, hJ] at e
  exact (LibGaussStar.mono_inj 1 _ _ e).symm

end LibEulerA2B2

#print axioms LibEulerA2B2.rep_even
#print axioms LibEulerA2B2.Q_swap
#print axioms LibEulerA2B2.Q_shift
#print axioms LibEulerA2B2.parity'
#print axioms LibEulerA2B2.Q_to_E
#print axioms LibEulerA2B2.euler_a2_3b2
#print axioms LibEulerA2B2.gauss_four_p_nat
#print axioms LibEulerA2B2.sig_one_phi
#print axioms LibEulerA2B2.norm_J_cubic
