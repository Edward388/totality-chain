/-
  lang/Sign3 — T48, cycle 737: **the sign: S = −2 Re π** for 256a at p ≡ 1 (mod 8) (i² = −1, s² = −i in 𝔽_p), π ∈ H8 of norm p:
    t1_two    T(1) = 2S                       (Curve256Split.t_one, t_m1; χ(σ³h) = χ(si) = χ(s))
    bad       a = 8e + c, b = 4f + d in an H8 class, a² + 2b² = p, 4a = p − 5 + 16K is impossible (residue 2 or 8 mod 16)
    sign256   Σ_z χ(z³ + 4z² + 2z) = −2 Re π          (Sign2.t1_mod, Curve256Split.curve256_split_sq)
  With Curve256Inert (p ≡ 5, 7 mod 8) this is the 256a curve side at every p ≢ 3 (mod 8).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Sign2
import lang.HeckeEig

namespace Sign3

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem t1_two (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) : Jac1.T m (ring (2 * m + 1 + 1)).one = 2 * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) := by
  obtain ⟨hi0, hs0, hsi, h2⟩ := Genus2.nz m hpr h hh i s hi hs
  have hsg : ((K m).mul ((K m).add s s) i) ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => hsi (by
    have : (K m).mul ((K m).add (K m).one (K m).one) ((K m).mul s i) = (K m).zero := by rw [← e0]; lib_ring
    rcases G4Gen.mul_eq_zero m hpr _ _ this with e1 | e1
    · exact absurd e1 h2
    · exact e1)
  have hci : chi m i = 1 := by rw [← Genus2.c5b m i s hi hs]; exact QChar.chi_sq m hpr _ hsi
  have hc : chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) = chi m s := by
    rw [show ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul s i) ((K m).add h h)) by lib_ring, hh,
      Genus2.chi_sq_mul m hpr _ _ hsg, show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul s i) (K m).one = (ring (2 * m + 1 + 1)).mul s i by lib_ring, chi_mul m hpr, hci]; lib_int
  have e1 := Curve256Split.t_one m hpr i s hi hs hs0
  have e2 := Curve256Split.t_m1 m hpr h hh i s hi hs
  rw [e1, hc] at e2
  have hss := Jac5.chi_unit m hpr s hs0
  calc Jac1.T m (ring (2 * m + 1 + 1)).one = (chi m s * chi m s) * Jac1.T m (ring (2 * m + 1 + 1)).one := by rw [hss]; lib_int
    _ = chi m s * (chi m s * Jac1.T m (ring (2 * m + 1 + 1)).one) := by lib_int
    _ = chi m s * (2 * (chi m s * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)))) := by rw [e2]
    _ = 2 * ((chi m s * chi m s) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m))) := by lib_int
    _ = _ := by rw [hss]; lib_int

theorem bad (a b P Kq e f : Int) (c d r : Nat) (q0 : Int) (h1 : a = 8 * e + Int.ofNat c) (h2 : b = 4 * f + Int.ofNat d)
    (hP : a * a + 2 * (b * b) = P) (hK : 4 * a = P + -5 + 16 * Kq) (hr0 : 0 < r) (hr : r < 16)
    (hcst : Int.ofNat c * Int.ofNat c + 2 * (Int.ofNat d * Int.ofNat d) + -(4 * Int.ofNat c) + -5 = 16 * q0 + Int.ofNat r) : False := by
  apply HeckeEig.nd 16 r (-Kq + -(4 * (e * e) + Int.ofNat c * e + 2 * (f * f) + Int.ofNat d * f + -(2 * e) + q0))
  · show (16 : Int) * _ = _
    have hz : a * a + 2 * (b * b) + -(4 * a) + -5 = -(16 * Kq) := by rw [hP, hK]; lib_int
    rw [h1, h2] at hz
    calc (16 : Int) * (-Kq + -(4 * (e * e) + Int.ofNat c * e + 2 * (f * f) + Int.ofNat d * f + -(2 * e) + q0))
        = -(16 * Kq) + -((8 * e + Int.ofNat c) * (8 * e + Int.ofNat c) + 2 * ((4 * f + Int.ofNat d) * (4 * f + Int.ofNat d)) + -(4 * (8 * e + Int.ofNat c)) + -5)
          + (Int.ofNat c * Int.ofNat c + 2 * (Int.ofNat d * Int.ofNat d) + -(4 * Int.ofNat c) + -5 + -(16 * q0)) := by lib_int
      _ = Int.ofNat r := by rw [hz, hcst]; lib_int
  · exact hr0
  · exact hr

/-- **S = −2 Re π** for 256a at p ≡ 1 (mod 8). -/
theorem sign256 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) (g : Zp (2 * m + 1 + 1)) (hg : chi m g = -1)
    (π : Int × Int) (hπ : Sq2Euclid.nrm π = 2 * m + 1 + 1 + 1) (pπ : Sq2Prim8.Prim8 π) :
    (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) = -(2 * π.1) := by
  have hsq := Curve256Split.curve256_split_sq m hpr h hh i s hi hs g hg π hπ
  obtain ⟨Kq, hKq⟩ := Sign2.t1_mod m hpr h hh i s hi hs
  rw [t1_two m hpr h hh i s hi hs] at hKq
  have hP : π.1 * π.1 + 2 * (π.2 * π.2) = JacobMoment.P m := (Sq2Euclid.nrm_cast π).symm.trans (congrArg Int.ofNat hπ)
  generalize (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) = S at hsq hKq ⊢
  have hprod : (S + -(2 * π.1)) * (S + 2 * π.1) = 0 := by
    rw [show (S + -(2 * π.1)) * (S + 2 * π.1) = S * S + -(4 * (π.1 * π.1)) by lib_int, hsq]; lib_int
  cases LibInt.int_noZD _ _ hprod with
  | inl e =>
    exfalso
    have hS : S = 2 * π.1 := by
      calc S = (S + -(2 * π.1)) + 2 * π.1 := by lib_int
        _ = 2 * π.1 := by rw [e, Genus2.zeroI]; lib_int
    have hK : 4 * π.1 = JacobMoment.P m + -5 + 16 * Kq := by rw [← hKq, hS]; lib_int
    rcases pπ with ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩ | ⟨e, f, h1, h2⟩
    · exact bad _ _ _ _ _ _ 1 0 8 (-1) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
    · exact bad _ _ _ _ _ _ 3 0 8 (-1) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
    · exact bad _ _ _ _ _ _ 5 1 2 (0) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
    · exact bad _ _ _ _ _ _ 5 2 8 (0) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
    · exact bad _ _ _ _ _ _ 5 3 2 (1) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
    · exact bad _ _ _ _ _ _ 7 1 2 (1) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
    · exact bad _ _ _ _ _ _ 7 2 8 (1) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
    · exact bad _ _ _ _ _ _ 7 3 2 (2) h1 h2 hP hK (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl
  | inr e =>
    calc S = (S + 2 * π.1) + -(2 * π.1) := by lib_int
      _ = -(2 * π.1) := by rw [e, Genus2.zeroI]; lib_int

end Sign3

#print axioms Sign3.t1_two
#print axioms Sign3.bad
#print axioms Sign3.sign256
