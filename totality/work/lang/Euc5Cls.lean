/-
  lang/Euc5Cls — T49 (ℓ = 5, assembly): **primary irreducibles prime to λ are of degree one or have real square**.
  N(x) ≡ ev_D(x)_1^4 (mod 5) (ev_D of the norm, σ_c fixes ev_D(·)_1), so λ ∤ π excludes p = 5. For π | p with
  p ≡ 1 (mod 5) the norm is p (Euc5Deg1); for p ≡ 2, 3 (Euc5F23) and p ≡ 4 (Euc5F2) σ₄(π²) = π².
    evD1_nm, x4_zero, lam_nm, cls
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), concrete values by rfl, no axioms.
-/
import lang.Euc5Sg2P
import lang.Euc5F23
import lang.Euc5Deg1
import lang.Euc5Rat
import lib.RingTac
import lib.Semi

namespace Euc5Cls

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob Euc5Ev Euc5PUnit Euc5DCj Euc5Fact
open Euc5Gcd (Dvd')
open Euc5Rat (zI)
open LibRing (castZ castN)

/-- **N(x) ≡ ev_D(x)_1^4 (mod 5).** -/
theorem evD1_nm : ∀ x : Int × Int × Int × Int, castZ (ring 4) (Euc5Bal.Nq x)
    = (ring 4).mul ((ring 4).mul ((ring 4).mul (evD x).1 (evD x).1) (evD x).1) (evD x).1
  | (a, b, c, d) => by
    have e1 : (evD (Euc5Norm.Nm (a, b, c, d))).1 = castZ (ring 4) (Euc5Bal.Nq (a, b, c, d)) := by
      rw [Euc5Norm.nm_coord]
      show (evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) (Euc5Form.N5 a b c d, 0, 0, 0))).1 = castZ (ring 4) (Euc5Form.N5 a b c d)
      rw [z_form, cm_D, ev_base]
      show (ring 4).add ((ring 4).add ((ring 4).add (castZ (ring 4) (Euc5Form.N5 a b c d)) (castZ (ring 4) 0)) (castZ (ring 4) 0))
        (castZ (ring 4) 0) = _
      rw [show castZ (ring 4) 0 = (ring 4).zero from rfl]
      lib_ring
    have e2 : (evD (Euc5Norm.Nm (a, b, c, d))).1
        = (ring 4).mul ((ring 4).mul ((ring 4).mul (evD (a, b, c, d)).1 (evD (a, b, c, d)).1) (evD (a, b, c, d)).1) (evD (a, b, c, d)).1 := by
      unfold Euc5Norm.Nm
      rw [evD_mul, evD_mul, evD_mul]
      show (ring 4).mul ((ring 4).mul ((ring 4).mul (evD (a, b, c, d)).1 (evD (Euc5Norm.cj (a, b, c, d))).1)
        (evD (Euc5Norm.sg2 (a, b, c, d))).1) (evD (Euc5Norm.sg3 (a, b, c, d))).1 = _
      rw [show Euc5Norm.cj (a, b, c, d) = Euc5Cj.cj (a, b, c, d) from rfl,
        show Euc5Norm.sg3 (a, b, c, d) = Euc5Cj.cj (Euc5Norm.sg2 (a, b, c, d)) from rfl,
        evD_cj (a, b, c, d), evD_cj (Euc5Norm.sg2 (a, b, c, d)), Euc5Sg2P.evD_sg2 (a, b, c, d)]
    exact e1.symm.trans e2

theorem x4_zero (x : Zp 4) (h : (ring 4).mul ((ring 4).mul ((ring 4).mul x x) x) x = (ring 4).zero) : x = (ring 4).zero :=
  have hF := ZMod.nozd 3 CubicFive.five_prime
  match hF _ _ h with
  | Or.inr h1 => h1
  | Or.inl h1 =>
    match hF _ _ h1 with
    | Or.inr h2 => h2
    | Or.inl h2 =>
      match hF _ _ h2 with
      | Or.inl h3 => h3
      | Or.inr h3 => h3

set_option maxRecDepth 100000 in
/-- **λ ∤ π ⇒ N π is not a power of 5.** -/
theorem lam_nm (π : Int × Int × Int × Int) (hlam : (evD π).1 ≠ (ring 4).zero) (f : Nat) (hf1 : 1 ≤ f) (hf4 : f ≤ 4)
    (hN : Euc5Bal.Nq π = Int.ofNat (5 ^ f)) : False := by
  have e := evD1_nm π
  rw [hN] at e
  have z0 : castZ (ring 4) (Int.ofNat (5 ^ f)) = (ring 4).zero := by
    match f, hf1, hf4 with
    | 0, h, _ => exact absurd h (fun h' => nomatch h')
    | 1, _, _ => rfl
    | 2, _, _ => rfl
    | 3, _, _ => rfl
    | 4, _, _ => rfl
    | f + 5, _, h => exact absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 f)) h'))
  rw [z0] at e
  exact hlam (x4_zero _ e.symm)

/-- **classification**: degree one (N π = p ≡ 1 mod 5) or σ₄(π²) = π². -/
theorem cls (π : Int × Int × Int × Int) (hI : Irr π) (hP : PrimAlpha1.Prim 3 (lift π)) (hlam : (evD π).1 ≠ (ring 4).zero) :
    (∃ t k, (∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1) ∧ t + 1 = 5 * (k + 1) ∧
        Dvd' π (zI (Int.ofNat (t + 1 + 1))) ∧ Euc5Bal.Nq π = Int.ofNat (t + 1 + 1)) ∨
      Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul π π) = (Cyclo5.cyc5 LibInt.intR).mul π π := by
  obtain ⟨t, hq, hdp, f, hf1, hf4, hN⟩ := Euc5Rat.rat_prime π hI
  obtain ⟨q, hq5⟩ := ZMod.md_spec 4 (t + 2)
  have hlt := ZMod.md_lt 4 (t + 2)
  match hr : ZMod.md 4 (t + 2) with
  | 0 =>
    rw [hr] at hq5
    match hq 5 ⟨q, hq5.trans (by lib_nat)⟩ with
    | Or.inl h => exact absurd (Nat.succ.inj h) (fun h' => Nat.noConfusion h')
    | Or.inr h =>
      have h5 : t + 2 = 5 := h.symm
      rw [h5] at hN
      exact absurd hN (fun hN' => lam_nm π hlam f hf1 hf4 hN')
  | 1 =>
    rw [hr] at hq5
    match q, hq5 with
    | 0, h => exact absurd (Nat.succ.inj h) (fun h' => Nat.noConfusion h')
    | k + 1, h =>
      have ht : t + 1 = 5 * (k + 1) := Nat.succ.inj (h.trans (by lib_nat))
      exact Or.inl ⟨t, k, hq, ht, hdp, Euc5Deg1.deg1 t k hq ht π hI hdp f hf1 hN⟩
  | 2 =>
    rw [hr] at hq5
    exact Or.inr (Euc5F23.f23_sq t q hq (Or.inl (hq5.trans (by lib_nat))) π hI hdp hP hlam)
  | 3 =>
    rw [hr] at hq5
    exact Or.inr (Euc5F23.f23_sq t q hq (Or.inr (hq5.trans (by lib_nat))) π hI hdp hP hlam)
  | 4 =>
    rw [hr] at hq5
    exact Or.inr (Euc5F2.f2_sq t q hq (hq5.trans (by lib_nat)) π hI hdp hP hlam)
  | r + 5 =>
    rw [hr] at hlt
    exact absurd hlt (fun h' => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 r) h'))

end Euc5Cls

#print axioms Euc5Cls.evD1_nm
#print axioms Euc5Cls.x4_zero
#print axioms Euc5Cls.lam_nm
#print axioms Euc5Cls.cls
