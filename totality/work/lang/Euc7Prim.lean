/-
  lang/Euc7Prim — T49 (ℓ = 7, symbols step 2): **primary normalisation**. In D = 𝔽_7[π]/(π²) with z = 1 + π
  (PrimAlpha1), Φ_7(z) = 0, so Prim 5 (lift y) says (ev y).2 = 0 (Euc7Ev). Multiplying by ζ multiplies ev by z, and
  (1, k)·(a, b) = (a, ka + b); if λ = 1 − ζ does not divide x (a ≠ 0) some ζ^k x with k < 7 is primary.
    phi_D, ev_zeta, zp, ev_zp, prim_of, key, prim_exists
  Lean 4 core only, proofs by hand (lib_ring), concrete values by rfl, no axioms.
-/
import lang.Euc7Ev
import lang.PrimAlpha1
import lang.Euc7Nm

namespace Euc7Prim

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval CharSumGen
open Euc7Ev Euc7Gal Euc7Nm

theorem phi_D : Phi (PrimAlpha1.D 5) (PrimAlpha1.z 5) := rfl

theorem ev_zeta : evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) (0, 1, 0, 0, 0, 0)) = PrimAlpha1.z 5 := rfl

/-- ζ^k in ℤ[ζ_7]. -/
def zp (k : Nat) : Z7 := pw C7 (0, 1, 0, 0, 0, 0) k

theorem ev_zp (x : Z7) : ∀ k, evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) (C7.mul (zp k) x))
    = (PrimAlpha1.D 5).mul (pw (PrimAlpha1.D 5) (PrimAlpha1.z 5) k) (evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) x))
  | 0 => by
    show evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) (C7.mul C7.one x))
      = (PrimAlpha1.D 5).mul (PrimAlpha1.D 5).one _
    rw [show C7.mul C7.one x = x by lib_ring]
    lib_ring
  | k + 1 => by
    show evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) (C7.mul (C7.mul (zp k) (0, 1, 0, 0, 0, 0)) x))
      = (PrimAlpha1.D 5).mul ((PrimAlpha1.D 5).mul (pw (PrimAlpha1.D 5) (PrimAlpha1.z 5) k) (PrimAlpha1.z 5)) _
    rw [show C7.mul (C7.mul (zp k) (0, 1, 0, 0, 0, 0)) x = C7.mul (0, 1, 0, 0, 0, 0) (C7.mul (zp k) x) by lib_ring,
      cm_mul, ev_mul (PrimAlpha1.D 5) (PrimAlpha1.z 5) phi_D, ev_zeta, ev_zp x k]
    lib_ring

theorem prim_of (y : Z7)
    (h : (evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) y)).2 = (ring 6).zero) : PrimAlpha1.Prim 5 (lift y) := by
  show (CycEis.phz (PrimAlpha1.D 5) 6 (PrimAlpha1.z 5) (lift y)).2 = _
  rw [phz_lift (PrimAlpha1.D 5) (PrimAlpha1.z 5) phi_D]
  exact h

theorem key : ∀ a b : Zp 6, a ≠ (ring 6).zero →
    ∃ k, k < 7 ∧ ((PrimAlpha1.D 5).mul (pw (PrimAlpha1.D 5) (PrimAlpha1.z 5) k) (a, b)).2 = (ring 6).zero
  | ⟨0, _⟩, _, ha => absurd (Subtype.ext rfl) ha
  | ⟨1, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 6, rfl⟩
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨6, Nat.le_add_left 7 0, rfl⟩
  | ⟨1, _⟩, ⟨2, _⟩, _ => ⟨5, Nat.le_add_left 6 1, rfl⟩
  | ⟨1, _⟩, ⟨3, _⟩, _ => ⟨4, Nat.le_add_left 5 2, rfl⟩
  | ⟨1, _⟩, ⟨4, _⟩, _ => ⟨3, Nat.le_add_left 4 3, rfl⟩
  | ⟨1, _⟩, ⟨5, _⟩, _ => ⟨2, Nat.le_add_left 3 4, rfl⟩
  | ⟨1, _⟩, ⟨6, _⟩, _ => ⟨1, Nat.le_add_left 2 5, rfl⟩
  | ⟨2, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 6, rfl⟩
  | ⟨2, _⟩, ⟨1, _⟩, _ => ⟨3, Nat.le_add_left 4 3, rfl⟩
  | ⟨2, _⟩, ⟨2, _⟩, _ => ⟨6, Nat.le_add_left 7 0, rfl⟩
  | ⟨2, _⟩, ⟨3, _⟩, _ => ⟨2, Nat.le_add_left 3 4, rfl⟩
  | ⟨2, _⟩, ⟨4, _⟩, _ => ⟨5, Nat.le_add_left 6 1, rfl⟩
  | ⟨2, _⟩, ⟨5, _⟩, _ => ⟨1, Nat.le_add_left 2 5, rfl⟩
  | ⟨2, _⟩, ⟨6, _⟩, _ => ⟨4, Nat.le_add_left 5 2, rfl⟩
  | ⟨3, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 6, rfl⟩
  | ⟨3, _⟩, ⟨1, _⟩, _ => ⟨2, Nat.le_add_left 3 4, rfl⟩
  | ⟨3, _⟩, ⟨2, _⟩, _ => ⟨4, Nat.le_add_left 5 2, rfl⟩
  | ⟨3, _⟩, ⟨3, _⟩, _ => ⟨6, Nat.le_add_left 7 0, rfl⟩
  | ⟨3, _⟩, ⟨4, _⟩, _ => ⟨1, Nat.le_add_left 2 5, rfl⟩
  | ⟨3, _⟩, ⟨5, _⟩, _ => ⟨3, Nat.le_add_left 4 3, rfl⟩
  | ⟨3, _⟩, ⟨6, _⟩, _ => ⟨5, Nat.le_add_left 6 1, rfl⟩
  | ⟨4, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 6, rfl⟩
  | ⟨4, _⟩, ⟨1, _⟩, _ => ⟨5, Nat.le_add_left 6 1, rfl⟩
  | ⟨4, _⟩, ⟨2, _⟩, _ => ⟨3, Nat.le_add_left 4 3, rfl⟩
  | ⟨4, _⟩, ⟨3, _⟩, _ => ⟨1, Nat.le_add_left 2 5, rfl⟩
  | ⟨4, _⟩, ⟨4, _⟩, _ => ⟨6, Nat.le_add_left 7 0, rfl⟩
  | ⟨4, _⟩, ⟨5, _⟩, _ => ⟨4, Nat.le_add_left 5 2, rfl⟩
  | ⟨4, _⟩, ⟨6, _⟩, _ => ⟨2, Nat.le_add_left 3 4, rfl⟩
  | ⟨5, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 6, rfl⟩
  | ⟨5, _⟩, ⟨1, _⟩, _ => ⟨4, Nat.le_add_left 5 2, rfl⟩
  | ⟨5, _⟩, ⟨2, _⟩, _ => ⟨1, Nat.le_add_left 2 5, rfl⟩
  | ⟨5, _⟩, ⟨3, _⟩, _ => ⟨5, Nat.le_add_left 6 1, rfl⟩
  | ⟨5, _⟩, ⟨4, _⟩, _ => ⟨2, Nat.le_add_left 3 4, rfl⟩
  | ⟨5, _⟩, ⟨5, _⟩, _ => ⟨6, Nat.le_add_left 7 0, rfl⟩
  | ⟨5, _⟩, ⟨6, _⟩, _ => ⟨3, Nat.le_add_left 4 3, rfl⟩
  | ⟨6, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 6, rfl⟩
  | ⟨6, _⟩, ⟨1, _⟩, _ => ⟨1, Nat.le_add_left 2 5, rfl⟩
  | ⟨6, _⟩, ⟨2, _⟩, _ => ⟨2, Nat.le_add_left 3 4, rfl⟩
  | ⟨6, _⟩, ⟨3, _⟩, _ => ⟨3, Nat.le_add_left 4 3, rfl⟩
  | ⟨6, _⟩, ⟨4, _⟩, _ => ⟨4, Nat.le_add_left 5 2, rfl⟩
  | ⟨6, _⟩, ⟨5, _⟩, _ => ⟨5, Nat.le_add_left 6 1, rfl⟩
  | ⟨6, _⟩, ⟨6, _⟩, _ => ⟨6, Nat.le_add_left 7 0, rfl⟩
  | ⟨a + 7, h⟩, _, _ => absurd h (fun h' => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 a) h'))
  | ⟨_, _⟩, ⟨b + 7, h⟩, _ => absurd h (fun h' => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 b) h'))

/-- **Primary normalisation: λ ∤ x ⇒ some ζ^k x (k < 7) is primary.** -/
theorem prim_exists (x : Z7)
    (ha : (evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) x)).1 ≠ (ring 6).zero) :
    ∃ k, k < 7 ∧ PrimAlpha1.Prim 5 (lift (C7.mul (zp k) x)) :=
  match key (evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) x)).1
      (evF (PrimAlpha1.D 5) (PrimAlpha1.z 5) (cm (PrimAlpha1.D 5) x)).2 ha with
  | ⟨k, hk, h⟩ => ⟨k, hk, prim_of _ (by rw [ev_zp x k]; exact h)⟩

end Euc7Prim

#print axioms Euc7Prim.phi_D
#print axioms Euc7Prim.ev_zeta
#print axioms Euc7Prim.zp
#print axioms Euc7Prim.ev_zp
#print axioms Euc7Prim.prim_of
#print axioms Euc7Prim.key
#print axioms Euc7Prim.prim_exists
