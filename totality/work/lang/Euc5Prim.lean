/-
  lang/Euc5Prim — T49 (ℓ = 5, symbols step 6, u2): **primary normalisation**. In D = 𝔽_5[π]/(π²) with z = 1 + π
  (PrimAlpha1), Φ_5(z) = 0, so Prim 3 (lift y) says (ev y).2 = 0 (Euc5Ev). Multiplying by ζ multiplies ev by z, and
  (1, k)·(a, b) = (a, ka + b); if λ = 1 − ζ does not divide x (a ≠ 0) some ζ^k x with k < 5 is primary.
    phi_D, ev_zeta, zp, ev_zp, prim_of, key, prim_exists
  Lean 4 core only, proofs by hand (lib_ring), concrete values by rfl, no axioms.
-/
import lang.Euc5UBal
import lang.Euc5Ev
import lang.PrimAlpha1

namespace Euc5Prim

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval CharSumGen
open Euc5Ev

theorem phi_D : Phi (PrimAlpha1.D 3) (PrimAlpha1.z 3) := rfl

theorem ev_zeta : evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) (0, 1, 0, 0)) = PrimAlpha1.z 3 := rfl

/-- ζ^k in ℤ[ζ_5]. -/
def zp (k : Nat) : Int × Int × Int × Int := pw (Cyclo5.cyc5 LibInt.intR) (0, 1, 0, 0) k

theorem ev_zp (x : Int × Int × Int × Int) : ∀ k, evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) ((Cyclo5.cyc5 LibInt.intR).mul (zp k) x))
    = (PrimAlpha1.D 3).mul (pw (PrimAlpha1.D 3) (PrimAlpha1.z 3) k) (evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) x))
  | 0 => by
    show evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) ((Cyclo5.cyc5 LibInt.intR).mul (Cyclo5.cyc5 LibInt.intR).one x))
      = (PrimAlpha1.D 3).mul (PrimAlpha1.D 3).one _
    rw [show (Cyclo5.cyc5 LibInt.intR).mul (Cyclo5.cyc5 LibInt.intR).one x = x by lib_ring]
    lib_ring
  | k + 1 => by
    show evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (zp k) (0, 1, 0, 0)) x))
      = (PrimAlpha1.D 3).mul ((PrimAlpha1.D 3).mul (pw (PrimAlpha1.D 3) (PrimAlpha1.z 3) k) (PrimAlpha1.z 3)) _
    rw [show (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (zp k) (0, 1, 0, 0)) x = (Cyclo5.cyc5 LibInt.intR).mul (0, 1, 0, 0) ((Cyclo5.cyc5 LibInt.intR).mul (zp k) x) by lib_ring,
      cm_mul, ev_mul (PrimAlpha1.D 3) (PrimAlpha1.z 3) phi_D, ev_zeta, ev_zp x k]
    lib_ring

theorem prim_of (y : Int × Int × Int × Int)
    (h : (evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) y)).2 = (ring 4).zero) : PrimAlpha1.Prim 3 (lift y) := by
  show (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift y)).2 = _
  rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) phi_D]
  exact h

theorem key : ∀ a b : Zp 4, a ≠ (ring 4).zero →
    ∃ k, k < 5 ∧ ((PrimAlpha1.D 3).mul (pw (PrimAlpha1.D 3) (PrimAlpha1.z 3) k) (a, b)).2 = (ring 4).zero
  | ⟨0, _⟩, _, ha => absurd (Subtype.ext rfl) ha
  | ⟨1, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 4, rfl⟩
  | ⟨1, _⟩, ⟨1, _⟩, _ => ⟨4, Nat.le_add_left 5 0, rfl⟩
  | ⟨1, _⟩, ⟨2, _⟩, _ => ⟨3, Nat.le_add_left 4 1, rfl⟩
  | ⟨1, _⟩, ⟨3, _⟩, _ => ⟨2, Nat.le_add_left 3 2, rfl⟩
  | ⟨1, _⟩, ⟨4, _⟩, _ => ⟨1, Nat.le_add_left 2 3, rfl⟩
  | ⟨2, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 4, rfl⟩
  | ⟨2, _⟩, ⟨1, _⟩, _ => ⟨2, Nat.le_add_left 3 2, rfl⟩
  | ⟨2, _⟩, ⟨2, _⟩, _ => ⟨4, Nat.le_add_left 5 0, rfl⟩
  | ⟨2, _⟩, ⟨3, _⟩, _ => ⟨1, Nat.le_add_left 2 3, rfl⟩
  | ⟨2, _⟩, ⟨4, _⟩, _ => ⟨3, Nat.le_add_left 4 1, rfl⟩
  | ⟨3, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 4, rfl⟩
  | ⟨3, _⟩, ⟨1, _⟩, _ => ⟨3, Nat.le_add_left 4 1, rfl⟩
  | ⟨3, _⟩, ⟨2, _⟩, _ => ⟨1, Nat.le_add_left 2 3, rfl⟩
  | ⟨3, _⟩, ⟨3, _⟩, _ => ⟨4, Nat.le_add_left 5 0, rfl⟩
  | ⟨3, _⟩, ⟨4, _⟩, _ => ⟨2, Nat.le_add_left 3 2, rfl⟩
  | ⟨4, _⟩, ⟨0, _⟩, _ => ⟨0, Nat.le_add_left 1 4, rfl⟩
  | ⟨4, _⟩, ⟨1, _⟩, _ => ⟨1, Nat.le_add_left 2 3, rfl⟩
  | ⟨4, _⟩, ⟨2, _⟩, _ => ⟨2, Nat.le_add_left 3 2, rfl⟩
  | ⟨4, _⟩, ⟨3, _⟩, _ => ⟨3, Nat.le_add_left 4 1, rfl⟩
  | ⟨4, _⟩, ⟨4, _⟩, _ => ⟨4, Nat.le_add_left 5 0, rfl⟩
  | ⟨a + 5, h⟩, _, _ => absurd h (fun h' => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 a) h'))
  | ⟨_, _⟩, ⟨b + 5, h⟩, _ => absurd h (fun h' => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 b) h'))

/-- **Primary normalisation: λ ∤ x ⇒ some ζ^k x (k < 5) is primary.** -/
theorem prim_exists (x : Int × Int × Int × Int)
    (ha : (evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) x)).1 ≠ (ring 4).zero) :
    ∃ k, k < 5 ∧ PrimAlpha1.Prim 3 (lift ((Cyclo5.cyc5 LibInt.intR).mul (zp k) x)) :=
  match key (evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) x)).1
      (evF (PrimAlpha1.D 3) (PrimAlpha1.z 3) (cm (PrimAlpha1.D 3) x)).2 ha with
  | ⟨k, hk, h⟩ => ⟨k, hk, prim_of _ (by rw [ev_zp x k]; exact h)⟩

end Euc5Prim

#print axioms Euc5Prim.phi_D
#print axioms Euc5Prim.ev_zeta
#print axioms Euc5Prim.zp
#print axioms Euc5Prim.ev_zp
#print axioms Euc5Prim.prim_of
#print axioms Euc5Prim.key
#print axioms Euc5Prim.prim_exists
