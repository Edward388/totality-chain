/-
  lang/StickBB — T49 (O3') (ii'): **B·B̄ = Π_d (σ_d α · σ_(−d) α)^k** in ℤ[C_ℓ] for paired Stickelberger exponents.
  J = σ_(−1) (CycGal.gsig with −1) is a ring map; σ_(−1)σ_d = σ_(−d), σ_(−1)σ_(−d) = σ_d. Entries (d, a_d, b_d) with
  a_d + b_d = k give B = Π_d (σ_d α)^(a_d) (σ_(−d) α)^(b_d), and AbsPair.pair_prod yields
    gsig_comp   σ_e(σ_d u) = σ_(e d)(u)
    bb          B·σ_(−1)(B) = Π_d (σ_d α · σ_(−d) α)^k
  With a_d = v_d, b_d = v_(ℓ−d), k = ℓ − 2 and d over 1..(ℓ−1)/2 the right side is N(α)^(ℓ−2).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.AbsPair
import lang.CycGal

namespace StickBB

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing

variable (m : Nat)

def e : Zp m := (ring m).neg (ring m).one

theorem e_sq : (ring m).mul (e m) (e m) = (ring m).one := by
  show (ring m).mul ((ring m).neg (ring m).one) ((ring m).neg (ring m).one) = (ring m).one
  lib_ring

theorem gsig_comp (d f : Zp m) (u : V Int (m + 1)) :
    CycGal.gsig LibInt.intR m f (CycGal.gsig LibInt.intR m d u) = CycGal.gsig LibInt.intR m ((ring m).mul f d) u :=
  ext LibInt.intR m _ _ (fun b => by
    rw [CycGal.gt_gsig, CycGal.gt_gsig, CycGal.gt_gsig]
    rw [show (ring m).mul ((ring m).mul b f) d = (ring m).mul b ((ring m).mul f d) by lib_ring])

def J (u : V Int (m + 1)) : V Int (m + 1) := CycGal.gsig LibInt.intR m (e m) u

def ents (α : V Int (m + 1)) : List (Zp m × Nat × Nat) → List (V Int (m + 1) × V Int (m + 1) × Nat × Nat)
  | [] => []
  | q :: qs => (CycGal.gsig LibInt.intR m q.1 α, CycGal.gsig LibInt.intR m ((ring m).mul (e m) q.1) α, q.2.1, q.2.2)
      :: ents α qs

def Sums (k : Nat) : List (Zp m × Nat × Nat) → Prop
  | [] => True
  | q :: qs => q.2.1 + q.2.2 = k ∧ Sums k qs

theorem good (α : V Int (m + 1)) (k : Nat) : ∀ qs, Sums m k qs → AbsPair.Good (J m) k (ents m α qs)
  | [], _ => trivial
  | q :: qs, ⟨hk, hs⟩ => by
    refine ⟨⟨?_, ?_, hk⟩, good α k qs hs⟩
    · exact gsig_comp m q.1 (e m) α
    · show CycGal.gsig LibInt.intR m (e m) (CycGal.gsig LibInt.intR m ((ring m).mul (e m) q.1) α)
        = CycGal.gsig LibInt.intR m q.1 α
      rw [gsig_comp, show (ring m).mul (e m) ((ring m).mul (e m) q.1) = q.1 by
        show (ring m).mul ((ring m).neg (ring m).one) ((ring m).mul ((ring m).neg (ring m).one) q.1) = q.1
        lib_ring]

/-- **B·σ_(−1)(B) = Π_d (σ_d α · σ_(−d) α)^k**. -/
theorem bb (α : V Int (m + 1)) (k : Nat) (qs : List (Zp m × Nat × Nat)) (hs : Sums m k qs) :
    (gring LibInt.intR m).mul (AbsPair.Bp (gring LibInt.intR m) (ents m α qs))
        (J m (AbsPair.Bp (gring LibInt.intR m) (ents m α qs)))
      = AbsPair.Np (gring LibInt.intR m) k (ents m α qs) :=
  AbsPair.pair_prod (gring LibInt.intR m) (J m)
    (fun a b => CycGal.gsig_mul LibInt.intR m (e m) (e m) (e_sq m) a b)
    (CycGal.gsig_one LibInt.intR m (e m) (e m) (e_sq m)) k (ents m α qs) (good m α k qs hs)

end StickBB

#print axioms StickBB.e_sq
#print axioms StickBB.gsig_comp
#print axioms StickBB.good
#print axioms StickBB.bb
