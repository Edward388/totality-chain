/-
  lib/TlatOldFricke.lean — T46 shared library: the Fricke involution on B_d-images. With N = N' d,
    diag(d, 1) W_N = d W_{N'}       (a scalar multiple),
  so (B_d g)(W_N ω) = g(d W_{N'} ω), and for g of weight k, d^k (B_d g)(W_N ω) = g(W_{N'} ω): W_N sends the B_d-image
  of a level-N' function to a multiple of a level-N' function (the B_1-image); lib/TlatLevel.fricke_bd gives the
  other direction, g(W_N ω) = B_d (g ∘ W_{N'})(ω). So W_N swaps the two kinds of oldforms.
    bd_w_mat       diag(d, 1) W_{N' d} = d W_{N'}
    bd_fricke      (B_d g)(W_{N' d} ω) = g(d W_{N'} ω)
    bd_fricke_wt   d^k (B_d g)(W_{N' d} ω) = g(W_{N'} ω) for g of weight k
    old_fricke     OldBd N' d f, f of weight k ⇒ d^k f ∘ W_{N' d} is OldBd N' 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldAL
import lib.TlatFricke

namespace LibTlatOldFricke
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibHeckePPs LibCastZ
  LibTlatBd LibTlatFricke LibTlatAL LibTlatOldAL

theorem bd_w_mat (N' : Int) (d : Nat) :
    mmul Z (U d 0 1) (W (Z.mul N' (d : Int)))
      = (⟨Z.mul (d : Int) (W N').m00, Z.mul (d : Int) (W N').m01, Z.mul (d : Int) (W N').m10,
          Z.mul (d : Int) (W N').m11⟩ : M2 Int) := by
  rw [show U d 0 1 = (⟨(d : Int), Z.zero, Z.zero, Z.one⟩ : M2 Int) from rfl]
  apply m2_ext <;> (dsimp only [mmul, W] <;> lib_ring)

section
variable {V : Type} (K : CRing V)

theorem bd_fricke (N' : Int) (d : Nat) (g : V × V → V) (ω : V × V) :
    Bd K d g (actC K (W (Z.mul N' (d : Int))) ω) = g (scl K (castZ K (d : Int)) (actC K (W N') ω)) := by
  show g (actC K (U d 0 1) (actC K (W (Z.mul N' (d : Int))) ω)) = _
  rw [← actC_mul, bd_w_mat, act_scalarQ]

theorem bd_fricke_wt (k : Nat) (N' : Int) (d : Nat) (g : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (g (scl K s ω)) = g ω) (hd : castZ K (d : Int) ≠ K.zero) (ω : V × V) :
    K.mul (pw K (castZ K (d : Int)) k) (Bd K d g (actC K (W (Z.mul N' (d : Int))) ω)) = g (actC K (W N') ω) := by
  rw [bd_fricke]; exact hhom _ _ hd

/-- **W_N on oldforms**: d^k (f ∘ W_{N' d}) is a level-N' function (B_1-image) when f = B_d g. -/
theorem old_fricke (k : Nat) (N' : Nat) (d : Nat) (f : V × V → V) (hf : OldBd K (N' : Int) d f)
    (hhom : ∀ g : V × V → V, (∀ ω, f ω = Bd K d g ω) → ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (g (scl K s ω)) = g ω)
    (hd : castZ K (d : Int) ≠ K.zero) :
    OldBd K (N' : Int) 1 (fun ω => K.mul (pw K (castZ K (d : Int)) k) (f (actC K (W (Z.mul (N' : Int) (d : Int))) ω))) := by
  obtain ⟨g, hg, e⟩ := hf
  refine ⟨fun u => g (actC K (W (N' : Int)) u), fun γ hγ ω => fricke_G0 K (N' : Int) g hg γ hγ ω, fun ω => ?_⟩
  show K.mul (pw K (castZ K (d : Int)) k) (f (actC K (W (Z.mul (N' : Int) (d : Int))) ω))
    = g (actC K (W (N' : Int)) (actC K (U 1 0 1) ω))
  rw [show U 1 0 1 = id2 Z from rfl, actC_id, e]
  exact bd_fricke_wt K k (N' : Int) d g (hhom g e) hd ω
end

end LibTlatOldFricke

#print axioms LibTlatOldFricke.bd_w_mat
#print axioms LibTlatOldFricke.bd_fricke
#print axioms LibTlatOldFricke.bd_fricke_wt
#print axioms LibTlatOldFricke.old_fricke
