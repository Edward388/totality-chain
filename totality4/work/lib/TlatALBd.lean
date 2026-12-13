/-
  lib/TlatALBd.lean — T46 shared library: Atkin–Lehner matrices and the level-raising operator B_d.
  For W = WQ Q (M d) x y z w (level Q M d, Q x w − y M d z = 1) and W' = WQ Q M x (d y) z w (level Q M, the same
  condition Q x w − (d y) M z = 1):
    diag(d, 1) W = W' diag(d, 1),
  so (B_d f)(W ω) = B_d (f ∘ W')(ω): the Atkin–Lehner operator at level Q M d on B_d f is B_d of the Atkin–Lehner
  operator at level Q M on f.
    bd_wq_mat     diag(d, 1) W = W' diag(d, 1)
    al_cond_bd    the Atkin–Lehner conditions of W and W' agree
    bd_al         (B_d f) ∘ W = B_d (f ∘ W')
    bd_al_G0      f Gamma_0(QM)-invariant ⇒ (B_d f) ∘ W is Gamma_0(QMd)-invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatAL
import lib.TlatBd

namespace LibTlatALBd
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibTlatAL LibTlatBd

theorem bd_wq_mat (d : Nat) (Q M x y z w : Int) :
    mmul Z (U d 0 1) (WQ Q (Z.mul M (d : Int)) x y z w) = mmul Z (WQ Q M x (Z.mul (d : Int) y) z w) (U d 0 1) := by
  rw [show U d 0 1 = (⟨(d : Int), Z.zero, Z.zero, Z.one⟩ : M2 Int) from rfl]
  apply m2_ext <;> (simp only [mmul, WQ]; lib_ring)

theorem al_cond_bd (d : Nat) (Q M x y z w : Int) :
    sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul (Z.mul (d : Int) y) M) z)
      = sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul M (d : Int))) z) := by
  unfold sub; lib_ring

section
variable {V : Type} (K : CRing V)

/-- **B_d and W_Q**: (B_d f) ∘ W_Q^(QMd) = B_d (f ∘ W_Q^(QM)). -/
theorem bd_al (d : Nat) (Q M x y z w : Int) (f : V × V → V) (ω : V × V) :
    Bd K d f (actC K (WQ Q (Z.mul M (d : Int)) x y z w) ω)
      = Bd K d (fun u => f (actC K (WQ Q M x (Z.mul (d : Int) y) z w) u)) ω := by
  show f (actC K (U d 0 1) (actC K (WQ Q (Z.mul M (d : Int)) x y z w) ω))
    = f (actC K (WQ Q M x (Z.mul (d : Int) y) z w) (actC K (U d 0 1) ω))
  rw [← actC_mul, ← actC_mul, bd_wq_mat]

/-- (B_d f) ∘ W_Q^(QMd) is Gamma_0(QMd)-invariant for Gamma_0(QM)-invariant f. -/
theorem bd_al_G0 (d : Nat) (Q M x y z w : Int)
    (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul M (d : Int))) z) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul Q M) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (Z.mul Q (Z.mul M (d : Int))) γ) (ω : V × V) :
    Bd K d f (actC K (WQ Q (Z.mul M (d : Int)) x y z w) (actC K γ ω))
      = Bd K d f (actC K (WQ Q (Z.mul M (d : Int)) x y z w) ω) := by
  rw [bd_al, bd_al]
  have h' : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul (Z.mul (d : Int) y) M) z) = Z.one := by
    rw [al_cond_bd]; exact h
  have hg : ∀ g, G0 Z (Z.mul Q M) g → ∀ u,
      f (actC K (WQ Q M x (Z.mul (d : Int) y) z w) (actC K g u)) = f (actC K (WQ Q M x (Z.mul (d : Int) y) z w) u) :=
    fun g hg u => al_G0 K Q M x (Z.mul (d : Int) y) z w h' f hf g hg u
  obtain ⟨a, b, c, e⟩ := γ
  obtain ⟨k, hk⟩ := hγ.2
  have hc : c = Z.mul (d : Int) (Z.mul (Z.mul Q M) k) := by
    rw [show c = Z.mul (Z.mul Q (Z.mul M (d : Int))) k from hk]; lib_ring
  have hdet : Z.add (Z.mul a e) (Z.neg (Z.mul b c)) = Z.one := hγ.1
  show f (actC K (WQ Q M x (Z.mul (d : Int) y) z w) (actC K (U d 0 1) (actC K ⟨a, b, c, e⟩ ω)))
    = f (actC K (WQ Q M x (Z.mul (d : Int) y) z w) (actC K (U d 0 1) ω))
  rw [← actC_mul K (U d 0 1), hc, bd_move, actC_mul]
  refine hg _ ⟨?_, ⟨k, rfl⟩⟩ _
  show Z.add (Z.mul a e) (Z.neg (Z.mul (Z.mul (d : Int) b) (Z.mul (Z.mul Q M) k))) = Z.one
  rw [← hdet, hc]; lib_ring
end

end LibTlatALBd

#print axioms LibTlatALBd.bd_wq_mat
#print axioms LibTlatALBd.al_cond_bd
#print axioms LibTlatALBd.bd_al
#print axioms LibTlatALBd.bd_al_G0
