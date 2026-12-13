/-
  lib/TlatOldWp.lean — T46 shared library: the p-part Atkin–Lehner matrix W_p = WQ P N x y z w (level N P,
  P x w − y N z = 1) on p-oldforms. With γ = [[x, y], [N z, P w]] and γ'' = [[P x, y], [N z, w]] in Gamma_0(N):
    W_p = γ diag(P, 1)  and  diag(P, 1) W_p = P γ'',
  so for g, h Gamma_0(N)-invariant and h(P ω) = c h(ω):
    wp_fac, bd_wp_fac   the two matrix identities
    g_wp        g ∘ W_p = B_P g
    bd_wp       (B_P h) ∘ W_p = c h
    old_wp      (g + B_P h) ∘ W_p = B_P g + c h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatAL
import lib.TlatBd

namespace LibTlatOldWp
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibTlatAL LibTlatBd LibCastZ LibHeckePPs

theorem wp_fac (P N x y z w : Int) :
    WQ P N x y z w = mmul Z (⟨x, y, Z.mul N z, Z.mul P w⟩ : M2 Int) (⟨P, Z.zero, Z.zero, Z.one⟩ : M2 Int) := by
  apply m2_ext <;> (simp only [mmul, WQ]; lib_ring)

theorem bd_wp_fac (P N x y z w : Int) :
    mmul Z (⟨P, Z.zero, Z.zero, Z.one⟩ : M2 Int) (WQ P N x y z w)
      = (⟨Z.mul P (Z.mul P x), Z.mul P y, Z.mul P (Z.mul N z), Z.mul P w⟩ : M2 Int) := by
  apply m2_ext <;> (simp only [mmul, WQ]; lib_ring)

section
variable {V : Type} (K : CRing V)

theorem g_wp (P N x y z w : Int) (hd : sub Z (Z.mul (Z.mul P x) w) (Z.mul (Z.mul y N) z) = Z.one)
    (g : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (ω : V × V) :
    g (actC K (WQ P N x y z w) ω) = g (actC K (⟨P, Z.zero, Z.zero, Z.one⟩ : M2 Int) ω) := by
  rw [wp_fac, actC_mul]
  refine hg _ ⟨?_, ⟨z, rfl⟩⟩ _
  show Z.add (Z.mul x (Z.mul P w)) (Z.neg (Z.mul y (Z.mul N z))) = Z.one
  rw [← hd]; unfold sub; lib_ring

theorem bd_wp (q : Nat) (N x y z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one)
    (h : V × V → V) (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω)) (ω : V × V) :
    Bd K (q + 2) h (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω) = K.mul c (h ω) := by
  show h (actC K (U (q + 2) 0 1) (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω)) = _
  rw [← actC_mul, show U (q + 2) 0 1 = (⟨((q + 2 : Nat) : Int), Z.zero, Z.zero, Z.one⟩ : M2 Int) from rfl, bd_wp_fac,
    act_scalarQ K ((q + 2 : Nat) : Int) ⟨Z.mul ((q + 2 : Nat) : Int) x, y, Z.mul N z, w⟩, hc]
  refine congrArg (K.mul c) (hh _ ⟨?_, ⟨z, rfl⟩⟩ _)
  show Z.add (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.neg (Z.mul y (Z.mul N z))) = Z.one
  rw [← hd]; unfold sub; lib_ring

/-- **W_p on a p-oldform**: (g + B_p h) ∘ W_p = B_p g + c h. -/
theorem old_wp (q : Nat) (N x y z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one)
    (g h : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω)) (ω : V × V) :
    K.add (g (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω)) (Bd K (q + 2) h (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω))
      = K.add (Bd K (q + 2) g ω) (K.mul c (h ω)) := by
  rw [g_wp K _ N x y z w hd g hg ω, bd_wp K q N x y z w hd h hh c hc ω]; rfl
end

end LibTlatOldWp

#print axioms LibTlatOldWp.wp_fac
#print axioms LibTlatOldWp.bd_wp_fac
#print axioms LibTlatOldWp.g_wp
#print axioms LibTlatOldWp.bd_wp
#print axioms LibTlatOldWp.old_wp
