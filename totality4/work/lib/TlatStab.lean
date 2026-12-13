/-
  lib/TlatStab.lean — T46 shared library: p-stabilisation of a T_p-eigenfunction. For g Gamma_0(N)-invariant
  with g(p ω) = c g(ω), T_p g = a g (p = q + 2 prime), and α a root of X² − a X + p c, the p-stabilisation
  g_α = α g − B_p g satisfies
    up_stab     U_p g_α = α g_α                          (lib/TlatOldUp2.up_g, up_bp)
    tr_stab     Tr g_α = ((p + 1) α − a) g               (lib/TlatTrConst.tr_const, lib/TlatTrBp.tr_bp)
    wp_stab     g_α ∘ W_p = α B_p g − c g                (lib/TlatOldWp.g_wp, bd_wp)
  up_lin: U_p (α f1 − f2) = α U_p f1 − U_p f2.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldUp2
import lib.TlatOldWp
import lib.TlatTrOld
import lib.TlatNewSp

namespace LibTlatStab
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatAL LibTlatTrace2 LibTlatTrConst LibTlatTrBp LibTlatTrOld LibTlatNewSp LibTlatOldWp
  LibTlatOldUp2

section
variable {V : Type} (K : CRing V)

/-- The p-stabilisation α g − B_p g. -/
def stab (q : Nat) (α : V) (g : V × V → V) (w : V × V) : V := K.add (K.mul α (g w)) (K.neg (Bd K (q + 2) g w))

theorem up_lin (q : Nat) (α : V) (f1 f2 : V × V → V) (ω : V × V) :
    Up K q (fun w => K.add (K.mul α (f1 w)) (K.neg (f2 w))) ω = K.add (K.mul α (Up K q f1 ω)) (K.neg (Up K q f2 ω)) := by
  show sum (toSemi K) (fun b => K.add (K.mul α (f1 (actC K (U 1 b (q + 2)) ω))) (K.neg (f2 (actC K (U 1 b (q + 2)) ω))))
      (rng (q + 2)) = K.add (K.mul α (sum (toSemi K) (fun b => f1 (actC K (U 1 b (q + 2)) ω)) (rng (q + 2))))
        (K.neg (sum (toSemi K) (fun b => f2 (actC K (U 1 b (q + 2)) ω)) (rng (q + 2))))
  rw [show sum (toSemi K) (fun b => K.add (K.mul α (f1 (actC K (U 1 b (q + 2)) ω))) (K.neg (f2 (actC K (U 1 b (q + 2)) ω))))
      (rng (q + 2)) = _ from sum_add (toSemi K) _ _ _,
]
  exact (congrArg (fun s => K.add s (sum (toSemi K) (fun b => K.neg (f2 (actC K (U 1 b (q + 2)) ω))) (rng (q + 2))))
    (mul_sum (toSemi K) α (fun b => f1 (actC K (U 1 b (q + 2)) ω)) (rng (q + 2))).symm).trans
    (congrArg (K.add _) (sum_neg K (fun b => f2 (actC K (U 1 b (q + 2)) ω)) (rng (q + 2))))

/-- **U_p on the p-stabilisation**: U_p g_α = α g_α. -/
theorem up_stab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (ω : V × V) : Up K q (stab K q α g) ω = K.mul α (stab K q α g ω) := by
  show Up K q (fun w => K.add (K.mul α (g w)) (K.neg (Bd K (q + 2) g w))) ω = _
  rw [up_lin, up_g K q hP g ω, hT, up_bp K q N g hg c hc ω]
  unfold stab
  rw [show K.add (K.mul α (K.add (K.mul a (g ω)) (K.neg (Bd K (q + 2) g ω))))
        (K.neg (K.mul (castZ K ((q + 2 : Nat) : Int)) (K.mul c (g ω))))
      = K.add (K.mul α (K.add (K.mul α (g ω)) (K.neg (Bd K (q + 2) g ω))))
        (K.neg (K.mul (K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c)) (g ω)))
      by lib_ring, hα]
  lib_ring

/-- **Trace of the p-stabilisation**: Tr g_α = ((p + 1) α − a) g. -/
theorem tr_stab (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (a α : V)
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    Tr2 K q (Z.mul N u) (stab K q α g) ω
      = K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) α) (K.neg a)) (g ω) := by
  show Tr2 K q (Z.mul N u) (fun w => K.add (K.mul α (g w)) (K.neg (Bd K (q + 2) g w))) ω = _
  rw [tr_add, tr_smul, tr_neg, tr_const K q N u g hg ω, tr_bp K q hP N u v h1 g hg ω, hT]
  lib_ring

/-- **W_p on the p-stabilisation**: g_α ∘ W_p = α B_p g − c g. -/
theorem wp_stab (q : Nat) (N x y z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c α : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω)) (ω : V × V) :
    stab K q α g (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) ω)
      = K.add (K.mul α (Bd K (q + 2) g ω)) (K.neg (K.mul c (g ω))) := by
  unfold stab
  rw [g_wp K _ N x y z w hd g hg ω, bd_wp K q N x y z w hd g hg c hc ω]; rfl
end

end LibTlatStab

#print axioms LibTlatStab.up_lin
#print axioms LibTlatStab.up_stab
#print axioms LibTlatStab.tr_stab
#print axioms LibTlatStab.wp_stab
