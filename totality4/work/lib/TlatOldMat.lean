/-
  lib/TlatOldMat.lean — T46 shared library: the operators U_p, W_p, Tr, T_n on the 2-dimensional p-oldform span
  ⟨g, B_p g⟩ of a T_p-eigenfunction g (Gamma_0(N)-invariant, g(p ω) = c g(ω), T_p g = a g, p = q + 2 prime).
  With comb x y = x g + y B_p g:
    up_comb    U_p (comb x y) = (a x + p c y) g − x B_p g
    wp_comb    comb x y ∘ W_p = c y g + x B_p g
    tr_comb    Tr (comb x y) = ((p + 1) x + a y) g
    tn_comb    (n + 1, p) = 1, T_n g = λ g  ⇒  T_n (comb x y) = λ comb x y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatHeckePoly
import lib.TlatOldWp
import lib.TlatOldTn

namespace LibTlatOldMat
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatAL LibTlatTrace2 LibTlatTrConst LibTlatTrBp LibTlatTrOld LibTlatNewSp LibTlatOldUp2
  LibTlatOldWp LibTlatHeckePoly LibTlatLin LibTlatTnComm LibTlatOldTn

section
variable {V : Type} (K : CRing V)

/-- x g + y B_p g. -/
def comb (q : Nat) (x y : V) (g : V × V → V) (w : V × V) : V := K.add (K.mul x (g w)) (K.mul y (Bd K (q + 2) g w))

theorem up_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    Up K q (comb K q x y g) ω
      = K.add (K.mul (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y)) (g ω))
          (K.neg (K.mul x (Bd K (q + 2) g ω))) := by
  have e : Up K q (comb K q x y g) ω
      = K.add (Up K q (fun w => K.mul x (g w)) ω) (Up K q (fun w => K.mul y (Bd K (q + 2) g w)) ω) :=
    sum_add (toSemi K) _ _ _
  rw [e, up_smul, up_smul, up_g K q hP g ω, hT, up_bp K q N g hg c hc ω]
  lib_ring

theorem wp_comb (q : Nat) (N x' y' z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c x y : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω)) (ω : V × V) :
    comb K q x y g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω)
      = K.add (K.mul (K.mul c y) (g ω)) (K.mul x (Bd K (q + 2) g ω)) := by
  unfold comb
  rw [g_wp K _ N x' y' z w hd g hg ω, bd_wp K q N x' y' z w hd g hg c hc ω]
  show K.add (K.mul x (Bd K (q + 2) g ω)) (K.mul y (K.mul c (g ω))) = _
  lib_ring

theorem tr_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (a x y : V)
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    Tr2 K q (Z.mul N u) (comb K q x y g) ω
      = K.mul (K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) x) (K.mul a y)) (g ω) := by
  show Tr2 K q (Z.mul N u) (fun w => K.add (K.mul x (g w)) (K.mul y (Bd K (q + 2) g w))) ω = _
  rw [tr_add, tr_smul, tr_smul, tr_const K q N u g hg ω, tr_bp K q hP N u v h1 g hg ω, hT]
  lib_ring

theorem tn_comb (q n : Nat) (hc : LibCRTList.cop (q + 2) (n + 1)) (N : Int) (x y l : V) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hl : ∀ ω, Tlat K n g ω = K.mul l (g ω)) (ω : V × V) :
    Tlat K n (comb K q x y g) ω = K.mul l (comb K q x y g ω) := by
  show Tlat K n (fun w => K.add (K.mul x (g w)) (K.mul y (Bd K (q + 2) g w))) ω = _
  rw [tlat_add, tlat_smul, tlat_smul, tn_bd K n (q + 2) hc g (fun b ω' => hg _ (e12_G0 N b) ω'), hl]
  unfold comb Bd
  rw [hl]; lib_ring
end

end LibTlatOldMat

#print axioms LibTlatOldMat.up_comb
#print axioms LibTlatOldMat.wp_comb
#print axioms LibTlatOldMat.tr_comb
#print axioms LibTlatOldMat.tn_comb
