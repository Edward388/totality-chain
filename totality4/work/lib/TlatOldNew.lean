/-
  lib/TlatOldNew.lean — T46 shared library: when a p-oldform f = g + B_p h (g, h Gamma_0(N)-invariant,
  h(p ω) = c h(ω), p prime) is p-new (lib/TlatNewTn2.NewP), g and h satisfy
    (p + 1) g + T_p h = 0   and   T_p g + (p + 1) c h = 0
  (Tr f by lib/TlatTrOld.tr_pold; f ∘ W_p = B_p g + c h by lib/TlatOldWp.old_wp, then the trace).
    tr_old_wp    Tr (f ∘ W_p) = T_p g + (p + 1) c h
    old_newp     NewP (g + B_p h) ⇒ both relations
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldWp
import lib.TlatTrOld
import lib.TlatNewTn2

namespace LibTlatOldNew
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibTlatAL LibTlatBd LibCastZ
  LibHeckePPs LibTlatTrace2 LibTlatTrConst LibTlatTrBp LibTlatTrOld LibTlatNewSp LibTlatNewTn2 LibTlatOldWp

section
variable {V : Type} (K : CRing V)

theorem tr_old_wp (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one)
    (g h : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω)) (ω : V × V) :
    Tr2 K q (Z.mul N u) (fun w' => K.add (g (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w'))
        (Bd K (q + 2) h (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w'))) ω
      = K.add (Tlat K (q + 1) g ω) (K.mul (castZ K ((q + 3 : Nat) : Int)) (K.mul c (h ω))) := by
  rw [tr_ext K q _ _ (fun w' => K.add (Bd K (q + 2) g w') (K.mul c (h w'))) (old_wp K q N x y z w hd g h hg hh c hc),
    tr_add, tr_bp K q hP N u v h1 g hg ω,
    tr_const K q N u (fun w' => K.mul c (h w')) (fun γ hγ ω' => congrArg (K.mul c) (hh γ hγ ω')) ω]

/-- **A p-new p-oldform**: (p + 1) g + T_p h = 0 and T_p g + (p + 1) c h = 0. -/
theorem old_newp (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one)
    (g h : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω))
    (hN : NewP K q N u x y z w (fun w' => K.add (g w') (Bd K (q + 2) h w'))) (ω : V × V) :
    K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) (g ω)) (Tlat K (q + 1) h ω) = K.zero
      ∧ K.add (Tlat K (q + 1) g ω) (K.mul (castZ K ((q + 3 : Nat) : Int)) (K.mul c (h ω))) = K.zero :=
  ⟨(tr_pold K q hP N u v h1 g h hg hh ω).symm.trans (hN.1 ω),
   (tr_old_wp K q hP N u v x y z w h1 hd g h hg hh c hc ω).symm.trans (hN.2 ω)⟩
end

end LibTlatOldNew

#print axioms LibTlatOldNew.tr_old_wp
#print axioms LibTlatOldNew.old_newp
