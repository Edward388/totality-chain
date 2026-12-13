/-
  lib/TlatOldUp2.lean — T46 shared library: U_p on a p-oldform g + B_p h (g, h Gamma_0(N)-invariant,
  h(p ω) = c h(ω), p = q + 2 prime):
    up_g          U_p g = T_p g − B_p g                       (lib/TlatTpSplit.tp_split)
    up_bp         U_p (B_p h) = p c h                         (lib/TlatBd.up_bd)
    up_old        U_p (g + B_p h) = (T_p g − B_p g) + p c h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTpSplit

namespace LibTlatOldUp2
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ
  LibHeckePPs LibTlatBd LibTlatUp LibTlatUp2 LibTlatTpSplit

section
variable {V : Type} (K : CRing V)

theorem up_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (g : V × V → V) (ω : V × V) :
    Up K q g ω = K.add (Tlat K (q + 1) g ω) (K.neg (Bd K (q + 2) g ω)) := by
  rw [tp_split K q hP g ω]; lib_ring

theorem up_bp (q : Nat) (N : Int) (h : V × V → V) (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω)) (ω : V × V) :
    Up K q (Bd K (q + 2) h) ω = K.mul (castZ K ((q + 2 : Nat) : Int)) (K.mul c (h ω)) := by
  rw [up_eq, up_bd K (q + 2) h (fun b ω' => hh (e12 Z b) ⟨show sub Z (Z.mul Z.one Z.one) (Z.mul b Z.zero) = Z.one by unfold sub; lib_ring,
      ⟨Z.zero, show Z.zero = Z.mul N Z.zero by lib_ring⟩⟩ ω') ω,
    hc]

/-- **U_p on a p-oldform.** -/
theorem up_old (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g h : V × V → V)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω)) (ω : V × V) :
    Up K q (fun w => K.add (g w) (Bd K (q + 2) h w)) ω
      = K.add (K.add (Tlat K (q + 1) g ω) (K.neg (Bd K (q + 2) g ω)))
          (K.mul (castZ K ((q + 2 : Nat) : Int)) (K.mul c (h ω))) := by
  rw [← up_g K q hP g ω, ← up_bp K q N h hh c hc ω]
  exact sum_add (toSemi K) _ _ _
end

end LibTlatOldUp2

#print axioms LibTlatOldUp2.up_g
#print axioms LibTlatOldUp2.up_bp
#print axioms LibTlatOldUp2.up_old
