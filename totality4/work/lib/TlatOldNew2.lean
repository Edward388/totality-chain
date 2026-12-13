/-
  lib/TlatOldNew2.lean — T46 shared library: on a p-new p-oldform g + B_p h (lib/TlatOldNew.old_newp), with
  m = p + 1: T_p h = −m g and T_p g = −m c h, hence
    tp_tp_h      T_p (T_p h) = m² c h
    tp_tp_g      T_p (T_p g) = m² c g
  (classically, the obstruction a_p² = (p + 1)² p^{k−2}-type relation that rules out such forms).
  The first two lemmas only use the two relations; old_newp_sq applies them to NewP (g + B_p h).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldNew

namespace LibTlatOldNew2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibTlatAL LibTlatBd LibCastZ
  LibHeckePPs LibTlatTrace2 LibTlatNewSp LibTlatNewTn2 LibTlatOldNew LibTlatLin

section
variable {V : Type} (K : CRing V)

theorem solve (a b : V) (h : K.add a b = K.zero) : b = K.neg a := by
  have e : b = K.add (K.add a b) (K.neg a) := by lib_ring
  rw [h] at e; rw [e]; lib_ring

theorem tp_tp_h (n : Nat) (m c : V) (g h : V × V → V)
    (R1 : ∀ ω, K.add (K.mul m (g ω)) (Tlat K n h ω) = K.zero)
    (R2 : ∀ ω, K.add (Tlat K n g ω) (K.mul m (K.mul c (h ω))) = K.zero) (ω : V × V) :
    Tlat K n (Tlat K n h) ω = K.mul (K.mul m m) (K.mul c (h ω)) := by
  rw [tlat_ext K n _ (fun w => K.mul (K.neg m) (g w)) (fun w => by rw [solve K _ _ (R1 w)]; lib_ring), tlat_smul,
    show Tlat K n g ω = K.neg (K.mul m (K.mul c (h ω))) from
      (solve K _ _ ((by lib_ring : K.add (K.mul m (K.mul c (h ω))) (Tlat K n g ω)
        = K.add (Tlat K n g ω) (K.mul m (K.mul c (h ω)))).trans (R2 ω)))]
  lib_ring

theorem tp_tp_g (n : Nat) (m c : V) (g h : V × V → V)
    (R1 : ∀ ω, K.add (K.mul m (g ω)) (Tlat K n h ω) = K.zero)
    (R2 : ∀ ω, K.add (Tlat K n g ω) (K.mul m (K.mul c (h ω))) = K.zero) (ω : V × V) :
    Tlat K n (Tlat K n g) ω = K.mul (K.mul m m) (K.mul c (g ω)) := by
  have e2 : ∀ w, Tlat K n g w = K.mul (K.neg (K.mul m c)) (h w) := fun w => by
    rw [solve K _ _ ((by lib_ring : K.add (K.mul m (K.mul c (h w))) (Tlat K n g w)
        = K.add (Tlat K n g w) (K.mul m (K.mul c (h w)))).trans (R2 w))]; lib_ring
  rw [tlat_ext K n _ _ e2, tlat_smul, solve K _ _ (R1 ω)]
  lib_ring

/-- **A p-new p-oldform**: T_p² h = (p+1)² c h and T_p² g = (p+1)² c g. -/
theorem old_newp_sq (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one)
    (g h : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω)
    (c : V) (hc : ∀ ω, h (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (h ω))
    (hN : NewP K q N u x y z w (fun w' => K.add (g w') (Bd K (q + 2) h w'))) (ω : V × V) :
    Tlat K (q + 1) (Tlat K (q + 1) h) ω
        = K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) (K.mul c (h ω))
      ∧ Tlat K (q + 1) (Tlat K (q + 1) g) ω
        = K.mul (K.mul (castZ K ((q + 3 : Nat) : Int)) (castZ K ((q + 3 : Nat) : Int))) (K.mul c (g ω)) :=
  have R1 := fun ω => (old_newp K q hP N u v x y z w h1 hd g h hg hh c hc hN ω).1
  have R2 := fun ω => (old_newp K q hP N u v x y z w h1 hd g h hg hh c hc hN ω).2
  ⟨tp_tp_h K (q + 1) _ c g h R1 R2 ω, tp_tp_g K (q + 1) _ c g h R1 R2 ω⟩
end

end LibTlatOldNew2

#print axioms LibTlatOldNew2.solve
#print axioms LibTlatOldNew2.tp_tp_h
#print axioms LibTlatOldNew2.tp_tp_g
#print axioms LibTlatOldNew2.old_newp_sq
