/-
  lang/KummerLift — LGL Shimura step, piece E1 (Hensel lifting of Kummer roots and roots of unity). Combining the
  certificate of lang/KummerEtN with lang/StdEtaleLift: when (m+1) u is a unit, a root of x^(m+1) = u modulo p lifts
  to roots modulo every p^(k+1) along the Newton sequence (kummer_lift), and two roots congruent modulo p are
  congruent modulo every p^(k+1) (kummer_unique); for u = 1 this is the lifting of roots of unity of order m+1 prime
  to the residue characteristic (teich_lift, teich_unique: Teichmüller representatives).
    ev_mono, ev_fK, kummer_lift, kummer_unique, teich_lift, teich_unique
  Lean 4 core plus lang/KummerEtN, lang/StdEtaleLift; proofs by hand (lib_ring), no axioms.
-/
import lang.KummerEtN
import lang.StdEtaleLift

namespace KummerLift

open DetChain LibRing LibPoly StdEtale HenselPoly KummerEtN StdEtaleLift

section
variable {R : Type} (K : CRing R)

/-- **the monomial list evaluates to x^m.** -/
theorem ev_mono (x : R) : ∀ m, ev K (mono K m) x = pw K x m
  | 0 => by
    show K.add K.one (K.mul x K.zero) = K.one
    lib_ring
  | m + 1 => by
    show K.add K.zero (K.mul x (ev K (mono K m) x)) = K.mul (pw K x m) x
    rw [ev_mono x m]
    lib_ring

/-- **fK m u evaluates to x^(m+1) − u.** -/
theorem ev_fK (m : Nat) (u x : R) : ev K (fK K m u) x = K.add (pw K x (m + 1)) (K.neg u) := by
  show K.add (K.neg u) (K.mul x (ev K (mono K m) x)) = K.add (K.mul (pw K x m) x) (K.neg u)
  rw [ev_mono]
  lib_ring

theorem root_of (m : Nat) (u x : R) (hx : pw K x (m + 1) = u) : ev K (fK K m u) x = K.zero := by
  rw [ev_fK, hx]
  lib_ring

/-- **a root of x^(m+1) = u modulo p lifts to roots modulo every p^(k+1), compatibly.** -/
theorem kummer_lift (m : Nat) (u w : R) (hw : K.mul w (K.mul (nR K (m + 1)) u) = K.one) (pv a0 c0 : R)
    (h0 : K.add (pw K a0 (m + 1)) (K.neg u) = K.mul pv c0) (k : Nat) :
    (Exists fun c : R => K.add (pw K (henselSeq K (fK K m u) (ev K (bK K w) a0) a0 k) (m + 1)) (K.neg u)
      = K.mul (pw K pv (k + 1)) c) ∧
    (Exists fun e : R => sub K (henselSeq K (fK K m u) (ev K (bK K w) a0) a0 (k + 1))
      (henselSeq K (fK K m u) (ev K (bK K w) a0) a0 k) = K.mul (pw K pv (k + 1)) e) := by
  have h0' : ev K (fK K m u) a0 = K.mul pv c0 := by
    rw [ev_fK]
    exact h0
  match etale_lift K (fK K m u) (aK K m w) (bK K w) (kummer_cert K m u w hw) pv a0 c0 h0' k with
  | ⟨⟨c, hc⟩, h2⟩ =>
    refine ⟨⟨c, ?_⟩, h2⟩
    rw [ev_fK] at hc
    exact hc

/-- **two roots of x^(m+1) = u congruent modulo p are congruent modulo every p^(k+1).** -/
theorem kummer_unique (m : Nat) (u w : R) (hw : K.mul w (K.mul (nR K (m + 1)) u) = K.one) (pv x y e : R)
    (hx : pw K x (m + 1) = u) (hy : pw K y (m + 1) = u) (he : sub K x y = K.mul pv e) (k : Nat) :
    Exists fun e' : R => sub K x y = K.mul (pw K pv (k + 1)) e' :=
  lift_unique K (fK K m u) (aK K m w) (bK K w) (kummer_cert K m u w hw) pv x y e
    (root_of K m u x hx) (root_of K m u y hy) he k

/-- **roots of unity of order m+1 (m+1 a unit) lift from modulo p to every p^(k+1).** -/
theorem teich_lift (m : Nat) (w : R) (hw : K.mul w (nR K (m + 1)) = K.one) (pv a0 c0 : R)
    (h0 : K.add (pw K a0 (m + 1)) (K.neg K.one) = K.mul pv c0) (k : Nat) :
    Exists fun c : R => K.add (pw K (henselSeq K (fK K m K.one) (ev K (bK K w) a0) a0 k) (m + 1)) (K.neg K.one)
      = K.mul (pw K pv (k + 1)) c := by
  have hw' : K.mul w (K.mul (nR K (m + 1)) K.one) = K.one := by
    rw [show K.mul w (K.mul (nR K (m + 1)) K.one) = K.mul w (nR K (m + 1)) from by lib_ring]
    exact hw
  exact (kummer_lift K m K.one w hw' pv a0 c0 h0 k).1

/-- **two roots of unity of order m+1 congruent modulo p agree modulo every p^(k+1).** -/
theorem teich_unique (m : Nat) (w : R) (hw : K.mul w (nR K (m + 1)) = K.one) (pv x y e : R)
    (hx : pw K x (m + 1) = K.one) (hy : pw K y (m + 1) = K.one) (he : sub K x y = K.mul pv e) (k : Nat) :
    Exists fun e' : R => sub K x y = K.mul (pw K pv (k + 1)) e' := by
  have hw' : K.mul w (K.mul (nR K (m + 1)) K.one) = K.one := by
    rw [show K.mul w (K.mul (nR K (m + 1)) K.one) = K.mul w (nR K (m + 1)) from by lib_ring]
    exact hw
  exact kummer_unique K m K.one w hw' pv x y e hx hy he k

end

end KummerLift

#print axioms KummerLift.ev_mono
#print axioms KummerLift.ev_fK
#print axioms KummerLift.root_of
#print axioms KummerLift.kummer_lift
#print axioms KummerLift.kummer_unique
#print axioms KummerLift.teich_lift
#print axioms KummerLift.teich_unique
