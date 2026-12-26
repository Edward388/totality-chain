/-
  lang/EtaleAlg — LGL Shimura step, piece E1 (algebra of étale certificates). In any commutative ring P with a
  derivation D (D(xy) = D x · y + x · D y; for P = R[x], D = d/dx), call f étale when a f + b D f = 1 for some a, b.
    etale_factor   a factor of an étale element is étale: A (f g) + B D(f g) = 1 gives (A g + B D g) f + (B g) D f = 1;
    etale_mul      coprime étale elements have étale product: with a f + b f' = 1, c g + d g' = 1 and u f + v g = 1,
                   A = 2uv + a v² g + c u² f − b v² g' − d u² f' and B = b v² g + d u² f satisfy A f g + B (f g)' = 1,
                   since A f g + B (f g)' = v² g² (a f + b f') + u² f² (c g + d g') + 2 u v f g = (u f + v g)² = 1;
    etale_unit     e f is étale when f is and e is a unit with D e = 0;
    deriv_one      D 1 = 0.
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace EtaleAlg

open DetChain LibRing

section
variable {P : Type} (K : CRing P)

/-- f is étale for the derivation D: a f + b D f = 1. -/
def Etale (D : P → P) (f : P) : Prop :=
  Exists fun a : P => Exists fun b : P => K.add (K.mul a f) (K.mul b (D f)) = K.one

/-- **a factor of an étale element is étale.** -/
theorem etale_factor (D : P → P) (hD : ∀ x y, D (K.mul x y) = K.add (K.mul (D x) y) (K.mul x (D y))) (f g : P)
    (h : Etale K D (K.mul f g)) : Etale K D f :=
  match h with
  | ⟨A, B, hAB⟩ => ⟨K.add (K.mul A g) (K.mul B (D g)), K.mul B g, by
      rw [hD] at hAB
      rw [← hAB]
      lib_ring⟩

/-- **coprime étale elements have an étale product (explicit certificate).** -/
theorem etale_mul (D : P → P) (hD : ∀ x y, D (K.mul x y) = K.add (K.mul (D x) y) (K.mul x (D y)))
    (f g a b c d u v : P) (ha : K.add (K.mul a f) (K.mul b (D f)) = K.one)
    (hc : K.add (K.mul c g) (K.mul d (D g)) = K.one) (hu : K.add (K.mul u f) (K.mul v g) = K.one) :
    K.add (K.mul (K.add (K.add (K.add (K.mul (K.add K.one K.one) (K.mul u v)) (K.mul a (K.mul (K.mul v v) g)))
        (K.mul c (K.mul (K.mul u u) f)))
        (K.neg (K.add (K.mul b (K.mul (K.mul v v) (D g))) (K.mul d (K.mul (K.mul u u) (D f))))))
      (K.mul f g))
      (K.mul (K.add (K.mul b (K.mul (K.mul v v) g)) (K.mul d (K.mul (K.mul u u) f))) (D (K.mul f g))) = K.one := by
  rw [hD]
  have key : K.add (K.mul (K.add (K.add (K.add (K.mul (K.add K.one K.one) (K.mul u v)) (K.mul a (K.mul (K.mul v v) g)))
        (K.mul c (K.mul (K.mul u u) f)))
        (K.neg (K.add (K.mul b (K.mul (K.mul v v) (D g))) (K.mul d (K.mul (K.mul u u) (D f))))))
      (K.mul f g))
      (K.mul (K.add (K.mul b (K.mul (K.mul v v) g)) (K.mul d (K.mul (K.mul u u) f)))
        (K.add (K.mul (D f) g) (K.mul f (D g))))
      = K.add (K.add (K.mul (K.mul (K.mul v v) (K.mul g g)) (K.add (K.mul a f) (K.mul b (D f))))
          (K.mul (K.mul (K.mul u u) (K.mul f f)) (K.add (K.mul c g) (K.mul d (D g)))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul u v) (K.mul f g))) := by lib_ring
  rw [key, ha, hc]
  have sq : K.add (K.add (K.mul (K.mul (K.mul v v) (K.mul g g)) K.one) (K.mul (K.mul (K.mul u u) (K.mul f f)) K.one))
      (K.mul (K.add K.one K.one) (K.mul (K.mul u v) (K.mul f g)))
      = K.mul (K.add (K.mul u f) (K.mul v g)) (K.add (K.mul u f) (K.mul v g)) := by lib_ring
  rw [sq, hu]
  lib_ring

/-- **coprime étale elements have an étale product.** -/
theorem etale_mul_ex (D : P → P) (hD : ∀ x y, D (K.mul x y) = K.add (K.mul (D x) y) (K.mul x (D y))) (f g : P)
    (hf : Etale K D f) (hg : Etale K D g)
    (hfg : Exists fun u : P => Exists fun v : P => K.add (K.mul u f) (K.mul v g) = K.one) :
    Etale K D (K.mul f g) :=
  match hf, hg, hfg with
  | ⟨a, b, ha⟩, ⟨c, d, hc⟩, ⟨u, v, hu⟩ =>
    ⟨_, _, etale_mul K D hD f g a b c d u v ha hc hu⟩

/-- **D 1 = 0.** -/
theorem deriv_one (D : P → P) (hD : ∀ x y, D (K.mul x y) = K.add (K.mul (D x) y) (K.mul x (D y))) :
    D K.one = K.zero := by
  have e := hD K.one K.one
  have g : K.mul K.one K.one = K.one := by lib_ring
  rw [g] at e
  have z : D K.one = K.add (K.add (K.mul (D K.one) K.one) (K.mul K.one (D K.one))) (K.neg (D K.one)) := by lib_ring
  rw [z, ← e]
  lib_ring

/-- **a unit multiple e f (D e = 0) of an étale f is étale.** -/
theorem etale_unit (D : P → P) (hD : ∀ x y, D (K.mul x y) = K.add (K.mul (D x) y) (K.mul x (D y))) (f e w : P)
    (hw : K.mul w e = K.one) (he : D e = K.zero) (hf : Etale K D f) : Etale K D (K.mul e f) :=
  match hf with
  | ⟨a, b, hab⟩ => ⟨K.mul a w, K.mul b w, by
      rw [hD, he, ← hab]
      have z : K.add (K.mul (K.mul a w) (K.mul e f)) (K.mul (K.mul b w) (K.add (K.mul K.zero f) (K.mul e (D f))))
          = K.mul (K.mul w e) (K.add (K.mul a f) (K.mul b (D f))) := by lib_ring
      rw [z, hw]
      lib_ring⟩

end

end EtaleAlg

#print axioms EtaleAlg.Etale
#print axioms EtaleAlg.etale_factor
#print axioms EtaleAlg.etale_mul
#print axioms EtaleAlg.etale_mul_ex
#print axioms EtaleAlg.deriv_one
#print axioms EtaleAlg.etale_unit
