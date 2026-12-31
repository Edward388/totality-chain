/-
  lang/CechRefCls — LGL Shimura step, piece E3 (the refinement map on Ȟ^1 is well defined and independent of the
  refinement map). In the transfer model of lang/CechRefHom:
      φ^* (δ0 e) = δ0' (φ^* e)                                              (pb_d0)
      c = c' + δ0 e, c' a cocycle  ⇒  φ^* c − ψ^* c' = δ0' (φ^* e) − δ0' h     (class_well)
  so cohomologous cocycles go to cohomologous cocycles under any two refinement maps: Ȟ^1(U) → Ȟ^1(V) is a well
  defined map that does not depend on the choice of refinement map.
    pb_d0, alg3, class_well
  Lean 4 core plus lang/CechRefFun; proofs by hand (lib_ring), no axioms.
-/
import lang.CechRefFun

namespace CechRefCls

open DetChain LibRing CechCx CechRefHom CechRefFun

section
variable {R : Type} (K : CRing R)

/-- **φ^* δ0 = δ0' φ^*.** -/
theorem pb_d0 (res res' : List Nat → List Nat → R → R) (ω : List Nat → List Nat → R → R) (φ : Nat → Nat)
    (hωa : ∀ u s x y, ω u s (K.add x y) = K.add (ω u s x) (ω u s y)) (hωn : ∀ u s x, ω u s (K.neg x) = K.neg (ω u s x))
    (hfun : ∀ u u' s x, Sub u u' → ω u' s (res u u' x) = ω u s x)
    (hres : ∀ u s t x, Sub s t → res' s t (ω u s x) = ω u t x) (e : Nat → R) (a b : Nat) :
    pw1 ω φ (d0 K res e) a b = d0 K res' (pw0 ω φ e) a b := by
  show ω [φ a, φ b] [a, b] (K.add (res [φ b] [φ a, φ b] (e (φ b))) (K.neg (res [φ a] [φ a, φ b] (e (φ a)))))
    = K.add (res' [b] [a, b] (ω [φ b] [b] (e (φ b)))) (K.neg (res' [a] [a, b] (ω [φ a] [a] (e (φ a)))))
  rw [hωa, hωn, hfun [φ b] [φ a, φ b] [a, b] (e (φ b)) (sub1 m1), hfun [φ a] [φ a, φ b] [a, b] (e (φ a)) (sub1 m0),
    hres [φ b] [b] [a, b] (e (φ b)) (sub1 m1), hres [φ a] [a] [a, b] (e (φ a)) (sub1 m0)]

theorem alg3 (P Q D : R) : K.add (K.add P D) (K.neg Q) = K.add D (K.add P (K.neg Q)) := by lib_ring

/-- **cohomologous cocycles stay cohomologous under any two refinement maps.** -/
theorem class_well (res res' : List Nat → List Nat → R → R) (ω : List Nat → List Nat → R → R) (φ ψ : Nat → Nat)
    (hωa : ∀ u s x y, ω u s (K.add x y) = K.add (ω u s x) (ω u s y)) (hωn : ∀ u s x, ω u s (K.neg x) = K.neg (ω u s x))
    (hfun : ∀ u u' s x, Sub u u' → ω u' s (res u u' x) = ω u s x)
    (hres : ∀ u s t x, Sub s t → res' s t (ω u s x) = ω u t x) (hω0 : ∀ u s, ω u s K.zero = K.zero)
    (c c' : Nat → Nat → R) (e : Nat → R) (hc' : ∀ i j k, d1 K res c' i j k = K.zero)
    (hce : ∀ i j, c i j = K.add (c' i j) (d0 K res e i j)) (a b : Nat) :
    K.add (pw1 ω φ c a b) (K.neg (pw1 ω ψ c' a b))
      = K.add (d0 K res' (pw0 ω φ e) a b) (K.neg (d0 K res' (hom ω φ ψ c') a b)) := by
  have q : ω [φ a, φ b] [a, b] (d0 K res e (φ a) (φ b)) = d0 K res' (pw0 ω φ e) a b :=
    pb_d0 K res res' ω φ hωa hωn hfun hres e a b
  have h1 : pw1 ω φ c a b = K.add (pw1 ω φ c' a b) (d0 K res' (pw0 ω φ e) a b) := by
    show ω [φ a, φ b] [a, b] (c (φ a) (φ b))
      = K.add (ω [φ a, φ b] [a, b] (c' (φ a) (φ b))) (d0 K res' (pw0 ω φ e) a b)
    rw [hce, hωa, q]
  have h2 : K.add (pw1 ω φ c' a b) (K.neg (pw1 ω ψ c' a b)) = K.neg (d0 K res' (hom ω φ ψ c') a b) :=
    refine_htpy K res res' ω φ ψ hωa hωn hω0 hfun hres c' hc' a b
  rw [h1, alg3, h2]

end

end CechRefCls

#print axioms CechRefCls.pb_d0
#print axioms CechRefCls.alg3
#print axioms CechRefCls.class_well
