/-
  lang/CechRefHom — LGL Shimura step, piece E3 (independence of the refinement map in degree 1). Two refinement maps
  φ, ψ of a cover V of a cover U (V_a ⊂ U_(φ a) ∩ U_(ψ a)) induce chain-homotopic pullbacks on Čech 1-cocycles:
      φ^* c − ψ^* c = − δ0' h,     h_a = (c_(φ a, ψ a))|V_a                     (refine_htpy)
  so Ȟ^1(U) → Ȟ^1(V) does not depend on the chosen refinement map. The presheaf is modelled by restrictions res on
  U-intersections, res' on V-intersections, and transfers ω u s : F(U_u) → F(V_s); the hypotheses are additivity of
  ω and the presheaf identities ω u' s ∘ res u u' = ω u s (u ⊆ u') and res' s t ∘ ω u s = ω u t (s ⊆ t).
    Sub, sub1, sub2, m0, m1, m2, pbw, hom, alg, alg2, cocyc_w, refine_htpy
  Lean 4 core plus lang/CechCx; proofs by hand (lib_ring), no axioms.
-/
import lang.CechCx

namespace CechRefHom

open DetChain LibRing CechCx

/-- index-list inclusion u ⊆ v (so U_v ⊂ U_u). -/
def Sub (u v : List Nat) : Prop := ∀ x, List.Mem x u → List.Mem x v

theorem m0 {a : Nat} {l : List Nat} : List.Mem a (a :: l) := List.Mem.head l

theorem m1 {a b : Nat} {l : List Nat} : List.Mem a (b :: a :: l) := List.Mem.tail b (List.Mem.head l)

theorem m2 {a b c : Nat} {l : List Nat} : List.Mem a (b :: c :: a :: l) :=
  List.Mem.tail b (List.Mem.tail c (List.Mem.head l))

theorem sub1 {i : Nat} {u : List Nat} (hi : List.Mem i u) : Sub [i] u := by
  show ∀ x, List.Mem x [i] → List.Mem x u
  intro x hx
  cases hx with
  | head => exact hi
  | tail _ h => cases h

theorem sub2 {i j : Nat} {u : List Nat} (hi : List.Mem i u) (hj : List.Mem j u) : Sub [i, j] u := by
  show ∀ x, List.Mem x [i, j] → List.Mem x u
  intro x hx
  cases hx with
  | head => exact hi
  | tail _ h =>
    cases h with
    | head => exact hj
    | tail _ h2 => cases h2

section
variable {R : Type} (K : CRing R)

/-- (φ^* c)_(a b) through the transfer ω. -/
def pbw (ω : List Nat → List Nat → R → R) (φ : Nat → Nat) (c : Nat → Nat → R) (a b : Nat) : R :=
  ω [φ a, φ b] [a, b] (c (φ a) (φ b))

/-- the homotopy h_a = c_(φ a, ψ a) restricted to V_a. -/
def hom (ω : List Nat → List Nat → R → R) (φ ψ : Nat → Nat) (c : Nat → Nat → R) (a : Nat) : R :=
  ω [φ a, ψ a] [a] (c (φ a) (ψ a))

theorem alg (A B C D E : R) : K.add B (K.neg D) = K.add (K.neg (K.add E (K.neg C)))
    (K.add (K.neg (K.add (K.add A (K.neg B)) C)) (K.add (K.add E (K.neg D)) A)) := by lib_ring

theorem alg2 (Y : R) : K.add Y (K.add (K.neg K.zero) K.zero) = Y := by lib_ring

/-- the cocycle relation on U_i ∩ U_j ∩ U_k, transferred to V_s. -/
theorem cocyc_w (res : List Nat → List Nat → R → R) (ω : List Nat → List Nat → R → R)
    (hωa : ∀ u s x y, ω u s (K.add x y) = K.add (ω u s x) (ω u s y)) (hωn : ∀ u s x, ω u s (K.neg x) = K.neg (ω u s x))
    (hω0 : ∀ u s, ω u s K.zero = K.zero)
    (hfun : ∀ u u' s x, Sub u u' → ω u' s (res u u' x) = ω u s x)
    (c : Nat → Nat → R) (hc : ∀ i j k, d1 K res c i j k = K.zero) (i j k : Nat) (s : List Nat) :
    K.add (K.add (ω [j, k] s (c j k)) (K.neg (ω [i, k] s (c i k)))) (ω [i, j] s (c i j)) = K.zero := by
  have e := congrArg (ω [i, j, k] s) (hc i j k)
  rw [hω0] at e
  have e2 : ω [i, j, k] s (d1 K res c i j k)
      = K.add (K.add (ω [j, k] s (c j k)) (K.neg (ω [i, k] s (c i k)))) (ω [i, j] s (c i j)) := by
    show ω [i, j, k] s (K.add (K.add (res [j, k] [i, j, k] (c j k)) (K.neg (res [i, k] [i, j, k] (c i k))))
      (res [i, j] [i, j, k] (c i j))) = _
    rw [hωa, hωa, hωn, hfun [j, k] [i, j, k] s (c j k) (sub2 m1 m2), hfun [i, k] [i, j, k] s (c i k) (sub2 m0 m2),
      hfun [i, j] [i, j, k] s (c i j) (sub2 m0 m1)]
  rw [← e2]
  exact e

/-- **two refinement maps give homotopic pullbacks on 1-cocycles: φ^* c − ψ^* c = − δ0' h.** -/
theorem refine_htpy (res res' : List Nat → List Nat → R → R) (ω : List Nat → List Nat → R → R) (φ ψ : Nat → Nat)
    (hωa : ∀ u s x y, ω u s (K.add x y) = K.add (ω u s x) (ω u s y)) (hωn : ∀ u s x, ω u s (K.neg x) = K.neg (ω u s x))
    (hω0 : ∀ u s, ω u s K.zero = K.zero)
    (hfun : ∀ u u' s x, Sub u u' → ω u' s (res u u' x) = ω u s x)
    (hres : ∀ u s t x, Sub s t → res' s t (ω u s x) = ω u t x)
    (c : Nat → Nat → R) (hc : ∀ i j k, d1 K res c i j k = K.zero) (a b : Nat) :
    K.add (pbw ω φ c a b) (K.neg (pbw ω ψ c a b)) = K.neg (d0 K res' (hom ω φ ψ c) a b) := by
  have E1 := cocyc_w K res ω hωa hωn hω0 hfun c hc (φ a) (ψ a) (φ b) [a, b]
  have E2 := cocyc_w K res ω hωa hωn hω0 hfun c hc (ψ a) (φ b) (ψ b) [a, b]
  show K.add (ω [φ a, φ b] [a, b] (c (φ a) (φ b))) (K.neg (ω [ψ a, ψ b] [a, b] (c (ψ a) (ψ b))))
    = K.neg (K.add (res' [b] [a, b] (ω [φ b, ψ b] [b] (c (φ b) (ψ b))))
      (K.neg (res' [a] [a, b] (ω [φ a, ψ a] [a] (c (φ a) (ψ a))))))
  rw [hres [φ b, ψ b] [b] [a, b] (c (φ b) (ψ b)) (sub1 m1), hres [φ a, ψ a] [a] [a, b] (c (φ a) (ψ a)) (sub1 m0),
    alg K (ω [ψ a, φ b] [a, b] (c (ψ a) (φ b))) (ω [φ a, φ b] [a, b] (c (φ a) (φ b)))
      (ω [φ a, ψ a] [a, b] (c (φ a) (ψ a))) (ω [ψ a, ψ b] [a, b] (c (ψ a) (ψ b)))
      (ω [φ b, ψ b] [a, b] (c (φ b) (ψ b))), E1, E2, alg2]

end

end CechRefHom

#print axioms CechRefHom.Sub
#print axioms CechRefHom.m0
#print axioms CechRefHom.m1
#print axioms CechRefHom.m2
#print axioms CechRefHom.sub1
#print axioms CechRefHom.sub2
#print axioms CechRefHom.pbw
#print axioms CechRefHom.hom
#print axioms CechRefHom.alg
#print axioms CechRefHom.alg2
#print axioms CechRefHom.cocyc_w
#print axioms CechRefHom.refine_htpy
