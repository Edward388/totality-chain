/-
  lang/CechRefHom2 — LGL Shimura step, piece E3 (independence of the refinement map in degree 2). For two refinement
  maps φ, ψ of a cover V of a cover U (V_a ⊂ U_(φ a) ∩ U_(ψ a)) and a Čech 2-cocycle c on U, in the transfer model of
  lang/CechRefHom:
      φ^* c − ψ^* c = − δ1' h,   h_(x y) = c_(φx, ψx, ψy) − c_(φx, φy, ψy)   (the prism homotopy)   (refine_htpy2)
  The identity is −d2(φa, φb, φd, ψd) + d2(φa, φb, ψb, ψd) − d2(φa, ψa, ψb, ψd) transferred to V_a ∩ V_b ∩ V_d (the
  combination was found by a short search in Python before the proof). With lang/CechRefHom (degree 1)
  the maps Ȟ^1, Ȟ^2 (U) → Ȟ (V) do not depend on the refinement map.
    m3, sub3, pbw3, hom2, rH, alg, alg2, cocyc2_w, refine_htpy2
  Lean 4 core plus lang/CechCx2, lang/CechRefHom; proofs by hand (lib_ring), no axioms.
-/
import lang.CechCx2
import lang.CechRefHom

namespace CechRefHom2

open DetChain LibRing CechCx2 CechRefHom

theorem m3 {a b c e : Nat} {l : List Nat} : List.Mem a (b :: c :: e :: a :: l) :=
  List.Mem.tail b (List.Mem.tail c (List.Mem.tail e (List.Mem.head l)))

theorem sub3 {i j k : Nat} {u : List Nat} (hi : List.Mem i u) (hj : List.Mem j u) (hk : List.Mem k u) : Sub [i, j, k] u := by
  show ∀ x, List.Mem x [i, j, k] → List.Mem x u
  intro x hx
  cases hx with
  | head => exact hi
  | tail _ h =>
    cases h with
    | head => exact hj
    | tail _ h2 =>
      cases h2 with
      | head => exact hk
      | tail _ h3 => cases h3

section
variable {R : Type} (K : CRing R)

/-- (φ^* c)_(a b d) through the transfer ω. -/
def pbw3 (ω : List Nat → List Nat → R → R) (φ : Nat → Nat) (c : Nat → Nat → Nat → R) (a b d : Nat) : R :=
  ω [φ a, φ b, φ d] [a, b, d] (c (φ a) (φ b) (φ d))

/-- the prism homotopy h_(x y) = c_(φx, ψx, ψy) − c_(φx, φy, ψy), restricted to V_x ∩ V_y. -/
def hom2 (ω : List Nat → List Nat → R → R) (φ ψ : Nat → Nat) (c : Nat → Nat → Nat → R) (x y : Nat) : R :=
  K.add (ω [φ x, ψ x, ψ y] [x, y] (c (φ x) (ψ x) (ψ y))) (K.neg (ω [φ x, φ y, ψ y] [x, y] (c (φ x) (φ y) (ψ y))))

theorem rH (res' : List Nat → List Nat → R → R) (ω : List Nat → List Nat → R → R)
    (hra : ∀ s t x y, res' s t (K.add x y) = K.add (res' s t x) (res' s t y))
    (hrn : ∀ s t x, res' s t (K.neg x) = K.neg (res' s t x))
    (hres : ∀ u s t x, Sub s t → res' s t (ω u s x) = ω u t x)
    (u1 u2 s t : List Nat) (x1 x2 : R) (h : Sub s t) :
    res' s t (K.add (ω u1 s x1) (K.neg (ω u2 s x2))) = K.add (ω u1 t x1) (K.neg (ω u2 t x2)) := by
  rw [hra, hrn, hres u1 s t x1 h, hres u2 s t x2 h]

theorem alg (ABD abd Bbd BDd Aad ADd Aab ABb ABd Abd : R) : K.add ABD (K.neg abd)
    = K.add (K.neg (K.add (K.add (K.add Bbd (K.neg BDd)) (K.neg (K.add Aad (K.neg ADd)))) (K.add Aab (K.neg ABb))))
      (K.add (K.add (K.neg (K.add (K.add (K.add BDd (K.neg ADd)) ABd) (K.neg ABD)))
        (K.add (K.add (K.add Bbd (K.neg Abd)) ABd) (K.neg ABb)))
        (K.neg (K.add (K.add (K.add abd (K.neg Abd)) Aad) (K.neg Aab)))) := by lib_ring

theorem alg2 (Y : R) : K.add Y (K.add (K.add (K.neg K.zero) K.zero) (K.neg K.zero)) = Y := by lib_ring

/-- the 2-cocycle relation on U_i ∩ U_j ∩ U_k ∩ U_l, transferred to V_s. -/
theorem cocyc2_w (res : List Nat → List Nat → R → R) (ω : List Nat → List Nat → R → R)
    (hωa : ∀ u s x y, ω u s (K.add x y) = K.add (ω u s x) (ω u s y)) (hωn : ∀ u s x, ω u s (K.neg x) = K.neg (ω u s x))
    (hω0 : ∀ u s, ω u s K.zero = K.zero)
    (hfun : ∀ u u' s x, Sub u u' → ω u' s (res u u' x) = ω u s x)
    (c : Nat → Nat → Nat → R) (hc : ∀ i j k l, d2 K res c i j k l = K.zero) (i j k l : Nat) (s : List Nat) :
    K.add (K.add (K.add (ω [j, k, l] s (c j k l)) (K.neg (ω [i, k, l] s (c i k l)))) (ω [i, j, l] s (c i j l)))
      (K.neg (ω [i, j, k] s (c i j k))) = K.zero := by
  have e := congrArg (ω [i, j, k, l] s) (hc i j k l)
  rw [hω0] at e
  have e2 : ω [i, j, k, l] s (d2 K res c i j k l)
      = K.add (K.add (K.add (ω [j, k, l] s (c j k l)) (K.neg (ω [i, k, l] s (c i k l)))) (ω [i, j, l] s (c i j l)))
        (K.neg (ω [i, j, k] s (c i j k))) := by
    show ω [i, j, k, l] s (K.add (K.add (K.add (res [j, k, l] [i, j, k, l] (c j k l))
      (K.neg (res [i, k, l] [i, j, k, l] (c i k l)))) (res [i, j, l] [i, j, k, l] (c i j l)))
      (K.neg (res [i, j, k] [i, j, k, l] (c i j k)))) = _
    rw [hωa, hωa, hωa, hωn, hωn, hfun [j, k, l] [i, j, k, l] s (c j k l) (sub3 m1 m2 m3),
      hfun [i, k, l] [i, j, k, l] s (c i k l) (sub3 m0 m2 m3), hfun [i, j, l] [i, j, k, l] s (c i j l) (sub3 m0 m1 m3),
      hfun [i, j, k] [i, j, k, l] s (c i j k) (sub3 m0 m1 m2)]
  rw [← e2]
  exact e

/-- **two refinement maps give homotopic pullbacks on 2-cocycles: φ^* c − ψ^* c = − δ1' h.** -/
theorem refine_htpy2 (res res' : List Nat → List Nat → R → R) (ω : List Nat → List Nat → R → R) (φ ψ : Nat → Nat)
    (hωa : ∀ u s x y, ω u s (K.add x y) = K.add (ω u s x) (ω u s y)) (hωn : ∀ u s x, ω u s (K.neg x) = K.neg (ω u s x))
    (hω0 : ∀ u s, ω u s K.zero = K.zero)
    (hfun : ∀ u u' s x, Sub u u' → ω u' s (res u u' x) = ω u s x)
    (hra : ∀ s t x y, res' s t (K.add x y) = K.add (res' s t x) (res' s t y))
    (hrn : ∀ s t x, res' s t (K.neg x) = K.neg (res' s t x))
    (hres : ∀ u s t x, Sub s t → res' s t (ω u s x) = ω u t x)
    (c : Nat → Nat → Nat → R) (hc : ∀ i j k l, d2 K res c i j k l = K.zero) (a b d : Nat) :
    K.add (pbw3 ω φ c a b d) (K.neg (pbw3 ω ψ c a b d)) = K.neg (CechCx.d1 K res' (hom2 K ω φ ψ c) a b d) := by
  have E1 := cocyc2_w K res ω hωa hωn hω0 hfun c hc (φ a) (φ b) (φ d) (ψ d) [a, b, d]
  have E2 := cocyc2_w K res ω hωa hωn hω0 hfun c hc (φ a) (φ b) (ψ b) (ψ d) [a, b, d]
  have E3 := cocyc2_w K res ω hωa hωn hω0 hfun c hc (φ a) (ψ a) (ψ b) (ψ d) [a, b, d]
  show K.add (ω [φ a, φ b, φ d] [a, b, d] (c (φ a) (φ b) (φ d))) (K.neg (ω [ψ a, ψ b, ψ d] [a, b, d] (c (ψ a) (ψ b) (ψ d))))
    = K.neg (K.add (K.add (res' [b, d] [a, b, d] (K.add (ω [φ b, ψ b, ψ d] [b, d] (c (φ b) (ψ b) (ψ d)))
        (K.neg (ω [φ b, φ d, ψ d] [b, d] (c (φ b) (φ d) (ψ d))))))
      (K.neg (res' [a, d] [a, b, d] (K.add (ω [φ a, ψ a, ψ d] [a, d] (c (φ a) (ψ a) (ψ d)))
        (K.neg (ω [φ a, φ d, ψ d] [a, d] (c (φ a) (φ d) (ψ d))))))))
      (res' [a, b] [a, b, d] (K.add (ω [φ a, ψ a, ψ b] [a, b] (c (φ a) (ψ a) (ψ b)))
        (K.neg (ω [φ a, φ b, ψ b] [a, b] (c (φ a) (φ b) (ψ b)))))))
  rw [rH K res' ω hra hrn hres [φ b, ψ b, ψ d] [φ b, φ d, ψ d] [b, d] [a, b, d] (c (φ b) (ψ b) (ψ d)) (c (φ b) (φ d) (ψ d))
      (sub2 m1 m2),
    rH K res' ω hra hrn hres [φ a, ψ a, ψ d] [φ a, φ d, ψ d] [a, d] [a, b, d] (c (φ a) (ψ a) (ψ d)) (c (φ a) (φ d) (ψ d))
      (sub2 m0 m2),
    rH K res' ω hra hrn hres [φ a, ψ a, ψ b] [φ a, φ b, ψ b] [a, b] [a, b, d] (c (φ a) (ψ a) (ψ b)) (c (φ a) (φ b) (ψ b))
      (sub2 m0 m1),
    alg K (ω [φ a, φ b, φ d] [a, b, d] (c (φ a) (φ b) (φ d))) (ω [ψ a, ψ b, ψ d] [a, b, d] (c (ψ a) (ψ b) (ψ d))) (ω [φ b, ψ b, ψ d] [a, b, d] (c (φ b) (ψ b) (ψ d))) (ω [φ b, φ d, ψ d] [a, b, d] (c (φ b) (φ d) (ψ d))) (ω [φ a, ψ a, ψ d] [a, b, d] (c (φ a) (ψ a) (ψ d))) (ω [φ a, φ d, ψ d] [a, b, d] (c (φ a) (φ d) (ψ d))) (ω [φ a, ψ a, ψ b] [a, b, d] (c (φ a) (ψ a) (ψ b))) (ω [φ a, φ b, ψ b] [a, b, d] (c (φ a) (φ b) (ψ b))) (ω [φ a, φ b, ψ d] [a, b, d] (c (φ a) (φ b) (ψ d))) (ω [φ a, ψ b, ψ d] [a, b, d] (c (φ a) (ψ b) (ψ d))), E1, E2, E3, alg2]

end

end CechRefHom2

#print axioms CechRefHom2.m3
#print axioms CechRefHom2.sub3
#print axioms CechRefHom2.pbw3
#print axioms CechRefHom2.hom2
#print axioms CechRefHom2.rH
#print axioms CechRefHom2.alg
#print axioms CechRefHom2.alg2
#print axioms CechRefHom2.cocyc2_w
#print axioms CechRefHom2.refine_htpy2
