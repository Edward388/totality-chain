/-
  ym/TwVert — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 28): a time plaquette of SU(2) when the holonomy
  changes between the two times, as an exact polynomial.
  A quaternion is a pair of complex numbers, the part along the axis of the torus and the part in the plane (to).  g, a, b, κ are quaternions whose part
  along the axis is real (g0, a0, b0, κ0) and whose plane parts are complex numbers g, a, b, κ; E = C + i D is the change of the holonomy.
    tom      the product of two quaternions in this form
    vert     **re (g a κ* E b*) = C Wr − D Vi**, with
             Wr + i Vi = (b0 g0 + b ḡ)(a0 κ0 + a κ̄) − (b0 g − g0 b)(κ0 a − a0 κ)‾
    vi       for a0 = b0 = g0 = κ0 = 1 and κ = g + d g: **Vi = Im ((2 a + (a − b) d̄) ḡ + b ā + |g|² d̄ + b ḡ a κ̄)**
    dph      if d + e + 1 = (d + 1) E² then e = 2 i D E (d + 1), for C² + D² = 1; in vert the background of b is that of a turned by E*, so there dph is used
             with −D in place of D (ym/TwStep)
  So the part linear in g is D Im (2 a ḡ), up to a term with a − b and one more factor d; this is the coupling of ym/TwAnti with λ = 1 for neighbouring
  fields.  In vi the real parts are set to 1, which is the second order and not the exact plaquette.  The sum over the directions and the error terms are
  not treated here.  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwAnti
import ym.TimeQuad

namespace TwVert

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PlaqMove
open TwMode (Cx cm ca cn cc cq cxe)

variable {R : Type} (K : DetChain.CRing R)

/-- a quaternion from its part along the axis and its plane part -/
def to (d o : Cx R) : H4 R := ⟨d.a, ⟨o.a, o.b, d.b⟩⟩

theorem tom (d o d' o' : Cx R) : qm K (to d o) (to d' o') = to (ca K (cm K d d') (cn K (cm K o (cc K o')))) (ca K (cm K d o') (cm K o (cc K d'))) := by
  cases d
  cases o
  cases d'
  cases o'
  apply h4_ext
  · dsimp only [to, qm, dot, cr, sc, ad, ng, ca, cm, cn, cc]
    lib_ring
  · dsimp only [to, qm, dot, cr, sc, ad, ng, ca, cm, cn, cc]
    lib_ring
  · dsimp only [to, qm, dot, cr, sc, ad, ng, ca, cm, cn, cc]
    lib_ring
  · dsimp only [to, qm, dot, cr, sc, ad, ng, ca, cm, cn, cc]
    lib_ring

theorem toc (d o : Cx R) : qc K (to d o) = to (cc K d) (cn K o) := by
  cases d
  cases o
  rfl

/-- a real number -/
def rl (x : R) : Cx R := ⟨x, K.zero⟩
/-- the zero -/
def ze : Cx R := ⟨K.zero, K.zero⟩

/-- Wr + i Vi -/
def wv (g0 a0 b0 k0 : R) (g a b k : Cx R) : Cx R :=
  ca K (cm K (ca K (rl K (K.mul b0 g0)) (cm K b (cc K g))) (ca K (rl K (K.mul a0 k0)) (cm K a (cc K k))))
    (cn K (cm K (ca K (cm K (rl K b0) g) (cn K (cm K (rl K g0) b))) (cc K (ca K (cm K (rl K k0) a) (cn K (cm K (rl K a0) k))))))

/-- the part along the axis of (g a)(κ* E) b*, in complex numbers -/
theorem alg (g0 a0 b0 k0 : R) (g a b k E : Cx R) :
    (ca K (cm K (ca K (cm K (rl K g0) (rl K a0)) (cn K (cm K g (cc K a)))) (cm K (rl K k0) E))
      (cn K (cm K (ca K (cm K (rl K g0) a) (cm K g (cc K (rl K a0)))) (cc K (cm K (cn K k) (cc K E)))))) =
    cm K E (ca K (cm K (rl K k0) (ca K (cm K (rl K g0) (rl K a0)) (cn K (cm K g (cc K a))))) (cm K (ca K (cm K (rl K g0) a) (cm K g (rl K a0))) (cc K k))) := by
  cases g
  cases a
  cases k
  cases E
  apply cxe
  · dsimp only [ca, cm, cn, cc, rl]
    lib_ring
  · dsimp only [ca, cm, cn, cc, rl]
    lib_ring

/-- **the plaquette with a change of the holonomy** -/
theorem vert (g0 a0 b0 k0 C D : R) (g a b k : Cx R) :
    (qm K (qm K (qm K (qm K (to (rl K g0) g) (to (rl K a0) a)) (qc K (to (rl K k0) k))) (to ⟨C, D⟩ (ze K))) (qc K (to (rl K b0) b))).w =
    K.add (K.mul C (wv K g0 a0 b0 k0 g a b k).a) (K.neg (K.mul D (wv K g0 a0 b0 k0 g a b k).b)) := by
  rw [toc, toc, tom, tom, tom, tom]
  cases g
  cases a
  cases b
  cases k
  dsimp only [to, wv, ca, cm, cn, cc, rl, ze]
  lib_ring

/-- **the part of second order**, κ = g + d g -/
theorem vi (g a b d : Cx R) : (wv K K.one K.one K.one K.one g a b (ca K g (cm K d g))).b =
    (ca K (ca K (cm K (ca K (ca K a a) (cm K (ca K a (cn K b)) (cc K d))) (cc K g)) (cm K b (cc K a)))
      (ca K (cm K (rl K (cq K g)) (cc K d)) (cm K (cm K b (cc K g)) (cm K a (cc K (ca K g (cm K d g))))))).b := by
  cases g
  cases a
  cases b
  cases d
  dsimp only [wv, ca, cm, cn, cc, rl, cq]
  lib_ring

/-- **the change of the difference operator** -/
theorem dph (C D : R) (h : K.add (K.mul C C) (K.mul D D) = K.one) (d e : Cx R) (he : ca K (ca K d e) (rl K K.one) = cm K (ca K d (rl K K.one)) (cm K ⟨C, D⟩ ⟨C, D⟩)) :
    e = cm K (cm K ⟨K.zero, K.add D D⟩ ⟨C, D⟩) (ca K d (rl K K.one)) := by
  have p : e = ca K (ca K (ca K d e) (rl K K.one)) (cn K (ca K d (rl K K.one))) := by
    cases d
    cases e
    apply cxe
    · dsimp only [ca, cn, rl]
      lib_ring
    · dsimp only [ca, cn, rl]
      lib_ring
  have q : K.one = K.add (K.mul C C) (K.mul D D) := h.symm
  have r : cm K ⟨C, D⟩ ⟨C, D⟩ = ca K (rl K K.one) (cm K ⟨K.zero, K.add D D⟩ ⟨C, D⟩) := by
    apply cxe
    · show K.add (K.mul C C) (K.neg (K.mul D D)) = K.add K.one (K.add (K.mul K.zero C) (K.neg (K.mul (K.add D D) D)))
      rw [q]
      lib_ring
    · dsimp only [ca, cm, rl]
      lib_ring
  rw [he, r] at p
  rw [p]
  generalize cm K ⟨K.zero, K.add D D⟩ ⟨C, D⟩ = z
  cases z
  cases d
  apply cxe
  · dsimp only [ca, cm, cn, rl]
    lib_ring
  · dsimp only [ca, cm, cn, rl]
    lib_ring

end TwVert
#print axioms TwVert.tom
#print axioms TwVert.toc
#print axioms TwVert.alg
#print axioms TwVert.vert
#print axioms TwVert.vi
#print axioms TwVert.dph
