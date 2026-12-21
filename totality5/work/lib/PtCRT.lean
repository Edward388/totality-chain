/-
  lib/PtCRT.lean — T46 shared library: the Chinese remainder theorem for coprime polynomials in the
  polynomial ring Pt K of lib/PolyCRing (any commutative ring with decidable equality):
    PCong m a b          m divides a − b
    pcong_refl, pcong_symm, pcong_trans     congruence is an equivalence relation
    crt                  u f + v g = 1  ⇒  h = a v g + b u f satisfies h ≡ a (mod f), h ≡ b (mod g)
    crt_unique           u f + v g = 1, h ≡ h' modulo f and modulo g  ⇒  h ≡ h' (mod f g)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtEuclidDemo

namespace LibPtCRT
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPtBezout LibPtCoprime

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- a ≡ b modulo m. -/
def PCong (m a b : Pt K) : Prop := PDvd K m ((polyR K).add a ((polyR K).neg b))

theorem pcong_refl (m a : Pt K) : PCong K m a a := ⟨(polyR K).zero, by lib_ring⟩

theorem pcong_symm (m a b : Pt K) (h : PCong K m a b) : PCong K m b a := by
  cases h with
  | intro c hc => exact ⟨(polyR K).neg c, by
      have t : (polyR K).add b ((polyR K).neg a) = (polyR K).neg ((polyR K).add a ((polyR K).neg b)) := by lib_ring
      rw [t, hc]; lib_ring⟩

theorem pcong_trans (m a b c : Pt K) (h1 : PCong K m a b) (h2 : PCong K m b c) : PCong K m a c := by
  cases h1 with
  | intro x hx =>
    cases h2 with
    | intro y hy => exact ⟨(polyR K).add x y, by
        have t : (polyR K).add a ((polyR K).neg c)
            = (polyR K).add ((polyR K).add a ((polyR K).neg b)) ((polyR K).add b ((polyR K).neg c)) := by lib_ring
        rw [t, hx, hy]; lib_ring⟩

/-- **Chinese remainder theorem.** -/
theorem crt (u v f g a b : Pt K) (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = (polyR K).one) :
    PCong K f ((polyR K).add ((polyR K).mul a ((polyR K).mul v g)) ((polyR K).mul b ((polyR K).mul u f))) a ∧
    PCong K g ((polyR K).add ((polyR K).mul a ((polyR K).mul v g)) ((polyR K).mul b ((polyR K).mul u f))) b := by
  have hvg : (polyR K).mul v g = (polyR K).add (polyR K).one ((polyR K).neg ((polyR K).mul u f)) := by
    rw [← e]; lib_ring
  have huf : (polyR K).mul u f = (polyR K).add (polyR K).one ((polyR K).neg ((polyR K).mul v g)) := by
    rw [← e]; lib_ring
  refine ⟨⟨(polyR K).add ((polyR K).mul b u) ((polyR K).neg ((polyR K).mul a u)), ?_⟩,
    ⟨(polyR K).add ((polyR K).mul a v) ((polyR K).neg ((polyR K).mul b v)), ?_⟩⟩
  · have t : (polyR K).add ((polyR K).add ((polyR K).mul a ((polyR K).mul v g)) ((polyR K).mul b ((polyR K).mul u f)))
        ((polyR K).neg a) = (polyR K).add ((polyR K).add ((polyR K).mul a (polyR K).one) ((polyR K).neg ((polyR K).mul a ((polyR K).mul u f))))
          ((polyR K).add ((polyR K).mul b ((polyR K).mul u f)) ((polyR K).neg a)) := by rw [hvg]; lib_ring
    rw [t]; lib_ring
  · have t : (polyR K).add ((polyR K).add ((polyR K).mul a ((polyR K).mul v g)) ((polyR K).mul b ((polyR K).mul u f)))
        ((polyR K).neg b) = (polyR K).add ((polyR K).mul a ((polyR K).mul v g))
          ((polyR K).add ((polyR K).add ((polyR K).mul b (polyR K).one) ((polyR K).neg ((polyR K).mul b ((polyR K).mul v g))))
            ((polyR K).neg b)) := by rw [huf]; lib_ring
    rw [t]; lib_ring

/-- **Uniqueness modulo f g.** -/
theorem crt_unique (u v f g h h' : Pt K) (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v g) = (polyR K).one)
    (hf : PCong K f h h') (hg : PCong K g h h') : PCong K ((polyR K).mul f g) h h' := by
  cases hf with
  | intro x hx =>
    cases hg with
    | intro y hy =>
      refine ⟨(polyR K).add ((polyR K).mul u y) ((polyR K).mul v x), ?_⟩
      have t : (polyR K).add h ((polyR K).neg h')
          = (polyR K).add ((polyR K).mul ((polyR K).mul u f) ((polyR K).add h ((polyR K).neg h')))
            ((polyR K).mul ((polyR K).mul v g) ((polyR K).add h ((polyR K).neg h'))) := by
        have t0 : (polyR K).add h ((polyR K).neg h')
            = (polyR K).mul ((polyR K).add ((polyR K).mul u f) ((polyR K).mul v g)) ((polyR K).add h ((polyR K).neg h')) := by
          rw [e]; lib_ring
        exact t0.trans (by lib_ring)
      rw [t]
      have t1 : (polyR K).mul ((polyR K).mul u f) ((polyR K).add h ((polyR K).neg h')) = (polyR K).mul ((polyR K).mul u f) ((polyR K).mul g y) := by
        rw [hy]
      have t2 : (polyR K).mul ((polyR K).mul v g) ((polyR K).add h ((polyR K).neg h')) = (polyR K).mul ((polyR K).mul v g) ((polyR K).mul f x) := by
        rw [hx]
      rw [t1, t2]; lib_ring

end LibPtCRT

#print axioms LibPtCRT.pcong_refl
#print axioms LibPtCRT.pcong_symm
#print axioms LibPtCRT.pcong_trans
#print axioms LibPtCRT.crt
#print axioms LibPtCRT.crt_unique
