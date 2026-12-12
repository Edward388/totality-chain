/-
  lang/QCAlg — T51 / G4 (b1) at all n, (sw4) uniqueness (ii), ring part: with atoms for x, x̄, y, ȳ, c, c̄, c′, c̄′ in O:
  **if x A + u y = 1 (u = −x̄ c + ȳ M), x (c̄′ − c̄) = M q₁, x̄ (c′ − c) = M q₁′, c c̄ + 1 = M t, c′ c̄′ + 1 = M t′, then
  c′ − c = M W** for an explicit W: first x (c′ − c) = c c′ · x (c̄′ − c̄) − x c (c′ c̄′ + 1) + x c′ (c c̄ + 1) is a multiple
  of M, then c′ − c = A · x (c′ − c) + y · u (c′ − c).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Ring11
import lib.RingTac
import lib.IntRing

namespace QCAlg

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem xz (x c cb c' cb' M q1 t t' : Int × Int)
    (h1 : (𝕆).mul x ((𝕆).add cb' ((𝕆).neg cb)) = (𝕆).mul M q1)
    (hc : (𝕆).add ((𝕆).mul c cb) (𝕆).one = (𝕆).mul M t)
    (hc' : (𝕆).add ((𝕆).mul c' cb') (𝕆).one = (𝕆).mul M t') :
    (𝕆).mul x ((𝕆).add c' ((𝕆).neg c))
      = (𝕆).mul M ((𝕆).add ((𝕆).add ((𝕆).mul ((𝕆).mul c c') q1) ((𝕆).neg ((𝕆).mul ((𝕆).mul x c) t'))) ((𝕆).mul ((𝕆).mul x c') t)) :=
  calc (𝕆).mul x ((𝕆).add c' ((𝕆).neg c))
      = (𝕆).add ((𝕆).add ((𝕆).mul ((𝕆).mul c c') ((𝕆).mul x ((𝕆).add cb' ((𝕆).neg cb))))
          ((𝕆).neg ((𝕆).mul ((𝕆).mul x c) ((𝕆).add ((𝕆).mul c' cb') (𝕆).one))))
          ((𝕆).mul ((𝕆).mul x c') ((𝕆).add ((𝕆).mul c cb) (𝕆).one)) := by lib_ring
    _ = (𝕆).add ((𝕆).add ((𝕆).mul ((𝕆).mul c c') ((𝕆).mul M q1))
          ((𝕆).neg ((𝕆).mul ((𝕆).mul x c) ((𝕆).mul M t'))))
          ((𝕆).mul ((𝕆).mul x c') ((𝕆).mul M t)) := by rw [h1, hc, hc']
    _ = (𝕆).mul M ((𝕆).add ((𝕆).add ((𝕆).mul ((𝕆).mul c c') q1) ((𝕆).neg ((𝕆).mul ((𝕆).mul x c) t'))) ((𝕆).mul ((𝕆).mul x c') t)) := by
          lib_ring

theorem c_eq (x xb y yb c cb c' cb' A M q1 q1b t t' : Int × Int)
    (hb : (𝕆).add ((𝕆).mul x A) ((𝕆).mul ((𝕆).add ((𝕆).neg ((𝕆).mul xb c)) ((𝕆).mul yb M)) y) = (𝕆).one)
    (h1 : (𝕆).mul x ((𝕆).add cb' ((𝕆).neg cb)) = (𝕆).mul M q1)
    (h1b : (𝕆).mul xb ((𝕆).add c' ((𝕆).neg c)) = (𝕆).mul M q1b)
    (hc : (𝕆).add ((𝕆).mul c cb) (𝕆).one = (𝕆).mul M t)
    (hc' : (𝕆).add ((𝕆).mul c' cb') (𝕆).one = (𝕆).mul M t') :
    (𝕆).add c' ((𝕆).neg c) = (𝕆).mul M
      ((𝕆).add ((𝕆).mul A ((𝕆).add ((𝕆).add ((𝕆).mul ((𝕆).mul c c') q1) ((𝕆).neg ((𝕆).mul ((𝕆).mul x c) t'))) ((𝕆).mul ((𝕆).mul x c') t)))
        ((𝕆).mul y ((𝕆).add ((𝕆).neg ((𝕆).mul c q1b)) ((𝕆).mul yb ((𝕆).add c' ((𝕆).neg c)))))) := by
  have k := xz x c cb c' cb' M q1 t t' h1 hc hc'
  calc (𝕆).add c' ((𝕆).neg c)
      = (𝕆).mul ((𝕆).add c' ((𝕆).neg c)) (𝕆).one := by lib_ring
    _ = (𝕆).mul ((𝕆).add c' ((𝕆).neg c))
          ((𝕆).add ((𝕆).mul x A) ((𝕆).mul ((𝕆).add ((𝕆).neg ((𝕆).mul xb c)) ((𝕆).mul yb M)) y)) := by rw [hb]
    _ = (𝕆).add ((𝕆).mul A ((𝕆).mul x ((𝕆).add c' ((𝕆).neg c))))
          ((𝕆).mul y ((𝕆).add ((𝕆).neg ((𝕆).mul c ((𝕆).mul xb ((𝕆).add c' ((𝕆).neg c)))))
            ((𝕆).mul M ((𝕆).mul yb ((𝕆).add c' ((𝕆).neg c)))))) := by lib_ring
    _ = (𝕆).add ((𝕆).mul A ((𝕆).mul M ((𝕆).add ((𝕆).add ((𝕆).mul ((𝕆).mul c c') q1) ((𝕆).neg ((𝕆).mul ((𝕆).mul x c) t'))) ((𝕆).mul ((𝕆).mul x c') t))))
          ((𝕆).mul y ((𝕆).add ((𝕆).neg ((𝕆).mul c ((𝕆).mul M q1b)))
            ((𝕆).mul M ((𝕆).mul yb ((𝕆).add c' ((𝕆).neg c)))))) := by rw [k, h1b]
    _ = (𝕆).mul M
      ((𝕆).add ((𝕆).mul A ((𝕆).add ((𝕆).add ((𝕆).mul ((𝕆).mul c c') q1) ((𝕆).neg ((𝕆).mul ((𝕆).mul x c) t'))) ((𝕆).mul ((𝕆).mul x c') t)))
        ((𝕆).mul y ((𝕆).add ((𝕆).neg ((𝕆).mul c q1b)) ((𝕆).mul yb ((𝕆).add c' ((𝕆).neg c)))))) := by lib_ring

end QCAlg

#print axioms QCAlg.xz
#print axioms QCAlg.c_eq
