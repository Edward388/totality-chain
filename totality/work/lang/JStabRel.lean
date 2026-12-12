/-
  lang/JStabRel — T51 / G4 (b1) at all n, (sw2c) the j-matrix relations: for M = O(g, h) + O(0, k) ⊆ O² stable under
  j (x, y) = (−ȳ, x̄), with witnesses  j(g, h) = c (g, h) + e (0, k)  and  j(0, k) = c′ (g, h) + f (0, k)  and g, k ≠ 0:
    R1: c̄ c + ē c′ + 1 = 0,   R3: c̄′ c + f̄ c′ = 0,   R4: c̄′ e + f̄ f + 1 = 0   (from j² = −1 and j(αv) = ᾱ j v),
  hence the hypotheses of JStabCop.gammas:  c′ ē = c̄′ e,  c′ c̄ + f c̄′ = 0,  u ū = 1 for u = c f − e c′.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.JStabCop

namespace JStabRel

open Euc11 (en nrm cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem cj_mul (x y : Int × Int) : cj ((𝕆).mul x y) = (𝕆).mul (cj x) (cj y) :=
  Prod.ext (show ((x.1) * (y.1) + -(((x.2) * (y.2) + (x.2) * (y.2)) + (x.2) * (y.2))) + (((x.1) * (y.2) + (x.2) * (y.1)) + (x.2) * (y.2)) = ((x.1) + (x.2)) * ((y.1) + (y.2)) + -(((-(x.2)) * (-(y.2)) + (-(x.2)) * (-(y.2))) + (-(x.2)) * (-(y.2))) by lib_int) (show -(((x.1) * (y.2) + (x.2) * (y.1)) + (x.2) * (y.2)) = (((x.1) + (x.2)) * (-(y.2)) + (-(x.2)) * ((y.1) + (y.2))) + (-(x.2)) * (-(y.2)) by lib_int)

theorem cj_add (x y : Int × Int) : cj ((𝕆).add x y) = (𝕆).add (cj x) (cj y) :=
  Prod.ext (show ((x.1) + (y.1)) + ((x.2) + (y.2)) = ((x.1) + (x.2)) + ((y.1) + (y.2)) by lib_int) (show -((x.2) + (y.2)) = (-(x.2)) + (-(y.2)) by lib_int)

theorem cj_neg (x : Int × Int) : cj ((𝕆).neg x) = (𝕆).neg (cj x) :=
  Prod.ext (show (-(x.1)) + (-(x.2)) = -((x.1) + (x.2)) by lib_int) (show -(-(x.2)) = -(-(x.2)) by lib_int)

theorem cj_cj (x : Int × Int) : cj (cj x) = x :=
  Prod.ext (show ((x.1) + (x.2)) + (-(x.2)) = x.1 by lib_int) (show -(-(x.2)) = x.2 by lib_int)

theorem cj_one : cj (𝕆).one = (𝕆).one := rfl
theorem cj_zero : cj (𝕆).zero = (𝕆).zero := rfl

theorem neg_inv (a b : Int × Int) (h : (𝕆).neg a = b) : a = (𝕆).neg b := by
  rw [← h]; lib_ring

/-- **R1, R3, R4.** -/
theorem rels (g h k c e c' f : Int × Int) (G K : Nat) (hg : nrm g = G + 1) (hk : nrm k = K + 1)
    (w1a : (𝕆).neg (cj h) = (𝕆).mul c g) (w1b : cj g = (𝕆).add ((𝕆).mul c h) ((𝕆).mul e k))
    (w2a : (𝕆).neg (cj k) = (𝕆).mul c' g) (w2b : (𝕆).zero = (𝕆).add ((𝕆).mul c' h) ((𝕆).mul f k)) :
    (𝕆).add ((𝕆).add ((𝕆).mul (cj c) c) ((𝕆).mul (cj e) c')) (𝕆).one = (𝕆).zero ∧
    (𝕆).add ((𝕆).mul (cj c') c) ((𝕆).mul (cj f) c') = (𝕆).zero ∧
    (𝕆).add ((𝕆).add ((𝕆).mul (cj c') e) ((𝕆).mul (cj f) f)) (𝕆).one = (𝕆).zero := by
  have E5 : cj h = (𝕆).neg ((𝕆).mul c g) := neg_inv _ _ w1a
  have E6 : cj k = (𝕆).neg ((𝕆).mul c' g) := neg_inv _ _ w2a
  have E3 : g = (𝕆).add ((𝕆).mul (cj c) (cj h)) ((𝕆).mul (cj e) (cj k)) := by
    have t := congrArg cj w1b
    rw [cj_cj, cj_add, cj_mul, cj_mul] at t
    exact t
  have E4 : (𝕆).zero = (𝕆).add ((𝕆).mul (cj c') (cj h)) ((𝕆).mul (cj f) (cj k)) := by
    have t := congrArg cj w2b
    rw [cj_zero, cj_add, cj_mul, cj_mul] at t
    exact t
  have E2 : (𝕆).neg k = (𝕆).mul (cj c') (cj g) := by
    have t := congrArg cj w2a
    rw [cj_neg, cj_cj, cj_mul] at t
    exact t
  rw [E5, E6] at E3 E4
  rw [w1b] at E2
  -- R1
  have R1 : (𝕆).add ((𝕆).add ((𝕆).mul (cj c) c) ((𝕆).mul (cj e) c')) (𝕆).one = (𝕆).zero := by
    refine JStabCop.cancel g _ _ G hg ?_
    calc (𝕆).mul g ((𝕆).add ((𝕆).add ((𝕆).mul (cj c) c) ((𝕆).mul (cj e) c')) (𝕆).one)
        = (𝕆).add g ((𝕆).neg ((𝕆).add ((𝕆).mul (cj c) ((𝕆).neg ((𝕆).mul c g))) ((𝕆).mul (cj e) ((𝕆).neg ((𝕆).mul c' g))))) := by lib_ring
      _ = (𝕆).add g ((𝕆).neg g) := by rw [← E3]
      _ = (𝕆).mul g (𝕆).zero := by lib_ring
  -- R3
  have R3 : (𝕆).add ((𝕆).mul (cj c') c) ((𝕆).mul (cj f) c') = (𝕆).zero := by
    refine JStabCop.cancel g _ _ G hg ?_
    calc (𝕆).mul g ((𝕆).add ((𝕆).mul (cj c') c) ((𝕆).mul (cj f) c'))
        = (𝕆).neg ((𝕆).add ((𝕆).mul (cj c') ((𝕆).neg ((𝕆).mul c g))) ((𝕆).mul (cj f) ((𝕆).neg ((𝕆).mul c' g)))) := by lib_ring
      _ = (𝕆).neg (𝕆).zero := by rw [← E4]
      _ = (𝕆).mul g (𝕆).zero := by lib_ring
  -- R4
  have hfk : (𝕆).mul f k = (𝕆).neg ((𝕆).mul c' h) :=
    calc (𝕆).mul f k = (𝕆).add ((𝕆).add ((𝕆).mul c' h) ((𝕆).mul f k)) ((𝕆).neg ((𝕆).mul c' h)) := by lib_ring
      _ = (𝕆).add (𝕆).zero ((𝕆).neg ((𝕆).mul c' h)) := by rw [← w2b]
      _ = (𝕆).neg ((𝕆).mul c' h) := by lib_ring
  have hcc : (𝕆).mul (cj c') c = (𝕆).neg ((𝕆).mul (cj f) c') :=
    calc (𝕆).mul (cj c') c = (𝕆).add ((𝕆).add ((𝕆).mul (cj c') c) ((𝕆).mul (cj f) c')) ((𝕆).neg ((𝕆).mul (cj f) c')) := by lib_ring
      _ = (𝕆).add (𝕆).zero ((𝕆).neg ((𝕆).mul (cj f) c')) := by rw [R3]
      _ = (𝕆).neg ((𝕆).mul (cj f) c') := by lib_ring
  have R4 : (𝕆).add ((𝕆).add ((𝕆).mul (cj c') e) ((𝕆).mul (cj f) f)) (𝕆).one = (𝕆).zero := by
    refine JStabCop.cancel k _ _ K hk ?_
    calc (𝕆).mul k ((𝕆).add ((𝕆).add ((𝕆).mul (cj c') e) ((𝕆).mul (cj f) f)) (𝕆).one)
        = (𝕆).add ((𝕆).add k ((𝕆).mul (cj c') ((𝕆).add ((𝕆).mul c h) ((𝕆).mul e k))))
            ((𝕆).add ((𝕆).mul (cj f) ((𝕆).mul f k)) ((𝕆).neg ((𝕆).mul ((𝕆).mul (cj c') c) h))) := by lib_ring
      _ = (𝕆).add ((𝕆).add k ((𝕆).neg k))
            ((𝕆).add ((𝕆).mul (cj f) ((𝕆).neg ((𝕆).mul c' h))) ((𝕆).neg ((𝕆).mul ((𝕆).neg ((𝕆).mul (cj f) c')) h))) := by
          rw [← E2, hfk, hcc]
      _ = (𝕆).mul k (𝕆).zero := by lib_ring
  exact ⟨R1, R3, R4⟩

/-- **the hypotheses of JStabCop.gammas.** -/
theorem gammas_hyps (c e c' f : Int × Int)
    (R1 : (𝕆).add ((𝕆).add ((𝕆).mul (cj c) c) ((𝕆).mul (cj e) c')) (𝕆).one = (𝕆).zero)
    (R3 : (𝕆).add ((𝕆).mul (cj c') c) ((𝕆).mul (cj f) c') = (𝕆).zero)
    (R4 : (𝕆).add ((𝕆).add ((𝕆).mul (cj c') e) ((𝕆).mul (cj f) f)) (𝕆).one = (𝕆).zero) :
    (𝕆).mul c' (cj e) = (𝕆).mul (cj c') e ∧
    (𝕆).add ((𝕆).mul c' (cj c)) ((𝕆).mul f (cj c')) = (𝕆).zero ∧
    (𝕆).mul ((𝕆).add ((𝕆).mul c f) ((𝕆).neg ((𝕆).mul e c')))
      ((𝕆).add ((𝕆).mul (cj c) (cj f)) ((𝕆).neg ((𝕆).mul (cj e) (cj c')))) = (𝕆).one := by
  have R1c : (𝕆).add ((𝕆).add ((𝕆).mul c (cj c)) ((𝕆).mul e (cj c'))) (𝕆).one = (𝕆).zero := by
    have t := congrArg cj R1
    rw [cj_zero, cj_add, cj_add, cj_mul, cj_mul, cj_cj, cj_cj, cj_one] at t
    exact t
  have R3c : (𝕆).add ((𝕆).mul c' (cj c)) ((𝕆).mul f (cj c')) = (𝕆).zero := by
    have t := congrArg cj R3
    rw [cj_zero, cj_add, cj_mul, cj_mul, cj_cj, cj_cj] at t
    exact t
  have H1 : (𝕆).mul c' (cj e) = (𝕆).mul (cj c') e :=
    calc (𝕆).mul c' (cj e) = (𝕆).add ((𝕆).mul (cj c') e)
          ((𝕆).add ((𝕆).add ((𝕆).add ((𝕆).mul (cj c) c) ((𝕆).mul (cj e) c')) (𝕆).one)
            ((𝕆).neg ((𝕆).add ((𝕆).add ((𝕆).mul c (cj c)) ((𝕆).mul e (cj c'))) (𝕆).one))) := by lib_ring
      _ = (𝕆).add ((𝕆).mul (cj c') e) ((𝕆).add (𝕆).zero ((𝕆).neg (𝕆).zero)) := by rw [R1, R1c]
      _ = (𝕆).mul (cj c') e := by lib_ring
  have H1z : (𝕆).add ((𝕆).mul (cj e) c') ((𝕆).neg ((𝕆).mul (cj c') e)) = (𝕆).zero :=
    calc (𝕆).add ((𝕆).mul (cj e) c') ((𝕆).neg ((𝕆).mul (cj c') e))
        = (𝕆).add ((𝕆).mul c' (cj e)) ((𝕆).neg ((𝕆).mul (cj c') e)) := by lib_ring
      _ = (𝕆).add ((𝕆).mul (cj c') e) ((𝕆).neg ((𝕆).mul (cj c') e)) := by rw [H1]
      _ = (𝕆).zero := by lib_ring
  refine ⟨H1, R3c, ?_⟩
  -- u ū − 1 = B r1 + (Q − 1) r4 + Q h1 − f ē r3 − e f̄ r3c
  calc (𝕆).mul ((𝕆).add ((𝕆).mul c f) ((𝕆).neg ((𝕆).mul e c')))
        ((𝕆).add ((𝕆).mul (cj c) (cj f)) ((𝕆).neg ((𝕆).mul (cj e) (cj c'))))
      = (𝕆).add (𝕆).one ((𝕆).add ((𝕆).add ((𝕆).add
          ((𝕆).mul ((𝕆).mul (cj f) f) ((𝕆).add ((𝕆).add ((𝕆).mul (cj c) c) ((𝕆).mul (cj e) c')) (𝕆).one))
          ((𝕆).mul ((𝕆).add ((𝕆).mul (cj c') e) ((𝕆).neg (𝕆).one)) ((𝕆).add ((𝕆).add ((𝕆).mul (cj c') e) ((𝕆).mul (cj f) f)) (𝕆).one)))
          ((𝕆).mul ((𝕆).mul (cj c') e) ((𝕆).add ((𝕆).mul (cj e) c') ((𝕆).neg ((𝕆).mul (cj c') e)))))
          ((𝕆).neg ((𝕆).add ((𝕆).mul ((𝕆).mul f (cj e)) ((𝕆).add ((𝕆).mul (cj c') c) ((𝕆).mul (cj f) c')))
            ((𝕆).mul ((𝕆).mul e (cj f)) ((𝕆).add ((𝕆).mul c' (cj c)) ((𝕆).mul f (cj c'))))))) := by lib_ring
    _ = (𝕆).add (𝕆).one ((𝕆).add ((𝕆).add ((𝕆).add
          ((𝕆).mul ((𝕆).mul (cj f) f) (𝕆).zero)
          ((𝕆).mul ((𝕆).add ((𝕆).mul (cj c') e) ((𝕆).neg (𝕆).one)) (𝕆).zero))
          ((𝕆).mul ((𝕆).mul (cj c') e) (𝕆).zero))
          ((𝕆).neg ((𝕆).add ((𝕆).mul ((𝕆).mul f (cj e)) (𝕆).zero) ((𝕆).mul ((𝕆).mul e (cj f)) (𝕆).zero)))) := by
        rw [R1, R4, H1z, R3, R3c]
    _ = (𝕆).one := by lib_ring

end JStabRel

#print axioms JStabRel.cj_mul
#print axioms JStabRel.cj_add
#print axioms JStabRel.cj_neg
#print axioms JStabRel.cj_cj
#print axioms JStabRel.cj_one
#print axioms JStabRel.cj_zero
#print axioms JStabRel.neg_inv
#print axioms JStabRel.rels
#print axioms JStabRel.gammas_hyps
