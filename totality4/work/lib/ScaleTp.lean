/-
  lib/ScaleTp.lean — T46 shared library, cycle 624 (G392, G393): scalar multiples and transposes of local factor coefficients.

  Any commutative ring, sc λ M = λM, tp M = Mᵀ:
    e2_sc, e3_sc   e₂(λM) = λ²e₂(M), e₃(λM) = λ³e₃(M)       (character twist)
    e2_tp, e3_tp   e₂(Mᵀ) = e₂(M), e₃(Mᵀ) = e₃(M)
  Lean 4 core only, no axioms.
-/
import lib.TriE3

namespace LibScaleTp
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE3Rec

variable {R : Type} (K : CRing R)

def sc (l : R) (M : Nat → Nat → R) : Nat → Nat → R := fun i j => K.mul l (M i j)
def tp (M : Nat → Nat → R) : Nat → Nat → R := fun i j => M j i

theorem tr_sc (l : R) (n : Nat) (M : Nat → Nat → R) : trace (toSemi K) n (sc K l M) = K.mul l (trace (toSemi K) n M) :=
  (mul_sum (toSemi K) l _ _).symm

theorem sum_sc2 (l : R) (f g : Nat → R) (n : Nat) :
    sum (toSemi K) (fun t => K.mul (K.mul l (f t)) (K.mul l (g t))) (rng n) = K.mul (K.mul l l) (sum (toSemi K) (fun t => K.mul (f t) (g t)) (rng n)) :=
  (sum_ext (toSemi K) _ (fun t => K.mul (K.mul l l) (K.mul (f t) (g t))) (fun t => by generalize f t = a; generalize g t = b; lib_ring) _).trans (mul_sum (toSemi K) _ _ _).symm

theorem e2_sc (l : R) : ∀ (n : Nat) (M : Nat → Nat → R), e2 K n (sc K l M) = K.mul (K.mul l l) (e2 K n M)
  | 0, _ => by show K.zero = K.mul (K.mul l l) K.zero; lib_ring
  | n + 1, M => by
    show K.add (K.add (e2 K n (sc K l (sh M))) (K.mul (K.mul l (M 0 0)) (trace (toSemi K) n (sc K l (sh M)))))
        (K.neg (sum (toSemi K) (fun t => K.mul (K.mul l (M 0 (t + 1))) (K.mul l (M (t + 1) 0))) (rng n)))
      = K.mul (K.mul l l) (K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n))))
    rw [e2_sc l n (sh M), tr_sc, sum_sc2 K l (fun t => M 0 (t + 1)) (fun t => M (t + 1) 0)]
    generalize e2 K n (sh M) = E; generalize trace (toSemi K) n (sh M) = T
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n) = S; generalize M 0 0 = a
    lib_ring

theorem e3_sc (l : R) : ∀ (n : Nat) (M : Nat → Nat → R), e3 K n (sc K l M) = K.mul (K.mul (K.mul l l) l) (e3 K n M)
  | 0, _ => by show K.zero = K.mul (K.mul (K.mul l l) l) K.zero; lib_ring
  | n + 1, M => by
    show K.add (K.add (e3 K n (sc K l (sh M))) (K.mul (K.mul l (M 0 0)) (e2 K n (sc K l (sh M)))))
        (K.neg (sum (toSemi K) (fun t => K.mul (K.mul l (M 0 (t + 1)))
          (K.add (K.mul (K.mul l (M (t + 1) 0)) (trace (toSemi K) n (sc K l (sh M))))
            (K.neg (sum (toSemi K) (fun r => K.mul (K.mul l (M (t + 1) (r + 1))) (K.mul l (M (r + 1) 0))) (rng n))))) (rng n)))
      = K.mul (K.mul (K.mul l l) l) (K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n))))
    rw [e3_sc l n (sh M), e2_sc K l n (sh M), tr_sc]
    have hin : ∀ t, sum (toSemi K) (fun r => K.mul (K.mul l (M (t + 1) (r + 1))) (K.mul l (M (r + 1) 0))) (rng n)
        = K.mul (K.mul l l) (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n)) :=
      fun t => sum_sc2 K l (fun r => M (t + 1) (r + 1)) (fun r => M (r + 1) 0) n
    rw [sum_ext (toSemi K) _ (fun t => K.mul (K.mul (K.mul l l) l) (K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n)))))) (fun t => by
      rw [hin t]
      generalize sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n) = S
      generalize trace (toSemi K) n (sh M) = T; generalize M 0 (t + 1) = b; generalize M (t + 1) 0 = c; lib_ring) _]
    have hm : sum (toSemi K) (fun t => K.mul (K.mul (K.mul l l) l) (K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n)))))) (rng n)
        = K.mul (K.mul (K.mul l l) l) (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n)) :=
      (mul_sum (toSemi K) _ _ _).symm
    rw [hm]
    generalize e3 K n (sh M) = E3; generalize e2 K n (sh M) = E2; generalize M 0 0 = a
    generalize sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n) = Y
    lib_ring

theorem e2_tp : ∀ (n : Nat) (M : Nat → Nat → R), e2 K n (tp M) = e2 K n M
  | 0, _ => rfl
  | n + 1, M => by
    show K.add (K.add (e2 K n (tp (sh M))) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M (t + 1) 0) (M 0 (t + 1))) (rng n)))
      = K.add (K.add (e2 K n (sh M)) (K.mul (M 0 0) (trace (toSemi K) n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (M (t + 1) 0)) (rng n)))
    rw [e2_tp n (sh M), sum_ext (toSemi K) (fun t => K.mul (M (t + 1) 0) (M 0 (t + 1))) _ (fun t => K.mul_comm _ _)]

theorem e3_tp : ∀ (n : Nat) (M : Nat → Nat → R), e3 K n (tp M) = e3 K n M
  | 0, _ => rfl
  | n + 1, M => by
    show K.add (K.add (e3 K n (tp (sh M))) (K.mul (M 0 0) (e2 K n (tp (sh M)))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M (t + 1) 0)
          (K.add (K.mul (M 0 (t + 1)) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (r + 1) (t + 1)) (M 0 (r + 1))) (rng n))))) (rng n)))
      = K.add (K.add (e3 K n (sh M)) (K.mul (M 0 0) (e2 K n (sh M))))
        (K.neg (sum (toSemi K) (fun t => K.mul (M 0 (t + 1))
          (K.add (K.mul (M (t + 1) 0) (trace (toSemi K) n (sh M)))
            (K.neg (sum (toSemi K) (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (rng n))))) (rng n)))
    rw [e3_tp n (sh M), e2_tp K n (sh M)]
    -- rewrite the outer sum as (Σ b c)·T − double sum
    have split : ∀ (u v : Nat → R) (w : Nat → Nat → R),
        sum (toSemi K) (fun t => K.mul (u t) (K.add (K.mul (v t) (trace (toSemi K) n (sh M))) (K.neg (sum (toSemi K) (fun r => w t r) (rng n))))) (rng n)
          = K.add (K.mul (trace (toSemi K) n (sh M)) (sum (toSemi K) (fun t => K.mul (u t) (v t)) (rng n)))
              (K.neg (sum (toSemi K) (fun t => sum (toSemi K) (fun r => K.mul (u t) (w t r)) (rng n)) (rng n))) := by
      intro u v w
      refine Eq.trans (sum_ext (toSemi K) _ (fun t => K.add (K.mul (trace (toSemi K) n (sh M)) (K.mul (u t) (v t)))
          (K.neg (sum (toSemi K) (fun r => K.mul (u t) (w t r)) (rng n)))) (fun t => by
        rw [show sum (toSemi K) (fun r => K.mul (u t) (w t r)) (rng n) = K.mul (u t) (sum (toSemi K) (fun r => w t r) (rng n)) from (mul_sum (toSemi K) _ _ _).symm]
        generalize sum (toSemi K) (fun r => w t r) (rng n) = S; generalize trace (toSemi K) n (sh M) = T
        generalize u t = a; generalize v t = b; lib_ring) _) ?_
      refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
      rw [LibSum.sum_neg K]
      exact congr (congrArg K.add (mul_sum (toSemi K) _ _ _).symm) rfl
    rw [split (fun t => M (t + 1) 0) (fun t => M 0 (t + 1)) (fun t r => K.mul (M (r + 1) (t + 1)) (M 0 (r + 1))),
      split (fun t => M 0 (t + 1)) (fun t => M (t + 1) 0) (fun t r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)),
      sum_ext (toSemi K) (fun t => K.mul (M (t + 1) 0) (M 0 (t + 1))) _ (fun t => K.mul_comm _ _), sum_swap (toSemi K)]
    rw [sum_ext (toSemi K) _ _ (fun r => sum_ext (toSemi K) _ _ (fun t => by
      show K.mul (M (t + 1) 0) (K.mul (M (r + 1) (t + 1)) (M 0 (r + 1))) = K.mul (M 0 (r + 1)) (K.mul (M (r + 1) (t + 1)) (M (t + 1) 0))
      generalize M (t + 1) 0 = a; generalize M (r + 1) (t + 1) = b; generalize M 0 (r + 1) = c; lib_ring) _)]

end LibScaleTp

#print axioms LibScaleTp.e2_sc
#print axioms LibScaleTp.e3_sc
#print axioms LibScaleTp.e2_tp
#print axioms LibScaleTp.e3_tp

#print axioms LibScaleTp.tr_sc
#print axioms LibScaleTp.sum_sc2
