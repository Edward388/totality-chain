/-
  lib/TMOps.lean — T46 shared library, cycle 94: remaining Taylor model operations (scalar multiple, negation, subtraction, powers).

    rep_const        the constant c is ([c], 0)
    rep_id           s is ([0, 1], 0)
    rep_scale        c·f ≈ (c·p, |c|·r)
    rep_neg, rep_sub
    powM f p r n     polynomial and remainder of the power model (rep_mul n times)
    rep_pow          f ≈ (p, r) ⇒ f^n ≈ powM
  (basic operations for agent3 plan (3) "Wilson start as Taylor models of cS(t) (exact polynomial in t)" and the product/power chains.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TMBound

namespace LibTMO
open DetChain LibRing LibCS LibGron LibCauchy LibPoly LibTM

variable {R : Type} (K : CRing R) (P : Pos K) (htot : ∀ x, P.nn x ∨ P.nn (K.neg x)) (Ab : Abs K P)

theorem rep_const (c w : R) : Rep K P (fun _ => c) [c] K.zero w := fun s _ => by
  show Close K P K.zero c (K.add c (K.mul s K.zero))
  rw [show K.add c (K.mul s K.zero) = c by lib_ring]; exact close_refl K P P.nn_zero c

theorem rep_id (w : R) : Rep K P (fun s => s) [K.zero, K.one] K.zero w := fun s _ => by
  show Close K P K.zero s (K.add K.zero (K.mul s (K.add K.one (K.mul s K.zero))))
  rw [show K.add K.zero (K.mul s (K.add K.one (K.mul s K.zero))) = s by lib_ring]; exact close_refl K P P.nn_zero s

include htot in
theorem rep_scale {f : R → R} {p : List R} {r w : R} (c : R) (hr : P.nn r) (hf : Rep K P f p r w) :
    Rep K P (fun s => K.mul c (f s)) (mulC K c p) (K.mul (Ab.ab c) r) w := by
  intro s hs
  rw [ev_mulC]
  apply close_of_sub K P
  rw [show sub K (K.mul c (f s)) (K.mul c (ev K p s)) = K.mul c (sub K (f s) (ev K p s)) by lib_ring]
  exact close_mul_tot K P htot (Ab.close_ab c) (close_sub K P (hf s hs)) hr

theorem rep_neg {f : R → R} {p : List R} {r w : R} (hf : Rep K P f p r w) :
    Rep K P (fun s => K.neg (f s)) (mulC K (K.neg K.one) p) r w := by
  intro s hs
  rw [ev_mulC, show K.mul (K.neg K.one) (ev K p s) = K.neg (ev K p s) by lib_ring]
  exact close_neg K P (hf s hs)

theorem rep_sub {f g : R → R} {p q : List R} {r r' w : R} (hf : Rep K P f p r w) (hg : Rep K P g q r' w) :
    Rep K P (fun s => K.add (f s) (K.neg (g s))) (addP K p (mulC K (K.neg K.one) q)) (K.add r r') w :=
  rep_add K P hf (rep_neg K P hg)

/-- Power model: (polynomial, remainder). -/
def powM (p : List R) (r w : R) : Nat → List R × R
  | 0 => ([K.one], K.zero)
  | n + 1 =>
    let q := (powM p r w n).1
    let r' := (powM p r w n).2
    (mulP K q p, K.add (K.add (K.mul r' (nb K P Ab p w)) (K.mul r' r)) (K.mul (nb K P Ab q w) r))

theorem powM_nn {p : List R} {r w : R} (hw : P.nn w) (hr : P.nn r) : ∀ n, P.nn (powM K P Ab p r w n).2
  | 0 => P.nn_zero
  | n + 1 => by
    show P.nn (K.add (K.add (K.mul (powM K P Ab p r w n).2 (nb K P Ab p w)) (K.mul (powM K P Ab p r w n).2 r))
      (K.mul (nb K P Ab (powM K P Ab p r w n).1 w) r))
    have h := powM_nn (p := p) hw hr n
    exact P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ h (nb_nn K P Ab hw p)) (P.nn_mul _ _ h hr))
      (P.nn_mul _ _ (nb_nn K P Ab hw _) hr)

include htot in
/-- **Powers.** -/
theorem rep_pow {f : R → R} {p : List R} {r w : R} (hw : P.nn w) (hr : P.nn r) (hf : Rep K P f p r w) :
    ∀ n, Rep K P (fun s => LibRing.pw K (f s) n) (powM K P Ab p r w n).1 (powM K P Ab p r w n).2 w
  | 0 => by
    have := rep_const K P K.one w
    exact this
  | n + 1 => by
    have ih := rep_pow hw hr hf n
    exact rep_mul K P htot Ab hw hr ih hf

end LibTMO

#print axioms LibTMO.rep_scale
#print axioms LibTMO.rep_sub
#print axioms LibTMO.rep_pow
