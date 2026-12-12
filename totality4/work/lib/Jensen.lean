/-
  lib/Jensen.lean — T46 shared library, cycle 46: finite weighted Jensen inequality (ordered field).

  YM_LOG: "Jensen / convexity of log Z in β — needs analysis". Assumes only two-point convexity, no derivatives.
  K a commutative ring, P the positive cone, F : LibOF.OF K P (inverses, total order), order le = LibGron.le.
    Convex f              ∀ x y t, 0 ≤ t ≤ 1 ⇒ f(t x + (1−t) y) ≤ t f(x) + (1−t) f(y)
    sW, sX, sF            Σ w, Σ w x, Σ w f(x) over a list of pairs [(w, x)]
    zero_weights          w ≥ 0 and Σ w = 0 ⇒ Σ w g(x) = 0 (for any g)
    jensen                w ≥ 0, W = Σ w ≠ 0 ⇒ f(Σ w x / W) ≤ Σ w f(x) / W
  Weight algebra by lib_lc.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.OField
import lib.LinComb

namespace LibJensen
open DetChain LibRing LibCS LibGron LibOF

variable {R : Type} (K : CRing R) (P : Pos K) (F : OF K P)

def Convex (f : R → R) : Prop :=
  ∀ x y t, P.nn t → P.nn (sub K K.one t) →
    le K P (f (K.add (K.mul t x) (K.mul (sub K K.one t) y))) (K.add (K.mul t (f x)) (K.mul (sub K K.one t) (f y)))

def sW : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add p.1 (sW l)

def sG (g : R → R) : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (K.mul p.1 (g p.2)) (sG g l)

include F in
/-- w ≥ 0, Σ w = 0 ⇒ Σ w g(x) = 0. -/
theorem zero_weights (g : R → R) : ∀ l : List (R × R), (∀ p, p ∈ l → P.nn p.1) → sW K l = K.zero → sG K g l = K.zero
  | [], _, _ => rfl
  | p :: l, hw, h0 => by
    have h0' : K.add p.1 (sW K l) = K.zero := h0
    have hl : ∀ q, q ∈ l → P.nn q.1 := fun q hq => hw q (.tail p hq)
    have hS : P.nn (sW K l) := by
      clear h0 h0' hw
      induction l with
      | nil => exact P.nn_zero
      | cons q l ih => exact P.nn_add _ _ (hl q (.head l)) (ih (fun r hr => hl r (.tail q hr)))
    have hp0 : p.1 = K.zero := F.antisymm _ (hw p (.head l)) (by
      rw [show K.neg p.1 = sW K l by lib_lc K [h0'] [K.neg K.one]]; exact hS)
    have hl0 : sW K l = K.zero := by rw [← h0', hp0]; lib_ring
    show K.add (K.mul p.1 (g p.2)) (sG K g l) = K.zero
    rw [hp0, zero_weights g l hl hl0]; lib_ring

include F in
/-- **Jensen.** (Decidable equality is needed to split on whether the total weight is 0: no classical logic.) -/
theorem jensen [DecidableEq R] (f : R → R) (hf : Convex K P f) : ∀ l : List (R × R), (∀ p, p ∈ l → P.nn p.1) →
    sW K l ≠ K.zero →
    le K P (f (K.mul (sG K id l) (F.inv (sW K l)))) (K.mul (sG K f l) (F.inv (sW K l)))
  | [], _, h => absurd rfl h
  | p :: l, hw, hW => by
    have hl : ∀ q, q ∈ l → P.nn q.1 := fun q hq => hw q (.tail p hq)
    have hS : P.nn (sW K l) := by
      clear hW hw
      induction l with
      | nil => exact P.nn_zero
      | cons q l ih => exact P.nn_add _ _ (hl q (.head l)) (ih (fun r hr => hl r (.tail q hr)))
    let W := sW K (p :: l)
    let Wi := F.inv W
    have hWi : K.mul W Wi = K.one := F.mul_inv W hW
    have h1 : K.mul (K.add p.1 (sW K l)) Wi = K.one := hWi
    have nnWi : P.nn Wi := nn_inv K P F W (P.nn_add _ _ (hw p (.head l)) hS) hW
    show le K P (f (K.mul (K.add (K.mul p.1 (id p.2)) (sG K id l)) Wi)) (K.mul (K.add (K.mul p.1 (f p.2)) (sG K f l)) Wi)
    by_cases hW' : sW K l = K.zero
    · -- the remaining weights are all 0
      have e0 := zero_weights K P F id l hl hW'
      have e1 := zero_weights K P F f l hl hW'
      rw [e0, e1]
      have h1' : K.mul (K.add p.1 K.zero) Wi = K.one := by rw [← hW']; exact h1
      have ex : K.mul (K.add (K.mul p.1 (id p.2)) K.zero) Wi = p.2 := by
        show K.mul (K.add (K.mul p.1 p.2) K.zero) Wi = p.2
        lib_lc K [h1'] [p.2]
      have ef : K.mul (K.add (K.mul p.1 (f p.2)) K.zero) Wi = f p.2 := by
        lib_lc K [h1'] [f p.2]
      rw [ex, ef]; exact le_refl K P _
    · let Vi := F.inv (sW K l)
      have h2 : K.mul (sW K l) Vi = K.one := F.mul_inv _ hW'
      let t := K.mul p.1 Wi
      let S := sG K id l
      let Sf := sG K f l
      have ih := jensen f hf l hl hW'
      -- factor: (w x + S) W⁻¹ = t x + (1 − t) (S V⁻¹)
      have earg : K.mul (K.add (K.mul p.1 (id p.2)) S) Wi
          = K.add (K.mul t p.2) (K.mul (sub K K.one t) (K.mul S Vi)) := by
        show K.mul (K.add (K.mul p.1 p.2) S) Wi = K.add (K.mul (K.mul p.1 Wi) p.2) (K.mul (sub K K.one (K.mul p.1 Wi)) (K.mul S Vi))
        lib_lc K [h1, h2] [K.mul S Vi, K.neg (K.mul S Wi)]
      have eval : K.add (K.mul t (f p.2)) (K.mul (sub K K.one t) (K.mul Sf Vi))
          = K.mul (K.add (K.mul p.1 (f p.2)) Sf) Wi := by
        show K.add (K.mul (K.mul p.1 Wi) (f p.2)) (K.mul (sub K K.one (K.mul p.1 Wi)) (K.mul Sf Vi))
          = K.mul (K.add (K.mul p.1 (f p.2)) Sf) Wi
        lib_lc K [h1, h2] [K.neg (K.mul Sf Vi), K.mul Sf Wi]
      have nnt : P.nn t := P.nn_mul _ _ (hw p (.head l)) nnWi
      have nn1t : P.nn (sub K K.one t) := by
        have : sub K K.one t = K.mul (sW K l) Wi := by
          show sub K K.one (K.mul p.1 Wi) = K.mul (sW K l) Wi
          lib_lc K [h1] [K.neg K.one]
        rw [this]; exact P.nn_mul _ _ hS nnWi
      rw [earg, ← eval]
      apply le_trans K P (hf p.2 (K.mul S Vi) t nnt nn1t)
      -- t f(x) + (1−t) f(S V⁻¹) ≤ t f(x) + (1−t) (Sf V⁻¹)
      have := le_mul_left K P nn1t ih
      unfold le at this ⊢
      have e : sub K (K.add (K.mul t (f p.2)) (K.mul (sub K K.one t) (K.mul Sf Vi)))
            (K.add (K.mul t (f p.2)) (K.mul (sub K K.one t) (f (K.mul S Vi))))
          = sub K (K.mul (sub K K.one t) (K.mul Sf Vi)) (K.mul (sub K K.one t) (f (K.mul S Vi))) := by lib_ring
      rw [e]; exact this

end LibJensen

#print axioms LibJensen.zero_weights
#print axioms LibJensen.jensen
