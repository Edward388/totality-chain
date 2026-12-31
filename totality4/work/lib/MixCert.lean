/-
  lib/MixCert.lean — T46 shared library (G1955): certificates on mixed domains — the first nb variables in [0, 1], the
  rest ≥ 0. Generators x_0 … x_{m−1} and 1 − x_0 … 1 − x_{nb−1}; a scaled Handelman certificate on the shallow normal
  form (Bernstein in the box variables, monomials in the ray variables; work/gen_cert.py mixed_cert) gives P ≥ 0.

    EnvMix, mix_envNN, getV_nn, var_nn, comp_shift, comp_mix, mixGens, mix_gens, mix_sound, mix_demo
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ScaleCertG

namespace LibMixCert
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast2 LibDegBound LibBernNWrap LibScaleCertG

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- The first n entries lie in [0, 1], the rest are ≥ 0 (and there are at least n entries). -/
def EnvMix : Nat → List R → Prop
  | 0, env => EnvNN K O env
  | _ + 1, [] => False
  | n + 1, x :: xs => (O.le K.zero x ∧ O.le x K.one) ∧ EnvMix n xs

theorem mix_envNN : ∀ (n : Nat) (env : List R), EnvMix K O n env → EnvNN K O env
  | 0, _, h => h
  | _ + 1, [], h => nomatch h
  | n + 1, _ :: xs, ⟨⟨h0, _⟩, h⟩ => ⟨h0, mix_envNN n xs h⟩

theorem getV_nn : ∀ (env : List R) (i : Nat), EnvNN K O env → O.le K.zero (getV K env i)
  | [], _, _ => O.le_refl _
  | _ :: _, 0, ⟨h, _⟩ => h
  | _ :: xs, i + 1, ⟨_, h⟩ => getV_nn xs i h

theorem var_nn (env : List R) (henv : EnvNN K O env) : ∀ (m i : Nat), GensNNN K O env (varGens i m)
  | 0, _ => trivial
  | m + 1, i => ⟨getV_nn K O env i henv, var_nn env henv m (i + 1)⟩

theorem comp_shift (x : R) (xs : List R) : ∀ (n i : Nat), GensNNN K O xs (compGens i n) →
    GensNNN K O (x :: xs) (compGens (i + 1) n)
  | 0, _, _ => trivial
  | n + 1, i, ⟨h, hs⟩ => ⟨h, comp_shift x xs n (i + 1) hs⟩

theorem one_sub_nn (x : R) (h1 : O.le x K.one) : O.le K.zero (K.add (castZ K 1) (K.neg x)) := by
  have e := O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg x))
  rw [show K.add x (K.neg x) = K.zero by lib_ring,
    show K.one = castZ K 1 by show K.one = K.add K.one K.zero; lib_ring] at e
  exact e

theorem comp_mix : ∀ (n : Nat) (env : List R), EnvMix K O n env → GensNNN K O env (compGens 0 n)
  | 0, _, _ => trivial
  | _ + 1, [], h => nomatch h
  | n + 1, x :: xs, ⟨⟨_, h1⟩, h⟩ => ⟨one_sub_nn K O x h1, comp_shift K O x xs n 0 (comp_mix n xs h)⟩

def mixGens (m nb : Nat) : List PEN := varGens 0 m ++ compGens 0 nb

theorem mix_gens (m nb : Nat) (env : List R) (henv : EnvMix K O nb env) : GensNNN K O env (mixGens m nb) :=
  gens_append K O env _ _ (var_nn K O env (mix_envNN K O nb env henv) m 0) (comp_mix K O nb env henv)

/-- **Mixed-domain certificate:** first nb variables in [0, 1], the others ≥ 0. -/
theorem mix_sound (h10 : K.one ≠ K.zero) (m nb D : Nat) (P : PEN) (ts : List (Nat × List Nat))
    (h : scaledG D P (mixGens m nb) ts = true) (env : List R) (henv : EnvMix K O nb env) : O.le K.zero (evalEN K env P) :=
  scaledG_sound K O h10 D P _ ts h env (mix_envNN K O nb env henv) (mix_gens K O m nb env henv)

end

/-- P = 2x0² − 2x0 + 1 − 2x0y + y + 2x0²y = ((1 − x0)² + x0²)(1 + y): Bernstein coefficients 1, 0, 1 in x0 for both
    y-monomials. -/
def Pm : PEN := .add (.add (.add (.add (.add (.mul (.c 2) (.pow (.v 0) 2)) (.mul (.c (-2)) (.v 0))) (.c 1))
  (.mul (.c (-2)) (.mul (.v 0) (.v 1)))) (.v 1)) (.mul (.c 2) (.mul (.pow (.v 0) 2) (.v 1)))

/-- 2P = 2(1 − x0)² + 2x0² + 2y(1 − x0)² + 2y·x0²; generators [x0, y, 1 − x0]. -/
theorem pm_ok : scaledG 1 Pm (mixGens 2 1) [(2, [0, 0, 2]), (2, [2, 0, 0]), (2, [0, 1, 2]), (2, [2, 1, 0])] = true := by
  decide +kernel

/-- **Example: 0 ≤ 2x0² − 2x0 + 1 − 2x0y + y + 2x0²y for x0 ∈ [0, 1], y ≥ 0.** -/
theorem mix_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x0 y : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (hy : O.le K.zero y) : O.le K.zero (evalEN K [x0, y] Pm) :=
  mix_sound K O h10 2 1 1 Pm _ pm_ok [x0, y] ⟨⟨h0, h0'⟩, hy, trivial⟩

end LibMixCert

#print axioms LibMixCert.mix_envNN
#print axioms LibMixCert.getV_nn
#print axioms LibMixCert.comp_mix
#print axioms LibMixCert.mix_gens
#print axioms LibMixCert.mix_sound
#print axioms LibMixCert.mix_demo

#print axioms LibMixCert.var_nn
#print axioms LibMixCert.comp_shift
#print axioms LibMixCert.one_sub_nn
#print axioms LibMixCert.pm_ok
