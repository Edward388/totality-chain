/-
  lib/BernNWrap.lean — T46 shared library (G1935–G1936): n-variable Bernstein certificates under the single hypothesis
  "0 ≤ x_i ≤ 1 for every i" — the generator list x_0 … x_{n−1}, 1 − x_0 … 1 − x_{n−1} (as produced by
  work/gen_cert.py bernstein_cert) is nonnegative there automatically.

    varGens, compGens, unitGens, unit_envNN, unit_gens      EnvUnit env ⇒ EnvNN env ∧ GensNNN env (unitGens n)   (G1936)
    bern_unit_n                                             scaledF D P (unitGens n) ts ⇒ 0 ≤ P on [0, 1]^n     (G1935)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ScaleCert
import lib.DegBound

namespace LibBernNWrap
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast LibScaleCert LibDegBound

def varGens (i : Nat) : Nat → List PEN
  | 0 => []
  | n + 1 => .v i :: varGens (i + 1) n

def compGens (i : Nat) : Nat → List PEN
  | 0 => []
  | n + 1 => .add (.c 1) (.neg (.v i)) :: compGens (i + 1) n

def unitGens (n : Nat) : List PEN := varGens 0 n ++ compGens 0 n

section
variable {R : Type} (K : CRing R) (O : ORing K)

theorem unit_envNN : ∀ env : List R, EnvUnit K O env → EnvNN K O env
  | [], _ => trivial
  | _ :: xs, ⟨⟨hx, _⟩, hxs⟩ => ⟨hx, unit_envNN xs hxs⟩

theorem getV_unit : ∀ (env : List R) (i : Nat), EnvUnit K O env →
    O.le K.zero (getV K env i) ∧ O.le (getV K env i) K.one
  | [], _, _ => ⟨O.le_refl _, LibLCHeat.zero_le_one K O⟩
  | _ :: _, 0, ⟨h, _⟩ => h
  | _ :: xs, i + 1, ⟨_, hxs⟩ => getV_unit xs i hxs

theorem gens_append (env : List R) : ∀ (a b : List PEN), GensNNN K O env a → GensNNN K O env b → GensNNN K O env (a ++ b)
  | [], _, _, hb => hb
  | _ :: as, b, ⟨h1, h2⟩, hb => ⟨h1, gens_append env as b h2 hb⟩

theorem var_gens (env : List R) (henv : EnvUnit K O env) : ∀ (n i : Nat), GensNNN K O env (varGens i n)
  | 0, _ => trivial
  | n + 1, i => ⟨(getV_unit K O env i henv).1, var_gens env henv n (i + 1)⟩

theorem comp_gens (env : List R) (henv : EnvUnit K O env) : ∀ (n i : Nat), GensNNN K O env (compGens i n)
  | 0, _ => trivial
  | n + 1, i => by
    refine ⟨?_, comp_gens env henv n (i + 1)⟩
    show O.le K.zero (K.add (castZ K 1) (K.neg (getV K env i)))
    have e := O.add_le_add _ _ _ _ (getV_unit K O env i henv).2 (O.le_refl (K.neg (getV K env i)))
    rw [show K.add (getV K env i) (K.neg (getV K env i)) = K.zero by generalize getV K env i = V; lib_ring,
      show K.one = castZ K 1 by show K.one = K.add K.one K.zero; lib_ring] at e
    exact e

/-- **G1936: on the unit cube all generators x_i, 1 − x_i are ≥ 0.** -/
theorem unit_gens (n : Nat) (env : List R) (henv : EnvUnit K O env) : GensNNN K O env (unitGens n) :=
  gens_append K O env _ _ (var_gens K O env henv n 0) (comp_gens K O env henv n 0)

/-- **G1935: Bernstein (scaled Handelman) certificate ⇒ 0 ≤ P on [0, 1]^n.** -/
theorem bern_unit_n (h10 : K.one ≠ K.zero) (n D : Nat) (P : PEN) (ts : List (Nat × List Nat))
    (h : scaledF D P (unitGens n) ts = true) (env : List R) (henv : EnvUnit K O env) : O.le K.zero (evalEN K env P) :=
  scaledF_sound K O h10 D P _ ts h env (unit_envNN K O env henv) (unit_gens K O n env henv)

end

end LibBernNWrap

#print axioms LibBernNWrap.unit_envNN
#print axioms LibBernNWrap.getV_unit
#print axioms LibBernNWrap.gens_append
#print axioms LibBernNWrap.var_gens
#print axioms LibBernNWrap.comp_gens
#print axioms LibBernNWrap.unit_gens
#print axioms LibBernNWrap.bern_unit_n
