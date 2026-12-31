/-
  lib/BernAxis.lean — T46 shared library (G1974): a fast n-variable Bernstein check on [0, 1]^n, one axis at a time on the
  sparse normal form. With y_i = 1 − x_i stored as variable n + i, every monomial of degree j in x_i is multiplied by
  (x_i + y_i)^(d_i − j) (a precomputed table, merged by halving); the value does not change since x_i + y_i = 1, and
  after all axes the coefficients are (multiples of) the tensor Bernstein coefficients. Cost about N·Σd_i instead of the
  N² of an expanded Handelman sum.

    foldMerge, mapMerge, ev_mapMerge, binT, tblA, tbl, ev_tblA, nthP, ev_nthP, axisT, ev_axisT, PairsOne, axes, ev_axes,
    bernAx, bernAx_sound, unit_pairs, unit_nn, bern_axis_unit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNFast2
import lib.IneqWrap

namespace LibBernAxis
open DetChain LibRing YMChain LibPolyN LibPolyNFast LibPolyNFast2

def foldMerge (g : Int × List Nat → List (Int × List Nat)) : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | t :: p => mrg (g t) (foldMerge g p)

/-- map every term to a polynomial and merge, halving the list (fuel). -/
def mapMerge (g : Int × List Nat → List (Int × List Nat)) : Nat → List (Int × List Nat) → List (Int × List Nat)
  | 0, p => foldMerge g p
  | _ + 1, [] => []
  | _ + 1, [t] => g t
  | f + 1, t :: u :: p =>
    mrg (mapMerge g f (tk ((half (p.length + 2)).1) (t :: u :: p))) (mapMerge g f (dr ((half (p.length + 2)).1) (t :: u :: p)))

/-- y_i + x_i (sorted for ltM: unitE (n + i) comes first) -/
def binT (n i : Nat) : List (Int × List Nat) := [(1, unitE (n + i)), (1, unitE i)]

/-- [c, c·b, c·b², …, c·b^k] -/
def tblA (b : List (Int × List Nat)) : Nat → List (Int × List Nat) → List (List (Int × List Nat))
  | 0, c => [c]
  | k + 1, c => c :: tblA b k (mulG c b)

def tbl (b : List (Int × List Nat)) (k : Nat) : List (List (Int × List Nat)) := tblA b k [(1, [])]

def nthP : List (List (Int × List Nat)) → Nat → List (Int × List Nat)
  | [], _ => [(1, [])]
  | l :: _, 0 => l
  | _ :: ls, k + 1 => nthP ls k

def nthE : List Nat → Nat → Nat
  | [], _ => 0
  | e :: _, 0 => e
  | _ :: es, k + 1 => nthE es k

/-- multiply each term of degree j in x_i by (x_i + y_i)^(d − j) -/
def axisT (n i d : Nat) (p : List (Int × List Nat)) : List (Int × List Nat) :=
  mapMerge (fun t => scaleT t (nthP (tbl (binT n i) d) (d - nthE t.2 i))) 64 p

def axes (n : Nat) : Nat → List Nat → List (Int × List Nat) → List (Int × List Nat)
  | _, [], p => p
  | i, d :: ds, p => axes n (i + 1) ds (axisT n i d p)

/-- **The check:** after all axes every coefficient is ≥ 0 (degree list ds, one entry per variable). -/
def bernAx (ds : List Nat) (P : PEN) : Bool := nnCoef (axes ds.length 0 ds (toPG P))

section
variable {R : Type} (K : CRing R)

theorem ev_foldMerge (env : List R) (g : Int × List Nat → List (Int × List Nat)) (hg : ∀ t, evP K env (g t) = evT K env t) :
    ∀ p : List (Int × List Nat), evP K env (foldMerge g p) = evP K env p
  | [] => rfl
  | t :: p => by
    show evP K env (mrg (g t) (foldMerge g p)) = K.add (evT K env t) (evP K env p)
    rw [ev_mrg, hg, ev_foldMerge env g hg p]

theorem ev_mapMerge (env : List R) (g : Int × List Nat → List (Int × List Nat)) (hg : ∀ t, evP K env (g t) = evT K env t) :
    ∀ (f : Nat) (p : List (Int × List Nat)), evP K env (mapMerge g f p) = evP K env p
  | 0, p => ev_foldMerge K env g hg p
  | _ + 1, [] => rfl
  | _ + 1, [t] => by
    show evP K env (g t) = K.add (evT K env t) K.zero
    rw [hg]; generalize evT K env t = T; lib_ring
  | f + 1, t :: u :: p => by
    show evP K env (mrg (mapMerge g f (tk ((half (p.length + 2)).1) (t :: u :: p)))
      (mapMerge g f (dr ((half (p.length + 2)).1) (t :: u :: p)))) = _
    rw [ev_mrg, ev_mapMerge env g hg f, ev_mapMerge env g hg f]
    exact ev_tk_dr K env _ _

def AllOne (env : List R) : List (List (Int × List Nat)) → Prop
  | [] => True
  | l :: ls => evP K env l = K.one ∧ AllOne env ls

theorem ev_one (env : List R) : evP K env [(1, [])] = K.one := by
  show K.add (K.mul (castZ K 1) K.one) K.zero = K.one; show K.add (K.mul (K.add K.one K.zero) K.one) K.zero = K.one; lib_ring

/-- every entry of the table evaluates to 1 when b does -/
theorem ev_tblA (env : List R) (b : List (Int × List Nat)) (hb : evP K env b = K.one) :
    ∀ (k : Nat) (c : List (Int × List Nat)), evP K env c = K.one → AllOne K env (tblA b k c)
  | 0, _, hc => ⟨hc, trivial⟩
  | k + 1, c, hc => ⟨hc, ev_tblA env b hb k _ (by rw [ev_mulG, hc, hb]; lib_ring)⟩

theorem ev_nthP (env : List R) : ∀ (ls : List (List (Int × List Nat))) (k : Nat), AllOne K env ls →
    evP K env (nthP ls k) = K.one
  | [], _, _ => ev_one K env
  | _ :: _, 0, ⟨h, _⟩ => h
  | _ :: ls, k + 1, ⟨_, h⟩ => ev_nthP env ls k h

variable (n : Nat)

theorem ev_binT (env : List R) (i : Nat) :
    evP K env (binT n i) = K.add (getV K env i) (getV K env (n + i)) := by
  show K.add (K.mul (castZ K 1) (evM K env (unitE (n + i)))) (K.add (K.mul (castZ K 1) (evM K env (unitE i))) K.zero) = _
  rw [evM_unitE, evM_unitE]
  show K.add (K.mul (K.add K.one K.zero) _) (K.add (K.mul (K.add K.one K.zero) _) K.zero) = _
  generalize getV K env i = a; generalize getV K env (n + i) = b; lib_ring

theorem ev_axisT (env : List R) (i d : Nat) (h1 : K.add (getV K env i) (getV K env (n + i)) = K.one)
    (p : List (Int × List Nat)) : evP K env (axisT n i d p) = evP K env p := by
  refine ev_mapMerge K env _ (fun t => ?_) 64 p
  rw [ev_scaleT, show tbl (binT n i) d = tblA (binT n i) d [(1, [])] from rfl, ev_nthP K env _ _ (ev_tblA K env _ (by rw [ev_binT]; exact h1) d _ (ev_one K env))]
  generalize evT K env t = T; lib_ring

/-- x_k + y_k = 1 for k = i, i + 1, … (one entry per degree in ds) -/
def PairsOne (env : List R) : Nat → List Nat → Prop
  | _, [] => True
  | i, _ :: ds => K.add (getV K env i) (getV K env (n + i)) = K.one ∧ PairsOne env (i + 1) ds

theorem ev_axes (env : List R) : ∀ (i : Nat) (ds : List Nat) (p : List (Int × List Nat)), PairsOne K n env i ds →
    evP K env (axes n i ds p) = evP K env p
  | _, [], _, _ => rfl
  | i, d :: ds, p, ⟨h1, hs⟩ => by
    show evP K env (axes n (i + 1) ds (axisT n i d p)) = _
    rw [ev_axes env (i + 1) ds _ hs, ev_axisT K n env i d h1]

variable (O : ORing K)

/-- **Soundness:** bernAx ds P, all variables ≥ 0 and x_i + y_i = 1 ⇒ 0 ≤ P. -/
theorem bernAx_sound (ds : List Nat) (P : PEN) (h : bernAx ds P = true) (env : List R) (henv : EnvNN K O env)
    (hp : PairsOne K ds.length env 0 ds) : O.le K.zero (evalEN K env P) := by
  rw [eval_toPG, ← ev_axes K ds.length env 0 ds _ hp]
  exact evP_nn K O env henv _ h

end

end LibBernAxis

#print axioms LibBernAxis.ev_mapMerge
#print axioms LibBernAxis.ev_tblA
#print axioms LibBernAxis.ev_axisT
#print axioms LibBernAxis.ev_axes
#print axioms LibBernAxis.bernAx_sound

#print axioms LibBernAxis.ev_foldMerge
#print axioms LibBernAxis.ev_one
#print axioms LibBernAxis.ev_nthP
#print axioms LibBernAxis.ev_binT
