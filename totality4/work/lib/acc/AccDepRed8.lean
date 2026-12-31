/-
  lib/acc/AccDepRed8.lean — T46 shared library, P vs NP cell 5' (round 1555, Q2d step 5c, part 2). Node count of the
  formulas of form_of_comp. NW ps counts the nodes of a weighted list (one extra per entry). The weight-mod-M copies,
  the zero tests and a class test stay within cB M (NW ps) = M n + n + M + 5 nodes (nd_clsT), one circuit layer with
  fan-in R maps a node bound B on its inputs to step M R B = M (2 (cB M (R B) + 1)) (nw_formsUp), and the output
  formula of a circuit has at most NB M L 2 + 2 nodes (nd_outF), hence size and fan-in at most that (sz_outF, fan_outF).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed7
namespace LibAccDepRed8
set_option autoImplicit false
open Found.Pnp815 (AF AFL szA)
open LibAccDepGen (Lay)
open LibAccNechCount (ndA ndL)
open LibAccToLCShape (fanA)
open LibMod (md md_lt)
open LibAccDepRed1 (tt rep resT)
open LibAccDepRed2 (repL zL zsel clsT)
open LibAccDepRed3 (scl catR clsK)
open LibAccDepRed4 (formsUp V0 outF)

def NW : List (Nat × AF) → Nat
  | [] => 0
  | (_, f) :: ps => ndA f + 1 + NW ps

theorem nd_rep (f : AF) (l : AFL) : ∀ c, ndL (rep c f l) ≤ c * ndA f + ndL l
  | 0 => by show ndL l ≤ 0 * ndA f + ndL l; rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_refl _
  | c + 1 => by
    show ndA f + ndL (rep c f l) ≤ (c + 1) * ndA f + ndL l
    have e : (c + 1) * ndA f + ndL l = ndA f + (c * ndA f + ndL l) := by lib_nat
    rw [e]
    exact Nat.add_le_add_left (nd_rep f l c) _

theorem nd_repL (M : Nat) (hM : 0 < M) : ∀ ps : List (Nat × AF), ndL (repL M ps) ≤ M * NW ps
  | [] => Nat.zero_le _
  | (c, f) :: ps => by
    show ndL (rep (md M c) f (repL M ps)) ≤ M * (ndA f + 1 + NW ps)
    have h1 := nd_rep f (repL M ps) (md M c)
    have h2 : md M c * ndA f ≤ M * ndA f := Nat.mul_le_mul_right _ (Nat.le_of_lt (md_lt hM c))
    have h3 := nd_repL M hM ps
    have e : M * (ndA f + 1 + NW ps) = M * ndA f + M * NW ps + M := by lib_nat
    rw [e]
    exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add h2 h3) (Nat.le_add_right _ _))

theorem nd_zL : ∀ ps : List (Nat × AF), ndL (zL ps) ≤ NW ps
  | [] => Nat.le_refl 0
  | (0, f) :: ps => Nat.le_trans (nd_zL ps) (Nat.le_add_left _ _)
  | (_ + 1, f) :: ps => by
    show ndA f + 1 + ndL (zL ps) ≤ ndA f + 1 + NW ps
    exact Nat.add_le_add_left (nd_zL ps) _

theorem nd_tt : ndA tt = 1 := rfl

theorem nd_zsel (ps : List (Nat × AF)) (b : Bool) : ndA (zsel ps b) ≤ NW ps + 2 := by
  cases b
  · show ndL (zL ps) + 1 + 1 ≤ NW ps + 2
    exact Nat.add_le_add_right (Nat.add_le_add_right (nd_zL ps) 1) 1
  · show ndL (zL ps) + 1 ≤ NW ps + 2
    exact Nat.le_trans (Nat.add_le_add_right (nd_zL ps) 1) (Nat.le_succ _)

def cB (M n : Nat) : Nat := M * n + n + M + 5

/-- **nd_clsT**: a class test has at most M n + n + M + 5 nodes, n = NW ps. -/
theorem nd_clsT (M r : Nat) (hM : 0 < M) (b : Bool) (ps : List (Nat × AF)) : ndA (clsT M r b ps) ≤ cB M (NW ps) := by
  show ndA (resT M r (repL M ps)) + (ndA (zsel ps b) + 0) + 1 ≤ cB M (NW ps)
  show ndL (rep (M - r) tt (repL M ps)) + 1 + 1 + (ndA (zsel ps b) + 0) + 1 ≤ cB M (NW ps)
  have h1 := nd_rep tt (repL M ps) (M - r)
  rw [nd_tt, Nat.mul_one] at h1
  have h2 : ndL (rep (M - r) tt (repL M ps)) ≤ M + M * NW ps :=
    Nat.le_trans h1 (Nat.add_le_add (Nat.sub_le M r) (nd_repL M hM ps))
  have h3 := nd_zsel ps b
  have e : cB M (NW ps) = (M + M * NW ps) + 1 + 1 + ((NW ps + 2) + 0) + 1 := by unfold cB; lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h2 1) 1)
    (Nat.add_le_add_right h3 0)) 1

theorem nw_app : ∀ ps qs : List (Nat × AF), NW (ps ++ qs) = NW ps + NW qs
  | [], qs => (Nat.zero_add _).symm
  | (_, f) :: ps, qs => by
    show ndA f + 1 + NW (ps ++ qs) = ndA f + 1 + NW ps + NW qs
    rw [nw_app ps qs]
    lib_nat

theorem nw_scl (c : Nat) : ∀ ps : List (Nat × AF), NW (scl c ps) = NW ps
  | [] => rfl
  | (_, f) :: ps => by
    show ndA f + 1 + NW (scl c ps) = ndA f + 1 + NW ps
    rw [nw_scl c ps]

theorem nw_catR (W : Nat → Nat) (V : Nat → List (Nat × AF)) (B : Nat) (hV : ∀ t, NW (V t) ≤ B) :
    ∀ R, NW (catR W V R) ≤ R * B
  | 0 => by show 0 ≤ 0 * B; exact Nat.zero_le _
  | t + 1 => by
    show NW (catR W V t ++ scl (W t) (V t)) ≤ (t + 1) * B
    rw [nw_app, nw_scl, Nat.succ_mul]
    exact Nat.add_le_add (nw_catR W V B hV t) (hV t)

theorem nw_clsK (M : Nat) (hM : 0 < M) (ps : List (Nat × AF)) (g : Nat → Bool → Nat) :
    ∀ k, NW (clsK M ps g k) ≤ k * (2 * (cB M (NW ps) + 1))
  | 0 => by show 0 ≤ 0 * _; exact Nat.zero_le _
  | r + 1 => by
    show NW (clsK M ps g r ++ [(g r true, clsT M r true ps), (g r false, clsT M r false ps)]) ≤ _
    rw [nw_app, Nat.succ_mul]
    show _ ≤ _ + 2 * (cB M (NW ps) + 1)
    have h1 := nd_clsT M r hM true ps
    have h2 := nd_clsT M r hM false ps
    have e : NW [(g r true, clsT M r true ps), (g r false, clsT M r false ps)]
        = (ndA (clsT M r true ps) + 1) + (ndA (clsT M r false ps) + 1) := by
      show ndA (clsT M r true ps) + 1 + (ndA (clsT M r false ps) + 1 + 0) = _
      rfl
    rw [e]
    have e2 : r * (2 * (cB M (NW ps) + 1)) + 2 * (cB M (NW ps) + 1)
        = r * (2 * (cB M (NW ps) + 1)) + ((cB M (NW ps) + 1) + (cB M (NW ps) + 1)) := by lib_nat
    rw [e2]
    exact Nat.add_le_add (nw_clsK M hM ps g r) (Nat.add_le_add (Nat.add_le_add_right h1 1) (Nat.add_le_add_right h2 1))

theorem cB_mono (M a b : Nat) (h : a ≤ b) : cB M a ≤ cB M b := by
  unfold cB
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left M h) h) M) 5

def step (M R B : Nat) : Nat := M * (2 * (cB M (R * B) + 1))

def NB (M : Nat) : List (Lay × Nat) → Nat → Nat
  | [], B => B
  | ((R, _, _), _) :: L, B => NB M L (step M R B)

/-- **nw_formsUp**: node bounds through the layers. -/
theorem nw_formsUp (M : Nat) (hM : 0 < M) : ∀ (L : List (Lay × Nat)) (B : Nat) (V : Nat → List (Nat × AF)),
    (∀ t, NW (V t) ≤ B) → ∀ i, NW (formsUp M L V i) ≤ NB M L B
  | [], _, _, hV, i => hV i
  | ((R, w, _), _) :: L, B, V, hV, i =>
    nw_formsUp M hM L (step M R B) _ (fun j => Nat.le_trans (nw_clsK M hM _ _ M)
      (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (cB_mono M _ _ (nw_catR (w j) V B hV R)) 1)))) i

theorem nw_V0 (t : Nat) : NW (V0 t) ≤ 2 := Nat.le_refl 2

/-- **nd_outF**: the output formula has at most NB M L 2 + 2 nodes. -/
theorem nd_outF (M : Nat) (hM : 0 < M) (L : List (Lay × Nat)) (o : Nat) : ndA (outF M L o) ≤ NB M L 2 + 2 := by
  show ndL (zL (formsUp M L V0 o)) + 1 + 1 ≤ NB M L 2 + 2
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.le_trans (nd_zL _) (nw_formsUp M hM L 2 V0 nw_V0 o)) 1) 1

theorem sz_outF (M : Nat) (hM : 0 < M) (L : List (Lay × Nat)) (o : Nat) : szA (outF M L o) ≤ NB M L 2 + 2 :=
  Nat.le_trans (LibAccDepRed7.sz_le _) (nd_outF M hM L o)

theorem fan_outF (M : Nat) (hM : 0 < M) (L : List (Lay × Nat)) (o : Nat) : fanA (outF M L o) ≤ NB M L 2 + 2 :=
  Nat.le_trans (LibAccDepRed7.fan_le _) (nd_outF M hM L o)

end LibAccDepRed8

#print axioms LibAccDepRed8.nd_rep
#print axioms LibAccDepRed8.nd_repL
#print axioms LibAccDepRed8.nd_zL
#print axioms LibAccDepRed8.nd_tt
#print axioms LibAccDepRed8.nd_zsel
#print axioms LibAccDepRed8.nd_clsT
#print axioms LibAccDepRed8.nw_app
#print axioms LibAccDepRed8.nw_scl
#print axioms LibAccDepRed8.nw_catR
#print axioms LibAccDepRed8.nw_clsK
#print axioms LibAccDepRed8.cB_mono
#print axioms LibAccDepRed8.nw_formsUp
#print axioms LibAccDepRed8.nw_V0
#print axioms LibAccDepRed8.nd_outF
#print axioms LibAccDepRed8.sz_outF
#print axioms LibAccDepRed8.fan_outF
