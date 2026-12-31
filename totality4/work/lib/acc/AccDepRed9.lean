/-
  lib/acc/AccDepRed9.lean — T46 shared library, P vs NP cell 5' (round 1557, Q2d step 5d). Node counts by wires.
  NZ ps counts the nodes of the entries of a weighted list with nonzero weight; zero-weight entries add no node to the
  copies repL or the zero tests zL, so a class test has at most cB M (NZ ps) nodes (nz_clsT). A gate reading a layer
  through w i reads at most (its nonzero weights) times B nodes (nz_catR), and its nonzero weights are at most the
  wires wl K of the layer (row_le_wl). So through a circuit with wC L at most W every output formula of form_of_comp
  has at most NBW M W (len L) 2 + 2 nodes (nd_outFW), where NBW iterates B to M (2 (cB M (W B) + 1)).
  Reuses win (AccB3Main), cB, cB_mono, nd_rep (AccDepRed8). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRedS
namespace LibAccDepRed9
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open LibAccDepGen (Lay)
open LibAccDep2Sep (gsum)
open LibAccNechCount (ndA ndL)
open LibMod (md md_lt)
open LibAccW5Split (len wC)
open LibAccW5Par (okC lastK nz wl)
open LibAccDepRed1 (tt rep resT)
open LibAccDepRed2 (repL zL zsel clsT)
open LibAccDepRed3 (scl catR clsK)
open LibAccDepRed4 (formsUp V0 outF)
open LibAccDepRed8 (cB cB_mono nd_rep nd_tt)

def NZ : List (Nat × AF) → Nat
  | [] => 0
  | (c, f) :: ps => cond (Nat.beq c 0) (NZ ps) (ndA f + 1 + NZ ps)

theorem nz_repL (M : Nat) (hM : 0 < M) : ∀ ps : List (Nat × AF), ndL (repL M ps) ≤ M * NZ ps
  | [] => Nat.zero_le _
  | (0, f) :: ps => by
    show ndL (rep (md M 0) f (repL M ps)) ≤ M * NZ ps
    rw [LibMod.md_of_lt (n := M) hM]
    exact nz_repL M hM ps
    exact hM
  | (c + 1, f) :: ps => by
    show ndL (rep (md M (c + 1)) f (repL M ps)) ≤ M * (ndA f + 1 + NZ ps)
    have h1 := nd_rep f (repL M ps) (md M (c + 1))
    have h2 : md M (c + 1) * ndA f ≤ M * ndA f := Nat.mul_le_mul_right _ (Nat.le_of_lt (md_lt hM _))
    have h3 := nz_repL M hM ps
    have e : M * (ndA f + 1 + NZ ps) = M * ndA f + M * NZ ps + M := by lib_nat
    rw [e]
    exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add h2 h3) (Nat.le_add_right _ _))

theorem nz_zL : ∀ ps : List (Nat × AF), ndL (zL ps) ≤ NZ ps
  | [] => Nat.le_refl 0
  | (0, _) :: ps => nz_zL ps
  | (_ + 1, f) :: ps => by
    show ndA f + 1 + ndL (zL ps) ≤ ndA f + 1 + NZ ps
    exact Nat.add_le_add_left (nz_zL ps) _

theorem nz_zsel (ps : List (Nat × AF)) (b : Bool) : ndA (zsel ps b) ≤ NZ ps + 2 := by
  cases b
  · show ndL (zL ps) + 1 + 1 ≤ NZ ps + 2
    exact Nat.add_le_add_right (Nat.add_le_add_right (nz_zL ps) 1) 1
  · show ndL (zL ps) + 1 ≤ NZ ps + 2
    exact Nat.le_trans (Nat.add_le_add_right (nz_zL ps) 1) (Nat.le_succ _)

theorem nz_clsT (M r : Nat) (hM : 0 < M) (b : Bool) (ps : List (Nat × AF)) : ndA (clsT M r b ps) ≤ cB M (NZ ps) := by
  show ndL (rep (M - r) tt (repL M ps)) + 1 + 1 + (ndA (zsel ps b) + 0) + 1 ≤ cB M (NZ ps)
  have h1 := nd_rep tt (repL M ps) (M - r)
  rw [nd_tt, Nat.mul_one] at h1
  have h2 : ndL (rep (M - r) tt (repL M ps)) ≤ M + M * NZ ps :=
    Nat.le_trans h1 (Nat.add_le_add (Nat.sub_le M r) (nz_repL M hM ps))
  have h3 := nz_zsel ps b
  have e : cB M (NZ ps) = (M + M * NZ ps) + 1 + 1 + ((NZ ps + 2) + 0) + 1 := by unfold cB; lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h2 1) 1)
    (Nat.add_le_add_right h3 0)) 1

theorem nz_app : ∀ ps qs : List (Nat × AF), NZ (ps ++ qs) = NZ ps + NZ qs
  | [], qs => (Nat.zero_add _).symm
  | (c, f) :: ps, qs => by
    show cond (Nat.beq c 0) (NZ (ps ++ qs)) (ndA f + 1 + NZ (ps ++ qs))
      = cond (Nat.beq c 0) (NZ ps) (ndA f + 1 + NZ ps) + NZ qs
    rw [nz_app ps qs]
    cases Nat.beq c 0
    · show ndA f + 1 + (NZ ps + NZ qs) = ndA f + 1 + NZ ps + NZ qs
      lib_nat
    · rfl

theorem nz_scl0 : ∀ ps : List (Nat × AF), NZ (scl 0 ps) = 0
  | [] => rfl
  | (a, f) :: ps => by
    show cond (Nat.beq (0 * a) 0) (NZ (scl 0 ps)) (ndA f + 1 + NZ (scl 0 ps)) = 0
    rw [Nat.zero_mul, nz_scl0 ps]
    rfl

theorem nz_sclS (c : Nat) : ∀ ps : List (Nat × AF), NZ (scl (c + 1) ps) = NZ ps
  | [] => rfl
  | (0, f) :: ps => by
    show cond (Nat.beq ((c + 1) * 0) 0) (NZ (scl (c + 1) ps)) (ndA f + 1 + NZ (scl (c + 1) ps))
      = cond (Nat.beq 0 0) (NZ ps) (ndA f + 1 + NZ ps)
    rw [Nat.mul_zero, nz_sclS c ps]
  | (a + 1, f) :: ps => by
    show cond (Nat.beq ((c + 1) * a + (c + 1)) 0) (NZ (scl (c + 1) ps)) (ndA f + 1 + NZ (scl (c + 1) ps))
      = cond (Nat.beq (a + 1) 0) (NZ ps) (ndA f + 1 + NZ ps)
    rw [nz_sclS c ps]
    rfl

theorem nz_scl (c : Nat) (ps : List (Nat × AF)) : NZ (scl c ps) ≤ nz c * NZ ps := by
  cases c with
  | zero => rw [nz_scl0]; exact Nat.zero_le _
  | succ c => rw [nz_sclS]; show NZ ps ≤ 1 * NZ ps; rw [Nat.one_mul]; exact Nat.le_refl _

theorem nz_catR (W : Nat → Nat) (V : Nat → List (Nat × AF)) (B : Nat) :
    ∀ R, (∀ t, t < R → NZ (V t) ≤ B) → NZ (catR W V R) ≤ gsum (fun t => nz (W t)) R * B
  | 0, _ => Nat.zero_le _
  | t + 1, hV => by
    show NZ (catR W V t ++ scl (W t) (V t)) ≤ (gsum (fun t => nz (W t)) t + nz (W t)) * B
    rw [nz_app]
    have e : (gsum (fun t => nz (W t)) t + nz (W t)) * B = gsum (fun t => nz (W t)) t * B + nz (W t) * B := by lib_nat
    rw [e]
    exact Nat.add_le_add (nz_catR W V B t (fun s hs => hV s (Nat.lt_succ_of_lt hs)))
      (Nat.le_trans (nz_scl (W t) (V t)) (Nat.mul_le_mul_left _ (hV t (Nat.lt_succ_self t))))

theorem nz_clsK (M : Nat) (hM : 0 < M) (ps : List (Nat × AF)) (g : Nat → Bool → Nat) :
    ∀ k, NZ (clsK M ps g k) ≤ k * (2 * (cB M (NZ ps) + 1))
  | 0 => Nat.zero_le _
  | r + 1 => by
    show NZ (clsK M ps g r ++ [(g r true, clsT M r true ps), (g r false, clsT M r false ps)]) ≤ _
    rw [nz_app, Nat.succ_mul]
    have h1 := nz_clsT M r hM true ps
    have h2 := nz_clsT M r hM false ps
    have hT : ∀ (c : Nat) (f : AF) (qs : List (Nat × AF)), NZ ((c, f) :: qs) ≤ ndA f + 1 + NZ qs := by
      intro c f qs
      show cond (Nat.beq c 0) (NZ qs) (ndA f + 1 + NZ qs) ≤ _
      cases Nat.beq c 0
      · exact Nat.le_refl _
      · exact Nat.le_add_left _ _
    have hP : NZ [(g r true, clsT M r true ps), (g r false, clsT M r false ps)]
        ≤ (cB M (NZ ps) + 1) + (cB M (NZ ps) + 1) :=
      Nat.le_trans (hT _ _ _) (Nat.add_le_add (Nat.add_le_add_right h1 1)
        (Nat.le_trans (hT _ _ _) (Nat.add_le_add_right h2 1)))
    have e2 : r * (2 * (cB M (NZ ps) + 1)) + 2 * (cB M (NZ ps) + 1)
        = r * (2 * (cB M (NZ ps) + 1)) + ((cB M (NZ ps) + 1) + (cB M (NZ ps) + 1)) := by lib_nat
    rw [e2]
    exact Nat.add_le_add (nz_clsK M hM ps g r) hP

/-- the nonzero weights of gate i < K are at most the wires of the layer. -/
theorem row_le_wl (K R : Nat) (w h : Nat → Nat → Nat) (i : Nat) (hi : i < K) :
    gsum (fun t => nz (w i t)) R ≤ wl K (R, w, h) := by
  have e := LibAccB3Main.win (fun i => gsum (fun t => nz (w i t)) R) i 1 K hi
  exact Nat.le_trans (by show gsum (fun t => nz (w i t)) R ≤ 0 + gsum (fun t => nz (w (i + 0) t)) R; rw [Nat.zero_add]; exact Nat.le_refl _) e

def stepW (M W B : Nat) : Nat := M * (2 * (cB M (W * B) + 1))

def NBW (M W : Nat) : Nat → Nat → Nat
  | 0, B => B
  | k + 1, B => NBW M W k (stepW M W B)

/-- **nz_formsUp**: node bounds through the layers, by wires. -/
theorem nz_formsUp (M : Nat) (hM : 0 < M) (W : Nat) : ∀ (L : List (Lay × Nat)) (Kp B : Nat) (V : Nat → List (Nat × AF)),
    okC Kp L → wC L ≤ W → (∀ t, t < Kp → NZ (V t) ≤ B) → ∀ i, i < lastK Kp L → NZ (formsUp M L V i) ≤ NBW M W (len L) B
  | [], _, _, _, _, _, hV, i, hi => hV i hi
  | ((R, w, h), K) :: L, Kp, B, V, hok, hW, hV, i, hi => by
    have hWl : wl K (R, w, h) ≤ W := Nat.le_trans (Nat.le_add_right _ _) hW
    have hWL : wC L ≤ W := Nat.le_trans (Nat.le_add_left _ _) hW
    exact nz_formsUp M hM W L K (stepW M W B) _ hok.2.2 hWL (fun j hj =>
      Nat.le_trans (nz_clsK M hM _ _ M) (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
        (cB_mono M _ _ (Nat.le_trans (nz_catR (w j) V B R (fun t ht => hV t (Nat.lt_of_lt_of_le ht hok.2.1)))
          (Nat.mul_le_mul_right B (Nat.le_trans (row_le_wl K R w h j hj) hWl)))) 1)))) i hi

theorem nz_V0 (t : Nat) : NZ (V0 t) ≤ 2 := Nat.le_refl 2

/-- **nd_outFW**: output formulas of a circuit with at most W wires have at most NBW M W (len L) 2 + 2 nodes. -/
theorem nd_outFW (M : Nat) (hM : 0 < M) (W : Nat) (L : List (Lay × Nat)) (Kp : Nat) (hok : okC Kp L) (hW : wC L ≤ W)
    (o : Nat) (ho : o < lastK Kp L) : ndA (outF M L o) ≤ NBW M W (len L) 2 + 2 := by
  show ndL (zL (formsUp M L V0 o)) + 1 + 1 ≤ NBW M W (len L) 2 + 2
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.le_trans (nz_zL _) (nz_formsUp M hM W L Kp 2 V0 hok hW (fun t _ => nz_V0 t) o ho)) 1) 1

end LibAccDepRed9

#print axioms LibAccDepRed9.nz_repL
#print axioms LibAccDepRed9.nz_zL
#print axioms LibAccDepRed9.nz_zsel
#print axioms LibAccDepRed9.nz_clsT
#print axioms LibAccDepRed9.nz_app
#print axioms LibAccDepRed9.nz_scl0
#print axioms LibAccDepRed9.nz_sclS
#print axioms LibAccDepRed9.nz_scl
#print axioms LibAccDepRed9.nz_catR
#print axioms LibAccDepRed9.nz_clsK
#print axioms LibAccDepRed9.row_le_wl
#print axioms LibAccDepRed9.nz_formsUp
#print axioms LibAccDepRed9.nz_V0
#print axioms LibAccDepRed9.nd_outFW
