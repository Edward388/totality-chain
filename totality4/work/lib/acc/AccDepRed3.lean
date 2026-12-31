/-
  lib/acc/AccDepRed3.lean — T46 shared library, P vs NP cell 5' (round 1550, Q2d step 3 of form_of_comp). One layer
  of a CompG (AccG M) circuit as weighted AF formulas. If every value v t of the previous layer is the weighted sum
  wsum x (V t) of a list of (weight, formula) pairs, then gate i of the layer (R, w, h) has the value
  wsum x (clsK M (catR (w i) V R) (gv (h i)) M): its input sum is the weighted sum of the scaled lists (wsum_catR),
  and its value g (s mod M, [s = 0]) is picked out by the class tests clsT of LibAccDepRed2 (wsum_clsK), with
  g (r, b) read off h at a representative sum (gv, gv_ok). lay_form: the next layer is again weighted formulas.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed2
import lib.acc.AccW5SplitG
namespace LibAccDepRed3
set_option autoImplicit false
open Found.Pnp815 (AF evA)
open LibMod (md md_lt md_of_lt md_add_mul beq_true beq_self)
open LibAccDep2Sep (gsum)
open LibAccW5SplitG (layG AccG)
open LibAccDepRed2 (wv wsum clsT ev_clsT)

def scl (c : Nat) : List (Nat × AF) → List (Nat × AF)
  | [] => []
  | (a, f) :: ps => (c * a, f) :: scl c ps

theorem wv_mul (x : Nat → Bool) (c a : Nat) (f : AF) : wv x (c * a) f = c * wv x a f := by
  unfold wv
  cases evA x f
  · exact (Nat.mul_zero c).symm
  · rfl

theorem wsum_scl (x : Nat → Bool) (c : Nat) : ∀ ps : List (Nat × AF), wsum x (scl c ps) = c * wsum x ps
  | [] => (Nat.mul_zero c).symm
  | (a, f) :: ps => by
    show wv x (c * a) f + wsum x (scl c ps) = c * (wv x a f + wsum x ps)
    rw [wv_mul, wsum_scl x c ps, Nat.left_distrib]

theorem wsum_app (x : Nat → Bool) : ∀ ps qs : List (Nat × AF), wsum x (ps ++ qs) = wsum x ps + wsum x qs
  | [], qs => (Nat.zero_add _).symm
  | (a, f) :: ps, qs => by
    show wv x a f + wsum x (ps ++ qs) = wv x a f + wsum x ps + wsum x qs
    rw [wsum_app x ps qs, Nat.add_assoc]

/-- the input list of a gate with weights W over R previous values given by the lists V t. -/
def catR (W : Nat → Nat) (V : Nat → List (Nat × AF)) : Nat → List (Nat × AF)
  | 0 => []
  | t + 1 => catR W V t ++ scl (W t) (V t)

theorem wsum_catR (x : Nat → Bool) (W v : Nat → Nat) (V : Nat → List (Nat × AF)) (hv : ∀ t, v t = wsum x (V t)) :
    ∀ R, wsum x (catR W V R) = gsum (fun t => W t * v t) R
  | 0 => rfl
  | t + 1 => by
    show wsum x (catR W V t ++ scl (W t) (V t)) = gsum (fun t => W t * v t) t + W t * v t
    rw [wsum_app, wsum_catR x W v V hv t, wsum_scl, hv t]

/-- the classes r < k, each with b = true and b = false, weighted by g r b. -/
def clsK (M : Nat) (ps : List (Nat × AF)) (g : Nat → Bool → Nat) : Nat → List (Nat × AF)
  | 0 => []
  | r + 1 => clsK M ps g r ++ [(g r true, clsT M r true ps), (g r false, clsT M r false ps)]

theorem blt_succ_ne (q k : Nat) (h : q ≠ k) : Nat.blt q (k + 1) = Nat.blt q k := by
  cases e1 : Nat.blt q k <;> cases e2 : Nat.blt q (k + 1)
  · rfl
  · have a := Nat.le_of_lt_succ (Nat.le_of_ble_eq_true e2)
    have b : ¬ q + 1 ≤ k := fun hb => Bool.noConfusion ((Nat.ble_eq_true_of_le hb).symm.trans e1)
    exact absurd (Nat.lt_of_le_of_ne a h) b
  · have a := Nat.le_of_ble_eq_true e1
    exact Bool.noConfusion ((Nat.ble_eq_true_of_le (Nat.le_succ_of_le a)).symm.trans e2)
  · rfl

theorem wv_cls (x : Nat → Bool) (M r : Nat) (hr : r < M) (b : Bool) (ps : List (Nat × AF)) (c : Nat) :
    wv x c (clsT M r b ps) = cond (Nat.beq (md M (wsum x ps)) r && (Nat.beq (wsum x ps) 0 == b)) c 0 := by
  unfold wv
  rw [ev_clsT x M r hr b ps]
  cases (Nat.beq (md M (wsum x ps)) r && (Nat.beq (wsum x ps) 0 == b)) <;> rfl

/-- **wsum_clsK**: the classes below k pick out g (q, z) when q = s mod M is below k. -/
theorem wsum_clsK (x : Nat → Bool) (M : Nat) (ps : List (Nat × AF)) (g : Nat → Bool → Nat) :
    ∀ k, k ≤ M → wsum x (clsK M ps g k) =
      cond (Nat.blt (md M (wsum x ps)) k) (g (md M (wsum x ps)) (Nat.beq (wsum x ps) 0)) 0
  | 0, _ => by
    show 0 = cond (Nat.blt (md M (wsum x ps)) 0) _ 0
    cases e : Nat.blt (md M (wsum x ps)) 0
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_succ_le_zero _)
  | k + 1, hk => by
    have hkM : k < M := hk
    show wsum x (clsK M ps g k ++ [(g k true, clsT M k true ps), (g k false, clsT M k false ps)]) = _
    rw [wsum_app, wsum_clsK x M ps g k (Nat.le_of_lt hkM)]
    show cond (Nat.blt (md M (wsum x ps)) k) (g (md M (wsum x ps)) (Nat.beq (wsum x ps) 0)) 0 +
      (wv x (g k true) (clsT M k true ps) + (wv x (g k false) (clsT M k false ps) + 0)) = _
    rw [wv_cls x M k hkM true, wv_cls x M k hkM false]
    generalize hq : md M (wsum x ps) = q
    generalize hz : Nat.beq (wsum x ps) 0 = z
    cases e : Nat.beq q k
    · have hne : q ≠ k := fun h => by
        rw [h] at e
        exact Bool.noConfusion ((beq_self k).symm.trans e)
      rw [blt_succ_ne q k hne]
      cases Nat.blt q k <;> cases z <;> rfl
    · have hqk : q = k := beq_true e
      subst hqk
      have h1 : Nat.blt q q = false := by
        cases e2 : Nat.blt q q
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true e2) (Nat.not_succ_le_self q)
      have h2 : Nat.blt q (q + 1) = true := Nat.ble_eq_true_of_le (Nat.le_refl _)
      rw [h1, h2]
      cases z
      · show 0 + (0 + (g q false + 0)) = g q false
        rw [Nat.zero_add, Nat.zero_add]
        rfl
      · show 0 + (g q true + (0 + 0)) = g q true
        rw [Nat.zero_add]
        rfl

/-- g (r, b) read off h at a representative sum. -/
def gv (M : Nat) (h : Nat → Nat) (r : Nat) (b : Bool) : Nat := match b with
  | true => h 0
  | false => match r with
    | 0 => h M
    | r' + 1 => h (r' + 1)

theorem gv_ok (M : Nat) (hM : 0 < M) (h : Nat → Nat) (hA : AccG M h) (s : Nat) :
    gv M h (md M s) (Nat.beq s 0) = h s :=
  match hA with
  | ⟨g, hg⟩ => by
    cases e : Nat.beq s 0
    · have hMM : md M M = 0 := by
        have t := md_add_mul (n := M) hM 0 1
        rw [Nat.zero_add, Nat.mul_one] at t
        rw [t]
        exact md_of_lt hM hM
      have hM0 : Nat.beq M 0 = false := by
        cases e2 : Nat.beq M 0
        · rfl
        · exact absurd ((beq_true e2) ▸ hM) (Nat.lt_irrefl 0)
      rw [hg s, e]
      generalize hq : md M s = q
      cases q with
      | zero => show h M = g 0 false; rw [hg M, hMM, hM0]
      | succ q' =>
        show h (q' + 1) = g (q' + 1) false
        have hl : q' + 1 < M := hq ▸ md_lt hM s
        rw [hg (q' + 1), md_of_lt hM hl]
        rfl
    · have hs : s = 0 := beq_true e
      subst hs
      show h 0 = h 0
      rfl

/-- **lay_form**: a layer of AccG M gates maps weighted-formula values to weighted-formula values. -/
theorem lay_form (x : Nat → Bool) (M : Nat) (hM : 0 < M) (R : Nat) (w h : Nat → Nat → Nat) (hA : ∀ i, AccG M (h i))
    (v : Nat → Nat) (V : Nat → List (Nat × AF)) (hv : ∀ t, v t = wsum x (V t)) (i : Nat) :
    layG R w h v i = wsum x (clsK M (catR (w i) V R) (gv M (h i)) M) := by
  show h i (gsum (fun t => w i t * v t) R) = _
  rw [wsum_clsK x M _ _ M (Nat.le_refl M), wsum_catR x (w i) v V hv R]
  have hl : Nat.blt (md M (gsum (fun t => w i t * v t) R)) M = true := Nat.ble_eq_true_of_le (md_lt hM _)
  rw [hl]
  exact (gv_ok M hM (h i) (hA i) _).symm

end LibAccDepRed3

#print axioms LibAccDepRed3.wv_mul
#print axioms LibAccDepRed3.wsum_scl
#print axioms LibAccDepRed3.wsum_app
#print axioms LibAccDepRed3.wsum_catR
#print axioms LibAccDepRed3.blt_succ_ne
#print axioms LibAccDepRed3.wv_cls
#print axioms LibAccDepRed3.wsum_clsK
#print axioms LibAccDepRed3.gv_ok
#print axioms LibAccDepRed3.lay_form
