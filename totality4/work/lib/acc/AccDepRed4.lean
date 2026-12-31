/-
  lib/acc/AccDepRed4.lean — T46 shared library, P vs NP cell 5' (round 1551, Q2d step 4: form_of_comp). A whole
  CompG (AccG M) circuit as one AF formula per output. formsUp M L V pushes weighted-formula values through the layers
  of L (one lay_form step per layer, gates i < K only, as gok and okC give); up_form: every gate of the last layer has
  the value wsum x (formsUp M L V i). With the input lists V0 t = [(1, var t)] and a 0/1 output, the formula
  NOT (AND of zL (formsUp M L V0 o)) computes the output bit (out_form). form_of_comp: every CompG (AccG M) circuit
  for W5-STCONN gives, for each of the 25 outputs, an AF formula with moduli at most M computing rch x n c d.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed3
namespace LibAccDepRed4
set_option autoImplicit false
open Found.Pnp815 (AF evA allA)
open LibMod (md md_lt)
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (bI)
open LibAccW5Reach (rch lt25)
open LibAccW5SplitG (layG upG CompG gok AccG)
open LibAccDepRed2 (wv wsum zL ev_zero)
open LibAccDepRed3 (scl wsum_scl wsum_app catR clsK wsum_clsK gv gv_ok)

theorem wsum_catR_lt (x : Nat → Bool) (W v : Nat → Nat) (V : Nat → List (Nat × AF)) :
    ∀ R, (∀ t, t < R → v t = wsum x (V t)) → wsum x (catR W V R) = gsum (fun t => W t * v t) R
  | 0, _ => rfl
  | t + 1, hv => by
    show wsum x (catR W V t ++ scl (W t) (V t)) = gsum (fun t => W t * v t) t + W t * v t
    rw [wsum_app, wsum_catR_lt x W v V t (fun s hs => hv s (Nat.lt_succ_of_lt hs)), wsum_scl, hv t (Nat.lt_succ_self t)]

/-- one gate with an AccG M function, reading R values given by weighted formulas. -/
theorem gate_form (x : Nat → Bool) (M : Nat) (hM : 0 < M) (R : Nat) (w h : Nat → Nat → Nat) (i : Nat)
    (hA : AccG M (h i)) (v : Nat → Nat) (V : Nat → List (Nat × AF)) (hv : ∀ t, t < R → v t = wsum x (V t)) :
    layG R w h v i = wsum x (clsK M (catR (w i) V R) (gv M (h i)) M) := by
  show h i (gsum (fun t => w i t * v t) R) = _
  rw [wsum_clsK x M _ _ M (Nat.le_refl M), wsum_catR_lt x (w i) v V R hv]
  have hl : Nat.blt (md M (gsum (fun t => w i t * v t) R)) M = true := Nat.ble_eq_true_of_le (md_lt hM _)
  rw [hl]
  exact (gv_ok M hM (h i) hA _).symm

def formsUp (M : Nat) : List (Lay × Nat) → (Nat → List (Nat × AF)) → Nat → List (Nat × AF)
  | [], V => V
  | ((R, w, h), _) :: L, V => formsUp M L (fun i => clsK M (catR (w i) V R) (gv M (h i)) M)

/-- **up_form**: through a circuit with AccG M gates, weighted-formula values stay weighted-formula values. -/
theorem up_form (x : Nat → Bool) (M : Nat) (hM : 0 < M) : ∀ (L : List (Lay × Nat)) (Kp : Nat)
    (v : Nat → Nat) (V : Nat → List (Nat × AF)), okC Kp L → gok (AccG M) L →
    (∀ t, t < Kp → v t = wsum x (V t)) → ∀ i, i < lastK Kp L → upG (strip L) v i = wsum x (formsUp M L V i)
  | [], _, _, _, _, _, hv, i, hi => hv i hi
  | ((R, w, h), K) :: L, _Kp, v, V, hok, hg, hv, i, hi =>
    up_form x M hM L K (layG R w h v) (fun j => clsK M (catR (w j) V R) (gv M (h j)) M) hok.2.2 hg.2
      (fun j hj => gate_form x M hM R w h j (hg.1 j hj) v V (fun t ht => hv t (Nat.lt_of_lt_of_le ht hok.2.1))) i hi

/-- the input lists: one weight-1 variable each. -/
def V0 (t : Nat) : List (Nat × AF) := [(1, .var t)]

theorem wsum_V0 (x : Nat → Bool) (t : Nat) : bI (x t) = wsum x (V0 t) := by
  show bI (x t) = wv x 1 (.var t) + 0
  unfold wv
  show bI (x t) = (match x t with | true => 1 | false => 0) + 0
  cases x t <;> rfl

/-- the output formula of gate o. -/
def outF (M : Nat) (L : List (Lay × Nat)) (o : Nat) : AF := .neg (.andG (zL (formsUp M L V0 o)))

/-- **out_form**: a 0/1 output gate is computed by its output formula. -/
theorem out_form (x : Nat → Bool) (M : Nat) (hM : 0 < M) (L : List (Lay × Nat)) (Kp : Nat) (hok : okC Kp L)
    (hg : gok (AccG M) L) (o : Nat) (ho : o < lastK Kp L) (b : Bool)
    (hb : upG (strip L) (fun t => bI (x t)) o = bI b) : evA x (outF M L o) = b := by
  have e := up_form x M hM L Kp (fun t => bI (x t)) V0 hok hg (fun t _ => wsum_V0 x t) o ho
  show (!(allA x (zL (formsUp M L V0 o)))) = b
  rw [ev_zero, ← e, hb]
  cases b <;> rfl

/-- **form_of_comp**: a CompG (AccG M) circuit for W5-STCONN on n layers gives, for every pair c, d < 5, an AF formula
  computing rch x n c d. -/
theorem form_of_comp (M : Nat) (hM : 0 < M) (n D W : Nat) (hC : CompG (AccG M) n D W) :
    ∃ L : List (Lay × Nat), okC (25 * n) L ∧ gok (AccG M) L ∧
      ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 → evA x (outF M L (5 * c + d)) = rch x n c d :=
  match hC with
  | ⟨L, hok, hlast, _, _, hg, hev⟩ => ⟨L, hok, hg, fun x c d hc hd =>
      out_form x M hM L (25 * n) hok hg (5 * c + d) (by rw [hlast]; exact lt25 c d hc hd) (rch x n c d) (hev x c d hc hd)⟩

end LibAccDepRed4

#print axioms LibAccDepRed4.wsum_catR_lt
#print axioms LibAccDepRed4.gate_form
#print axioms LibAccDepRed4.up_form
#print axioms LibAccDepRed4.wsum_V0
#print axioms LibAccDepRed4.out_form
#print axioms LibAccDepRed4.form_of_comp
