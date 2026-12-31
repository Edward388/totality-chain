/-
  lib/acc/AccW5FmC.lean — T46 shared library, P vs NP cell 5' (round 1538, S5-d route P2, step 3). W5 circuits
  compute formulas on their own inputs. vlt f n: every variable of f is below n. ixX sends the edge bit of layer l
  to the literal of the variable that layer reads, so the projected graph is read from the 2n literals dr x of x
  itself (okX). fm_comp: a CompG (AccG M) circuit for W5-STCONN on L + 2 layers gives, for every AND/NOT formula f
  on n >= 1 variables whose program has at most L + 2 steps, a circuit on the 2n literals of x with the same depth
  and no more wires whose gate 1 computes f x.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5BarrG
namespace LibAccW5FmC
set_option autoImplicit false
open LibMod (md dv)
open LibAccDepGen (Lay)
open LibAccW5Reach (ed rch)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Sub (xP sub_compAcc)
open LibAccW5Ip (dec25 dec5)
open LibAccW5Lit (dr cstL cvL dr_cond)
open LibAccW5Barr (Fm ev bp)
open LibAccW5BarrG (stp Eb wv w5_bp)

def vlt : Fm → Nat → Prop
  | .var i, n => i < n
  | .neg f, n => vlt f n
  | .and f g, n => vlt f n ∧ vlt g n

def Allv : List (Nat × Nat × Nat) → Nat → Prop
  | [], _ => True
  | s :: P, n => s.1 < n ∧ Allv P n

theorem allv_app (n : Nat) : ∀ (P Q : List (Nat × Nat × Nat)), Allv P n → Allv Q n → Allv (P ++ Q) n
  | [], _, _, hQ => hQ
  | _ :: P, Q, hP, hQ => ⟨hP.1, allv_app n P Q hP.2 hQ⟩

theorem bp_allv (n : Nat) (hn : 0 < n) : ∀ (f : Fm) (k : Nat), vlt f n → Allv (bp f k) n
  | .var _, _, h => ⟨h, trivial⟩
  | .neg f, _, h => allv_app n _ _ (bp_allv n hn f _ h) ⟨hn, trivial⟩
  | .and f g, _, h => allv_app n _ _ (allv_app n _ _ (allv_app n _ _ (bp_allv n hn f _ h.1)
      (bp_allv n hn g _ h.2)) (bp_allv n hn f _ h.1)) (bp_allv n hn g _ h.2)

theorem stp_lt (n : Nat) (hn : 0 < n) : ∀ (P : List (Nat × Nat × Nat)), Allv P n → ∀ l, (stp P l).1 < n
  | [], _, _ => hn
  | _ :: _, h, 0 => h.1
  | _ :: P, h, l + 1 => stp_lt n hn P h.2 l

def ixX (P : List (Nat × Nat × Nat)) (E : Nat → Bool → Nat → Nat → Bool) (t : Nat) : Nat :=
  cond (E (dv 25 t) true (dv 5 (md 25 t)) (md 5 (md 25 t))) (2 * (stp P (dv 25 t)).1) (2 * (stp P (dv 25 t)).1 + 1)

/-- **okX**: the graph projected through ixX from the literals of x is the program graph. -/
theorem okX (P : List (Nat × Nat × Nat)) (E : Nat → Bool → Nat → Nat → Bool) (x : Nat → Bool) (l a b : Nat)
    (ha : a < 5) (hb : b < 5) :
    ed (xP (cstL E) (cvL E) (ixX P E) (dr x)) l a b = E l (wv x P l) a b := by
  show xP (cstL E) (cvL E) (ixX P E) (dr x) (25 * l + 5 * a + b) = E l (x (stp P l).1) a b
  unfold xP cstL cvL ixX
  rw [(dec25 l a b ha hb).2, (dec25 l a b ha hb).1, (dec5 a b hb).1, (dec5 a b hb).2, dr_cond]
  cases hx : x (stp P l).1 <;> cases h1 : E l true a b <;> cases h0 : E l false a b <;> rfl

theorem two_lt (v n : Nat) (h : v < n) : 2 * v + 1 < 2 * n :=
  match Nat.le.dest h with
  | ⟨c, hc⟩ => by
    rw [← hc]
    exact Nat.le.intro (k := 2 * c) (by lib_nat)

theorem ixX_lt (P : List (Nat × Nat × Nat)) (E : Nat → Bool → Nat → Nat → Bool) (n : Nat)
    (hP : ∀ l, (stp P l).1 < n) (t : Nat) : ixX P E t < 2 * n := by
  unfold ixX
  have h := two_lt _ n (hP (dv 25 t))
  cases E (dv 25 t) true (dv 5 (md 25 t)) (md 5 (md 25 t))
  · exact h
  · exact Nat.lt_trans (Nat.lt_succ_self _) h

/-- **fm_comp**: W5-STCONN circuits compute every AND/NOT formula whose program fits, on the formula's own inputs. -/
theorem fm_comp (M : Nat) (hM : 0 < M) (L D W n : Nat) (hn : 0 < n) (hC : CompG (AccG M) (L + 2) D W) (f : Fm)
    (hv : vlt f n) (hf : (bp f 1).length ≤ L + 2) :
    ∃ C : List (Lay × Nat), okC (2 * n) C ∧ lastK (2 * n) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ x : Nat → Bool, upG (strip C) (fun j => bI (dr x j)) (5 * 0 + 1) = bI (ev x f) :=
  have hP := stp_lt n hn (bp f 1) (bp_allv n hn f 1 hv)
  match sub_compAcc M hM L D W (2 * n) (Nat.mul_pos (Nat.zero_lt_succ 1) hn) hC (cstL (Eb (bp f 1)))
    (cvL (Eb (bp f 1))) (ixX (bp f 1) (Eb (bp f 1))) (fun t _ _ => ixX_lt (bp f 1) (Eb (bp f 1)) n hP t) with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun x => by
      rw [h6 (dr x) 0 1 (Nat.zero_lt_succ 4) (Nat.succ_lt_succ (Nat.zero_lt_succ 3)),
        w5_bp x f _ (fun l a b ha hb => okX (bp f 1) (Eb (bp f 1)) x l a b ha hb) (L + 2) hf]⟩

end LibAccW5FmC

#print axioms LibAccW5FmC.allv_app
#print axioms LibAccW5FmC.bp_allv
#print axioms LibAccW5FmC.stp_lt
#print axioms LibAccW5FmC.okX
#print axioms LibAccW5FmC.two_lt
#print axioms LibAccW5FmC.ixX_lt
#print axioms LibAccW5FmC.fm_comp
