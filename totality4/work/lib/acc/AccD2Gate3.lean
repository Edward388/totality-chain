/-
  lib/acc/AccD2Gate3.lean — T46 shared library, P vs NP cell 5' (round 925b, toward W65deg with weight 3). **Pair
  coefficients of degree-2 MOD_6 gates at weight-3 inputs.** pc_33: two weight-3 inputs have pair coefficient 0
  (3 + 3 = 6). d2_gate3: a gate of degree <= 2 (AccD2Gate.Deg2) with an input i of weight 3 and five further distinct
  inputs j, k, d, e, f of weights in {1, 2, 4, 5} has pc h a i j = 0 (tri_d3 and memb_cases as in AccD2Gate.d2_gate,
  then AccD2Fin3.d2_six3). pc_symm: pc h a i j = pc h a j i. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccD2Fin3
import lib.acc.AccD2Gate
namespace LibAccD2Gate3
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccBlockRule (wt)
open LibAccBlockGen (encode encode_lt)
open LibAccD2Fin (d3 q memb)
open LibAccD2Gate (Deg2 pc tri_d3 pt3 sw_pt3 pt3_off memb_cases G_enc)
open LibAccD2Fin3 (d2_six3)

theorem pc_33 (h : Nat → Bool) (a : Nat → Nat) (i j : Nat) (hi : a i = 3) (hj : a j = 3) : pc h a i j = false := by
  unfold pc
  rw [hi, hj]
  show xor (xor (h (md 6 0)) (h (md 6 3))) (xor (h (md 6 3)) (h (md 6 0))) = false
  generalize h (md 6 0) = p; generalize h (md 6 3) = r
  cases p <;> cases r <;> rfl

theorem pc_symm (h : Nat → Bool) (a : Nat → Nat) (i j : Nat) : pc h a i j = pc h a j i := by
  unfold pc
  rw [Nat.add_comm (a i) (a j)]
  generalize h (md 6 0) = p; generalize h (md 6 (a i)) = r; generalize h (md 6 (a j)) = s
  generalize h (md 6 (a j + a i)) = u
  cases p <;> cases r <;> cases s <;> cases u <;> rfl

/-- **d2_gate3.** -/
theorem d2_gate3 (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hD : Deg2 h a n) (i j k d e f : Nat)
    (hi : i < n) (hj : j < n) (hk : k < n) (hd : d < n) (he : e < n) (hf : f < n)
    (n1 : j ≠ i) (n2 : k ≠ i) (n3 : k ≠ j) (n4 : e ≠ d) (n5 : f ≠ d) (n6 : f ≠ e)
    (m1 : i ≠ d) (m2 : i ≠ e) (m3 : i ≠ f) (m4 : j ≠ d) (m5 : j ≠ e) (m6 : j ≠ f) (m7 : k ≠ d) (m8 : k ≠ e)
    (m9 : k ≠ f)
    (kb kc kd ke kf : Nat) (cb : kb < 4) (cc : kc < 4) (cd : kd < 4) (ce : ke < 4) (cf : kf < 4)
    (wi : a i = 3) (wj : a j = wt kb) (wk : a k = wt kc) (wd : a d = wt kd) (we : a e = wt ke) (wf : a f = wt kf) :
    pc h a i j = false := by
  have H : ∀ r, r < 6 → memb (wt kd) (wt ke) (wt kf) r = true → d3 (encode h) 3 (wt kb) (wt kc) r = false := by
    intro r _ hm
    match memb_cases _ _ _ r hm with
    | ⟨bd, be, bf, er⟩ =>
      have t := hD (pt3 d e f bd be bf) i j k hi hj hk n1 n2 n3 (pt3_off d e f bd be bf i m1 m2 m3)
        (pt3_off d e f bd be bf j m4 m5 m6) (pt3_off d e f bd be bf k m7 m8 m9)
      rw [tri_d3 h a n _ i j k hi hj hk n1 n2 n3 (pt3_off d e f bd be bf i m1 m2 m3)
        (pt3_off d e f bd be bf j m4 m5 m6) (pt3_off d e f bd be bf k m7 m8 m9),
        sw_pt3 a n d e f hd he hf n4 n5 n6, wd, we, wf, er, wi, wj, wk] at t
      exact t
  have qz := d2_six3 kb kc kd ke kf (encode h) cb cc cd ce cf (encode_lt h) H
  unfold q at qz
  rw [G_enc, G_enc, G_enc, G_enc] at qz
  unfold pc
  rw [wi, wj]
  exact qz

end LibAccD2Gate3

#print axioms LibAccD2Gate3.pc_33
#print axioms LibAccD2Gate3.pc_symm
#print axioms LibAccD2Gate3.d2_gate3
