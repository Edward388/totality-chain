/-
  lib/acc/AccD2Gate.lean — T46 shared library, P vs NP cell 5' (round 919b, toward W65deg). **Degree-2 MOD_6 gates:
  gate level.** A gate y -> h (md 6 (sw a y n)) has degree <= 2 over F_2 (Deg2) when every third difference tri
  (XOR over the 8 settings of three distinct inputs that are 0 in y) vanishes. Its pair coefficient at 0 along i, j is
  pc h a i j. d2_gate: if the gate has degree <= 2 and six distinct inputs i, j, k, d, e, f with weights in
  {1, 2, 4, 5}, with a k even or one of a d, a e, a f odd, then pc h a i j = 0. Proof: the table encode h (G_enc), the
  third difference at the base points that are 0 outside d, e, f equals d3 at the subset sums (tri_d3, memb_cases),
  then AccD2Fin.d2_six. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccD2Fin
import lib.acc.AccBlockGen
namespace LibAccD2Gate
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (upd)
open LibAccLucasCoef (hb)
open LibAccBlockRule (wt)
open LibAccBlockGen (encode hb_encode encode_lt sw_one sw_zero)
open LibAccD2Fin (G d3 q memb ev d2_six)
open LibAccFE1 (six_pos)

/-- Third difference of the gate at y along i, j, k. -/
def tri (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (y : Nat → Bool) (i j k : Nat) : Bool :=
  let v := fun bi bj bk => h (md 6 (sw a (upd (upd (upd y i bi) j bj) k bk) n))
  xor (xor (xor (v false false false) (v true false false)) (xor (v false true false) (v false false true)))
    (xor (xor (v true true false) (v true false true)) (xor (v false true true) (v true true true)))

/-- Degree at most 2 over F_2. -/
def Deg2 (h : Nat → Bool) (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ (y : Nat → Bool) (i j k : Nat), i < n → j < n → k < n → j ≠ i → k ≠ i → k ≠ j →
    y i = false → y j = false → y k = false → tri h a n y i j k = false

/-- Pair coefficient at 0 along i, j. -/
def pc (h : Nat → Bool) (a : Nat → Nat) (i j : Nat) : Bool :=
  xor (xor (h (md 6 0)) (h (md 6 (a i)))) (xor (h (md 6 (a j))) (h (md 6 (a i + a j))))

theorem G_enc (h : Nat → Bool) (t : Nat) : G (encode h) t = h (md 6 t) :=
  hb_encode h _ (LibMod.md_lt six_pos t)

theorem upd_ne (y : Nat → Bool) (i k : Nat) (b : Bool) (hk : k ≠ i) : upd y i b k = y k :=
  LibAccW3Pair.upd_off y i k b hk

theorem sw3 (a : Nat → Nat) (y : Nat → Bool) (n i j k : Nat) (hi : i < n) (hj : j < n) (hk : k < n)
    (e1 : j ≠ i) (e2 : k ≠ i) (e3 : k ≠ j) (yi : y i = false) (yj : y j = false) (yk : y k = false)
    (bi bj bk : Bool) :
    sw a (upd (upd (upd y i bi) j bj) k bk) n = sw a y n + cond bi (a i) 0 + cond bj (a j) 0 + cond bk (a k) 0 := by
  have y1 : upd y i bi j = false := by rw [upd_ne y i j bi e1]; exact yj
  have y2 : upd (upd y i bi) j bj k = false := by rw [upd_ne _ j k bj e3, upd_ne y i k bi e2]; exact yk
  rw [sw_one a _ k bk n hk y2, sw_one a _ j bj n hj y1, sw_one a y i bi n hi yi]

theorem mds (S x : Nat) : md 6 (md 6 S + x) = md 6 (S + x) := LibMod.md_add_l six_pos S x

theorem mds2 (S x z : Nat) : md 6 (md 6 S + x + z) = md 6 (S + x + z) := by
  rw [Nat.add_assoc, mds, ← Nat.add_assoc]

theorem mds3 (S x z w : Nat) : md 6 (md 6 S + x + z + w) = md 6 (S + x + z + w) := by
  rw [Nat.add_assoc, Nat.add_assoc, mds, ← Nat.add_assoc, ← Nat.add_assoc]

/-- The gate's third difference is d3 of its table at md 6 S. -/
theorem tri_d3 (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (y : Nat → Bool) (i j k : Nat) (hi : i < n) (hj : j < n)
    (hk : k < n) (e1 : j ≠ i) (e2 : k ≠ i) (e3 : k ≠ j) (yi : y i = false) (yj : y j = false) (yk : y k = false) :
    tri h a n y i j k = d3 (encode h) (a i) (a j) (a k) (md 6 (sw a y n)) := by
  unfold tri d3
  simp only [sw3 a y n i j k hi hj hk e1 e2 e3 yi yj yk]
  rw [G_enc, G_enc, G_enc, G_enc, G_enc, G_enc, G_enc, G_enc, mds3, mds2, mds2, mds2, mds, mds, mds,
    LibMod.md_md six_pos]
  rfl

/-- The point that is bd, be, bf at d, e, f and 0 elsewhere. -/
def pt3 (d e f : Nat) (bd be bf : Bool) : Nat → Bool := upd (upd (upd (fun _ => false) d bd) e be) f bf

theorem sw_pt3 (a : Nat → Nat) (n d e f : Nat) (hd : d < n) (he : e < n) (hf : f < n) (e1 : e ≠ d) (e2 : f ≠ d)
    (e3 : f ≠ e) (bd be bf : Bool) :
    sw a (pt3 d e f bd be bf) n = 0 + cond bd (a d) 0 + cond be (a e) 0 + cond bf (a f) 0 := by
  unfold pt3
  rw [sw3 a (fun _ => false) n d e f hd he hf e1 e2 e3 rfl rfl rfl, sw_zero]

theorem pt3_off (d e f : Nat) (bd be bf : Bool) (x : Nat) (h1 : x ≠ d) (h2 : x ≠ e) (h3 : x ≠ f) :
    pt3 d e f bd be bf x = false := by
  unfold pt3
  rw [upd_ne _ f x bf h3, upd_ne _ e x be h2, upd_ne _ d x bd h1]

theorem or_t {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem memb_cases (d e f r : Nat) (h : memb d e f r = true) :
    ∃ bd be bf : Bool, md 6 (0 + cond bd d 0 + cond be e 0 + cond bf f 0) = r := by
  unfold memb at h
  match or_t h with
  | Or.inr h8 => exact ⟨true, true, true, by rw [Nat.zero_add]; exact LibMod.beq_true h8⟩
  | Or.inl h' => match or_t h' with
  | Or.inr h7 => exact ⟨false, true, true, by
      show md 6 (0 + e + f) = r; rw [Nat.zero_add]; exact LibMod.beq_true h7⟩
  | Or.inl h' => match or_t h' with
  | Or.inr h6 => exact ⟨true, false, true, by
      show md 6 (0 + d + f) = r; rw [Nat.zero_add]; exact LibMod.beq_true h6⟩
  | Or.inl h' => match or_t h' with
  | Or.inr h5 => exact ⟨true, true, false, by
      show md 6 (0 + d + e) = r; rw [Nat.zero_add]; exact LibMod.beq_true h5⟩
  | Or.inl h' => match or_t h' with
  | Or.inr h4 => exact ⟨false, false, true, by
      show md 6 (0 + f) = r; rw [Nat.zero_add]; exact LibMod.beq_true h4⟩
  | Or.inl h' => match or_t h' with
  | Or.inr h3 => exact ⟨false, true, false, by
      show md 6 (0 + e) = r; rw [Nat.zero_add]; exact LibMod.beq_true h3⟩
  | Or.inl h' => match or_t h' with
  | Or.inr h2 => exact ⟨true, false, false, by
      show md 6 (0 + d) = r; rw [Nat.zero_add]; exact LibMod.beq_true h2⟩
  | Or.inl h1 => exact ⟨false, false, false, LibMod.beq_true h1⟩

/-- **d2_gate: a degree-2 MOD_6 gate has pair coefficient 0 along i, j when it has four more inputs k, d, e, f of
    weights in {1, 2, 4, 5} (with a k even or one of a d, a e, a f odd).** -/
theorem d2_gate (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hD : Deg2 h a n) (i j k d e f : Nat)
    (hi : i < n) (hj : j < n) (hk : k < n) (hd : d < n) (he : e < n) (hf : f < n)
    (n1 : j ≠ i) (n2 : k ≠ i) (n3 : k ≠ j) (n4 : e ≠ d) (n5 : f ≠ d) (n6 : f ≠ e)
    (m1 : i ≠ d) (m2 : i ≠ e) (m3 : i ≠ f) (m4 : j ≠ d) (m5 : j ≠ e) (m6 : j ≠ f) (m7 : k ≠ d) (m8 : k ≠ e)
    (m9 : k ≠ f)
    (ka kb kc kd ke kf : Nat) (ca : ka < 4) (cb : kb < 4) (cc : kc < 4) (cd : kd < 4) (ce : ke < 4) (cf : kf < 4)
    (wi : a i = wt ka) (wj : a j = wt kb) (wk : a k = wt kc) (wd : a d = wt kd) (we : a e = wt ke) (wf : a f = wt kf)
    (hev : ev (wt kc) = true ∨ ev (wt kd) = false ∨ ev (wt ke) = false ∨ ev (wt kf) = false) :
    pc h a i j = false := by
  have H : ∀ r, r < 6 → memb (wt kd) (wt ke) (wt kf) r = true → d3 (encode h) (wt ka) (wt kb) (wt kc) r = false := by
    intro r _ hm
    match memb_cases _ _ _ r hm with
    | ⟨bd, be, bf, er⟩ =>
      have t := hD (pt3 d e f bd be bf) i j k hi hj hk n1 n2 n3 (pt3_off d e f bd be bf i m1 m2 m3)
        (pt3_off d e f bd be bf j m4 m5 m6) (pt3_off d e f bd be bf k m7 m8 m9)
      rw [tri_d3 h a n _ i j k hi hj hk n1 n2 n3 (pt3_off d e f bd be bf i m1 m2 m3)
        (pt3_off d e f bd be bf j m4 m5 m6) (pt3_off d e f bd be bf k m7 m8 m9),
        sw_pt3 a n d e f hd he hf n4 n5 n6, wd, we, wf, er, wi, wj, wk] at t
      exact t
  have qz := d2_six ka kb kc kd ke kf (encode h) ca cb cc cd ce cf (encode_lt h) hev H
  unfold q at qz
  rw [G_enc, G_enc, G_enc, G_enc] at qz
  unfold pc
  rw [wi, wj]
  exact qz

end LibAccD2Gate

#print axioms LibAccD2Gate.tri
#print axioms LibAccD2Gate.Deg2
#print axioms LibAccD2Gate.pc
#print axioms LibAccD2Gate.G_enc
#print axioms LibAccD2Gate.upd_ne
#print axioms LibAccD2Gate.sw3
#print axioms LibAccD2Gate.mds
#print axioms LibAccD2Gate.mds2
#print axioms LibAccD2Gate.mds3
#print axioms LibAccD2Gate.tri_d3
#print axioms LibAccD2Gate.pt3
#print axioms LibAccD2Gate.sw_pt3
#print axioms LibAccD2Gate.pt3_off
#print axioms LibAccD2Gate.or_t
#print axioms LibAccD2Gate.memb_cases
#print axioms LibAccD2Gate.d2_gate
