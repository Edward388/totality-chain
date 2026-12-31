/-
  lib/TwoSqPi.lean — T46 shared library (G1515d3, Jacobi's two-square formula): multiplication by π = u + vi, p = u² + v².

  Points (a, b) of the quarter plane (a ≥ 1, b ≥ 0) stand for the Gaussian integers a + bi up to units.
    sigp (c, d)   normalized π·(c + di):  (uc − vd, ud + vc) if vd < uc,  (ud + vc, vd − uc) otherwise
    taup (a, b)   normalized (a + bi)·π̄ / p
    inA a b       π ∣ a + bi:   p ∣ au + bv,  p ∣ bu − av,  p ∣ av − bu   (Nat truncated differences)
    sigp_spec     c ≥ 1, c² + d² = n ⇒ sigp(c, d) has a ≥ 1, a² + b² = pn, lies in inA, and taup(sigp(c, d)) = (c, d)
    pos_of_mul    1 ≤ x = p·c ⇒ 1 ≤ c
    taup_spec     u ≥ 1, a ≥ 1, a² + b² = pn, inA a b ⇒ taup(a, b) = (c, d) has c ≥ 1, c² + d² = n, sigp(c, d) = (a, b)
  Polynomial identities are proved in ℤ (lib_int) and pulled back with Int.ofNat.inj.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TwoSqP2

namespace LibTwoSqPi
open LibMod LibTwoSqP2

theorem nat_eq {x y : Nat} (h : (x : Int) = (y : Int)) : x = y := Int.ofNat.inj h

theorem sub_zero_le : ∀ x k : Nat, x - (x + k) = 0
  | 0, k => by rw [Nat.zero_add]; exact Nat.zero_sub k
  | x + 1, k => by rw [show x + 1 + k = (x + k) + 1 by lib_nat, Nat.succ_sub_succ]; exact sub_zero_le x k

theorem dv_mul {p k : Nat} (hp : 0 < p) : dv p (p * k) = k :=
  (md_unique (n := p) (a := p * k) (q := k) (r := 0) hp rfl).2

theorem cancel_p {p x y : Nat} (hp : 0 < p) (h : p * x = p * y) : x = y := Nat.eq_of_mul_eq_mul_left hp h

def sigp (u v c d : Nat) : Nat × Nat := cond (Nat.blt (v * d) (u * c)) (u * c - v * d, u * d + v * c) (u * d + v * c, v * d - u * c)

def taup (u v p a b : Nat) : Nat × Nat :=
  cond (Nat.ble (a * v) (b * u)) (dv p (a * u + b * v), dv p (b * u - a * v)) (dv p (a * v - b * u), dv p (a * u + b * v))

def inA (u v p a b : Nat) : Prop := p ∣ a * u + b * v ∧ p ∣ b * u - a * v ∧ p ∣ a * v - b * u

theorem sigp_spec {u v p c d n : Nat} (hp : u * u + v * v = p) (hp0 : 0 < p) (hv : 1 ≤ v) (hc : 1 ≤ c)
    (hn : c * c + d * d = n) :
    1 ≤ (sigp u v c d).1 ∧ (sigp u v c d).1 * (sigp u v c d).1 + (sigp u v c d).2 * (sigp u v c d).2 = p * n
      ∧ inA u v p (sigp u v c d).1 (sigp u v c d).2 ∧ taup u v p (sigp u v c d).1 (sigp u v c d).2 = (c, d) := by
  subst hp; subst hn
  cases Nat.lt_or_ge (v * d) (u * c) with
  | inl hl =>
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hl)
    have H : u * c = v * d + e := by rw [he]; lib_nat
    have e1 : 1 ≤ e := by
      cases e with
      | zero => rw [Nat.add_zero] at H; rw [H] at hl; exact absurd hl (Nat.lt_irrefl _)
      | succ e' => exact Nat.succ_le_succ (Nat.zero_le e')
    have HI : (e : Int) = (u : Int) * c - (v : Int) * d := by
      have h' : ((u * c : Nat) : Int) = ((v * d + e : Nat) : Int) := congrArg _ H
      show (e : Int) = ((u * c : Nat) : Int) - ((v * d : Nat) : Int)
      rw [h']; show (e : Int) = ((v * d : Nat) : Int) + (e : Int) - ((v * d : Nat) : Int); lib_int
    unfold sigp
    rw [blt_true hl, H, sub_left]
    show 1 ≤ e ∧ e * e + (u * d + v * c) * (u * d + v * c) = (u * u + v * v) * (c * c + d * d)
      ∧ inA u v (u * u + v * v) e (u * d + v * c) ∧ taup u v (u * u + v * v) e (u * d + v * c) = (c, d)
    have i2 : e * u + (u * d + v * c) * v = (u * u + v * v) * c :=
      nat_eq (by show (e : Int) * u + ((u : Int) * d + (v : Int) * c) * v = ((u : Int) * u + (v : Int) * v) * c
                 rw [HI]; lib_int)
    have i3 : (u * d + v * c) * u = e * v + (u * u + v * v) * d :=
      nat_eq (by show ((u : Int) * d + (v : Int) * c) * u = (e : Int) * v + ((u : Int) * u + (v : Int) * v) * d
                 rw [HI]; lib_int)
    refine ⟨e1, nat_eq (by
        show (e : Int) * e + ((u : Int) * d + (v : Int) * c) * ((u : Int) * d + (v : Int) * c)
          = ((u : Int) * u + (v : Int) * v) * ((c : Int) * c + (d : Int) * d)
        rw [HI]; lib_int), ⟨⟨c, by rw [i2] <;> lib_nat⟩, ⟨d, by rw [i3, sub_left] <;> lib_nat⟩, ⟨0, by rw [i3, sub_zero_le] <;> lib_nat⟩⟩, ?_⟩
    unfold taup
    rw [ble_true (by rw [i3]; exact Nat.le_add_right _ _), i2, i3, sub_left, dv_mul hp0, dv_mul hp0]
    rfl
  | inr hg =>
    obtain ⟨f, hf⟩ := LibHeckeRel.ex_add hg
    have H : v * d = u * c + f := by rw [hf]; lib_nat
    have HI : (f : Int) = (v : Int) * d - (u : Int) * c := by
      have h' : ((v * d : Nat) : Int) = ((u * c + f : Nat) : Int) := congrArg _ H
      show (f : Int) = ((v * d : Nat) : Int) - ((u * c : Nat) : Int)
      rw [h']; show (f : Int) = ((u * c : Nat) : Int) + (f : Int) - ((u * c : Nat) : Int); lib_int
    unfold sigp
    rw [blt_false hg, H, sub_left]
    show 1 ≤ u * d + v * c ∧ (u * d + v * c) * (u * d + v * c) + f * f = (u * u + v * v) * (c * c + d * d)
      ∧ inA u v (u * u + v * v) (u * d + v * c) f ∧ taup u v (u * u + v * v) (u * d + v * c) f = (c, d)
    have i2 : (u * d + v * c) * u + f * v = (u * u + v * v) * d :=
      nat_eq (by show ((u : Int) * d + (v : Int) * c) * u + (f : Int) * v = ((u : Int) * u + (v : Int) * v) * d
                 rw [HI]; lib_int)
    have i3 : (u * d + v * c) * v = f * u + (u * u + v * v) * c :=
      nat_eq (by show ((u : Int) * d + (v : Int) * c) * v = (f : Int) * u + ((u : Int) * u + (v : Int) * v) * c
                 rw [HI]; lib_int)
    have hcp : 1 ≤ (u * u + v * v) * c := Nat.le_trans hc (Nat.le_mul_of_pos_left c hp0)
    refine ⟨Nat.le_trans (Nat.le_trans hc (Nat.le_mul_of_pos_left c hv)) (Nat.le_add_left _ _), nat_eq (by
        show ((u : Int) * d + (v : Int) * c) * ((u : Int) * d + (v : Int) * c) + (f : Int) * f
          = ((u : Int) * u + (v : Int) * v) * ((c : Int) * c + (d : Int) * d)
        rw [HI]; lib_int), ⟨⟨d, by rw [i2] <;> lib_nat⟩, ⟨0, by rw [i3, sub_zero_le] <;> lib_nat⟩, ⟨c, by rw [i3, sub_left] <;> lib_nat⟩⟩, ?_⟩
    unfold taup
    rw [ble_false (by rw [i3]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hcp _)), i3, sub_left, i2,
      dv_mul hp0, dv_mul hp0]
    rfl

theorem pos_of_mul {p c x : Nat} (h1 : 1 ≤ x) (h : x = p * c) : 1 ≤ c := by
  cases c with
  | zero => rw [Nat.mul_zero] at h; rw [h] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
  | succ c' => exact Nat.succ_le_succ (Nat.zero_le c')

theorem taup_spec {u v p a b n : Nat} (hp : u * u + v * v = p) (hp0 : 0 < p) (hu : 1 ≤ u) (ha : 1 ≤ a)
    (hab : a * a + b * b = p * n) (hA : inA u v p a b) :
    1 ≤ (taup u v p a b).1 ∧ (taup u v p a b).1 * (taup u v p a b).1 + (taup u v p a b).2 * (taup u v p a b).2 = n
      ∧ sigp u v (taup u v p a b).1 (taup u v p a b).2 = (a, b) := by
  have hpI : (p : Int) = (u : Int) * u + (v : Int) * v := congrArg (fun x : Nat => (x : Int)) hp.symm
  have habI : (a : Int) * a + (b : Int) * b = (p : Int) * n := congrArg (fun x : Nat => (x : Int)) hab
  obtain ⟨⟨s, hs⟩, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := hA
  have hsI : (p : Int) * s = (a : Int) * u + (b : Int) * v := congrArg (fun x : Nat => (x : Int)) hs.symm
  cases Nat.lt_or_ge (b * u) (a * v) with
  | inr hle =>
    -- a v ≤ b u : c = s, d = t1
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add hle
    have H : b * u = a * v + e := by rw [he]; lib_nat
    have hte : e = p * t1 := by rw [← ht1, H, sub_left]
    have HI : (p : Int) * t1 + (a : Int) * v = (b : Int) * u := by
      have h' : ((b * u : Nat) : Int) = ((a * v + p * t1 : Nat) : Int) := congrArg _ (by rw [H, hte])
      show ((p * t1 : Nat) : Int) + ((a * v : Nat) : Int) = ((b * u : Nat) : Int)
      rw [h']; show ((p * t1 : Nat) : Int) + ((a * v : Nat) : Int) = ((a * v : Nat) : Int) + ((p * t1 : Nat) : Int); lib_int
    have key : taup u v p a b = (s, t1) := by
      unfold taup; rw [ble_true hle, hs, ht1, dv_mul hp0, dv_mul hp0]; rfl
    rw [key]
    show 1 ≤ s ∧ s * s + t1 * t1 = n ∧ sigp u v s t1 = (a, b)
    have i1 : u * s = v * t1 + a := cancel_p hp0 (nat_eq (by
      show (p : Int) * ((u : Int) * s) = (p : Int) * ((v : Int) * t1 + a)
      have e1 : (p : Int) * ((u : Int) * s) = (u : Int) * ((p : Int) * s) := by lib_int
      have e2 : (p : Int) * ((v : Int) * t1 + a) = (v : Int) * ((p : Int) * t1 + (a : Int) * v) + (p : Int) * a - (v : Int) * ((a : Int) * v) := by lib_int
      rw [e1, e2, hsI, HI, hpI]; lib_int))
    have i2 : u * t1 + v * s = b := cancel_p hp0 (nat_eq (by
      show (p : Int) * ((u : Int) * t1 + (v : Int) * s) = (p : Int) * b
      have e1 : (p : Int) * ((u : Int) * t1 + (v : Int) * s) = (u : Int) * ((p : Int) * t1 + (a : Int) * v) - (u : Int) * ((a : Int) * v) + (v : Int) * ((p : Int) * s) := by lib_int
      rw [e1, hsI, HI, hpI]; lib_int))
    have i3 : s * s + t1 * t1 = n := cancel_p hp0 (cancel_p hp0 (nat_eq (by
      show (p : Int) * ((p : Int) * ((s : Int) * s + (t1 : Int) * t1)) = (p : Int) * ((p : Int) * n)
      have e1 : (p : Int) * ((p : Int) * ((s : Int) * s + (t1 : Int) * t1))
          = ((p : Int) * s) * ((p : Int) * s) + ((p : Int) * t1 + (a : Int) * v - (a : Int) * v) * ((p : Int) * t1 + (a : Int) * v - (a : Int) * v) := by lib_int
      have e2 : (p : Int) * ((p : Int) * n) = (p : Int) * ((a : Int) * a + (b : Int) * b) := by rw [habI]
      rw [e1, e2, hsI, HI, hpI]; lib_int)))
    have hs1 : 1 ≤ s := pos_of_mul (Nat.le_trans (Nat.mul_le_mul ha hu) (Nat.le_add_right _ _)) hs
    refine ⟨hs1, i3, ?_⟩
    have hlt : v * t1 < u * s := by rw [i1]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left ha _)
    unfold sigp; rw [blt_true hlt, i1, sub_left, i2]; rfl
  | inl hlt =>
    -- b u < a v : c = t2, d = s
    obtain ⟨e, he⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hlt)
    have H : a * v = b * u + e := by rw [he]; lib_nat
    have hte : e = p * t2 := by rw [← ht2, H, sub_left]
    have e0 : 1 ≤ e := by
      cases e with
      | zero => rw [Nat.add_zero] at H; rw [H] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      | succ e' => exact Nat.succ_le_succ (Nat.zero_le e')
    have HI : (p : Int) * t2 + (b : Int) * u = (a : Int) * v := by
      have h' : ((a * v : Nat) : Int) = ((b * u + p * t2 : Nat) : Int) := congrArg _ (by rw [H, hte])
      show ((p * t2 : Nat) : Int) + ((b * u : Nat) : Int) = ((a * v : Nat) : Int)
      rw [h']; show ((p * t2 : Nat) : Int) + ((b * u : Nat) : Int) = ((b * u : Nat) : Int) + ((p * t2 : Nat) : Int); lib_int
    have key : taup u v p a b = (t2, s) := by
      unfold taup; rw [ble_false hlt, hs, ht2, dv_mul hp0, dv_mul hp0]; rfl
    rw [key]
    show 1 ≤ t2 ∧ t2 * t2 + s * s = n ∧ sigp u v t2 s = (a, b)
    have i1 : v * s = u * t2 + b := cancel_p hp0 (nat_eq (by
      show (p : Int) * ((v : Int) * s) = (p : Int) * ((u : Int) * t2 + b)
      have e1 : (p : Int) * ((v : Int) * s) = (v : Int) * ((p : Int) * s) := by lib_int
      have e2 : (p : Int) * ((u : Int) * t2 + b) = (u : Int) * ((p : Int) * t2 + (b : Int) * u) + (p : Int) * b - (u : Int) * ((b : Int) * u) := by lib_int
      rw [e1, e2, hsI, HI, hpI]; lib_int))
    have i2 : u * s + v * t2 = a := cancel_p hp0 (nat_eq (by
      show (p : Int) * ((u : Int) * s + (v : Int) * t2) = (p : Int) * a
      have e1 : (p : Int) * ((u : Int) * s + (v : Int) * t2) = (u : Int) * ((p : Int) * s) + (v : Int) * ((p : Int) * t2 + (b : Int) * u) - (v : Int) * ((b : Int) * u) := by lib_int
      rw [e1, hsI, HI, hpI]; lib_int))
    have i3 : t2 * t2 + s * s = n := cancel_p hp0 (cancel_p hp0 (nat_eq (by
      show (p : Int) * ((p : Int) * ((t2 : Int) * t2 + (s : Int) * s)) = (p : Int) * ((p : Int) * n)
      have e1 : (p : Int) * ((p : Int) * ((t2 : Int) * t2 + (s : Int) * s))
          = ((p : Int) * t2 + (b : Int) * u - (b : Int) * u) * ((p : Int) * t2 + (b : Int) * u - (b : Int) * u) + ((p : Int) * s) * ((p : Int) * s) := by lib_int
      have e2 : (p : Int) * ((p : Int) * n) = (p : Int) * ((a : Int) * a + (b : Int) * b) := by rw [habI]
      rw [e1, e2, hsI, HI, hpI]; lib_int)))
    refine ⟨pos_of_mul e0 hte, i3, ?_⟩
    have hge : u * t2 ≤ v * s := by rw [i1]; exact Nat.le_add_right _ _
    unfold sigp; rw [blt_false hge, i1, sub_left, i2]
    rfl

end LibTwoSqPi

#print axioms LibTwoSqPi.sub_zero_le
#print axioms LibTwoSqPi.sigp_spec
#print axioms LibTwoSqPi.pos_of_mul
#print axioms LibTwoSqPi.taup_spec

#print axioms LibTwoSqPi.nat_eq
#print axioms LibTwoSqPi.dv_mul
#print axioms LibTwoSqPi.cancel_p
