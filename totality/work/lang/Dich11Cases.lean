/-
  lang/Dich11Cases — T51 / G4 (b1) at all n, step (d3) of the split/inert dichotomy for ℤ[θ], θ = (1 + √−11)/2:
  from 4 j p = A² + 11B² (the Thue-grid value, 4N = (2X + Y)² + 11Y²) with j ∈ {1, 2, 3, 4} and p odd,
  **p is a norm** N(x + yθ) = x² + xy + 3y² = p:
    rep_of_four   4n = A² + 11B² ⇒ n is a norm  (A ≡ B mod 2 is forced)
    two_absurd    j = 2 is impossible for odd p
    four_case     j = 4 ⇒ A, B even and j = 1 applies
    three_case    j = 3 ⇒ A ≡ ±B (mod 3), and dividing by an element of norm 3 gives p as a norm
  Lean 4 core only, proofs by hand (lib_nat, lib_int, parity Booleans from QRChain, residues mod 3 by rfl), no axioms.
-/
import QRChain
import lang.ZMod
import lang.Thue
import lang.HeckeInert
import lib.Semi
import lib.IntRing

namespace Dich11Cases

open FTAChain QRChain ZMod

def F (x y : Int) : Int := x * x + x * y + 3 * (y * y)

def Rep (n : Nat) : Prop := ∃ x y : Int, F x y = Int.ofNat n

theorem rep_nat (x y n : Nat) (h : x * x + x * y + 3 * (y * y) = n) : Rep n :=
  ⟨Int.ofNat x, Int.ofNat y, by rw [← h]; all_goals rfl⟩

theorem par_ev (a : Nat) : par (a * a + a) = false := by
  rw [par_add, par_mul]; cases par a <;> rfl

theorem par_eq_of (A B : Nat) (hp : par (A * A + 11 * (B * B)) = false) : par A = par B := by
  rw [par_add, par_mul A A, par_mul 11 (B * B), par_mul B B] at hp
  revert hp
  show bx (par A && par A) (true && (par B && par B)) = false → par A = par B
  cases par A <;> cases par B <;> intro hh <;> first | rfl | exact Bool.noConfusion hh

theorem same_par (A B n : Nat) (h : A * A + 11 * (B * B) = 4 * n) : par A = par B :=
  par_eq_of A B (by rw [h, par_mul]; all_goals rfl)

theorem par_eq_split (A B : Nat) (h : par A = par B) : ∃ c, A = B + (c + c) ∨ B = A + (c + c) := by
  cases hA : par A with
  | false =>
    have hB : par B = false := h ▸ hA
    obtain ⟨a, ea⟩ := (par_split A).1 hA
    obtain ⟨b, eb⟩ := (par_split B).1 hB
    obtain ⟨u, hu⟩ := Thue.dist_exists a b
    refine ⟨u, ?_⟩
    rcases hu with e | e
    · left; rw [ea, eb, e]; lib_nat
    · right; rw [ea, eb, e]; lib_nat
  | true =>
    have hB : par B = true := h ▸ hA
    obtain ⟨a, ea⟩ := (par_split A).2 hA
    obtain ⟨b, eb⟩ := (par_split B).2 hB
    obtain ⟨u, hu⟩ := Thue.dist_exists a b
    refine ⟨u, ?_⟩
    rcases hu with e | e
    · left; rw [ea, eb, e]; lib_nat
    · right; rw [ea, eb, e]; lib_nat

theorem key_neg (a c : Int) : F (-(a + c)) (a + (c + c)) = 3 * (a * a) + 11 * (a * c) + 11 * (c * c) := by
  unfold F; lib_int

theorem rep_of_four (A B n : Nat) (h : A * A + 11 * (B * B) = 4 * n) : Rep n := by
  obtain ⟨c, hc⟩ := par_eq_split A B (same_par A B n h)
  rcases hc with e | e
  · apply rep_nat c B n
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 from Nat.succ_pos 3)
    rw [← h, e]; lib_nat
  · have hn : 3 * (A * A) + 11 * (A * c) + 11 * (c * c) = n := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 from Nat.succ_pos 3)
      rw [← h, e]; lib_nat
    refine ⟨-(Int.ofNat A + Int.ofNat c), Int.ofNat A + (Int.ofNat c + Int.ofNat c), ?_⟩
    rw [key_neg, ← hn]
    all_goals rfl

theorem half (A B n : Nat) (h : A * A + 11 * (B * B) = 4 * n) :
    (∃ a b, a * a + 11 * (b * b) = n) ∨ par n = true := by
  have hp := same_par A B n h
  cases hA : par A with
  | false =>
    have hB : par B = false := hp ▸ hA
    obtain ⟨a, ea⟩ := (par_split A).1 hA
    obtain ⟨b, eb⟩ := (par_split B).1 hB
    left
    refine ⟨a, b, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 from Nat.succ_pos 3)
    rw [← h, ea, eb]; lib_nat
  | true =>
    have hB : par B = true := hp ▸ hA
    obtain ⟨a, ea⟩ := (par_split A).2 hA
    obtain ⟨b, eb⟩ := (par_split B).2 hB
    right
    have hn : (a * a + a) + (11 * (b * b + b) + 3) = n := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 from Nat.succ_pos 3)
      rw [← h, ea, eb]; lib_nat
    rw [← hn, par_add, par_ev, par_add, par_mul, par_ev]
    all_goals rfl

theorem even_of (a b x : Nat) (h : a * a + 11 * (b * b) = x + x) : ∃ y, x = y + y := by
  have hp := par_eq_of a b (by rw [h]; exact par_double x)
  cases ha : par a with
  | false =>
    have hb : par b = false := hp ▸ ha
    obtain ⟨c, ec⟩ := (par_split a).1 ha
    obtain ⟨d, ed⟩ := (par_split b).1 hb
    refine ⟨c * c + 11 * (d * d), ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 from Nat.succ_pos 1)
    rw [show 2 * x = x + x by lib_nat, ← h, ec, ed]; lib_nat
  | true =>
    have hb : par b = true := hp ▸ ha
    obtain ⟨c, ec⟩ := (par_split a).2 ha
    obtain ⟨d, ed⟩ := (par_split b).2 hb
    refine ⟨c * c + c + 11 * (d * d) + 11 * d + 3, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 from Nat.succ_pos 1)
    rw [show 2 * x = x + x by lib_nat, ← h, ec, ed]; lib_nat

theorem two_absurd (A B p : Nat) (hodd : par p = true) (h : A * A + 11 * (B * B) = 4 * (2 * p)) : False := by
  rcases half A B (2 * p) h with ⟨a, b, hab⟩ | hpar
  · obtain ⟨y, hy⟩ := even_of a b p (hab.trans (by lib_nat))
    rw [hy, par_double] at hodd
    exact Bool.noConfusion hodd
  · rw [par_mul] at hpar
    exact Bool.noConfusion hpar

theorem four_case (A B p : Nat) (h : A * A + 11 * (B * B) = 4 * (4 * p)) : Rep p := by
  rcases half A B (4 * p) h with ⟨a, b, hab⟩ | hpar
  · exact rep_of_four a b p hab
  · rw [par_mul] at hpar
    exact absurd hpar (fun e => Bool.noConfusion e)

theorem res3 : ∀ r s : Nat, r < 2 + 1 → s < 2 + 1 → md 2 (r * r + 11 * (s * s)) = 0 → r = s ∨ r + s = 3
  | 0, 0, _, _, _ => Or.inl rfl
  | 0, 1, _, _, h => absurd ((rfl : (2 : Nat) = md 2 (0 * 0 + 11 * (1 * 1))).trans h) (fun e => Nat.noConfusion e)
  | 0, 2, _, _, h => absurd ((rfl : (2 : Nat) = md 2 (0 * 0 + 11 * (2 * 2))).trans h) (fun e => Nat.noConfusion e)
  | 1, 0, _, _, h => absurd ((rfl : (1 : Nat) = md 2 (1 * 1 + 11 * (0 * 0))).trans h) (fun e => Nat.noConfusion e)
  | 1, 1, _, _, _ => Or.inl rfl
  | 1, 2, _, _, _ => Or.inr rfl
  | 2, 0, _, _, h => absurd ((rfl : (1 : Nat) = md 2 (2 * 2 + 11 * (0 * 0))).trans h) (fun e => Nat.noConfusion e)
  | 2, 1, _, _, _ => Or.inr rfl
  | 2, 2, _, _, _ => Or.inl rfl
  | r + 3, _, hr, _, _ => absurd hr (Nat.not_lt_of_le (Nat.le_add_left 3 r))
  | _, s + 3, _, hs, _ => absurd hs (Nat.not_lt_of_le (Nat.le_add_left 3 s))

theorem par3 (d : Nat) (h : par (3 * d) = false) : ∃ e, d = e + e := by
  rw [par_mul] at h
  have hd : par d = false := by
    revert h
    show (true && par d) = false → par d = false
    cases par d <;> intro hh <;> first | rfl | exact Bool.noConfusion hh
  exact (par_split d).1 hd

theorem par_shift (B d : Nat) (h : par (B + 3 * d) = par B) : ∃ e, d = e + e := by
  rw [par_add, par_mul] at h
  have hd : par d = false := by
    revert h
    show bx (par B) (true && par d) = par B → par d = false
    cases par B <;> cases par d <;> intro hh <;> first | rfl | exact Bool.noConfusion hh
  exact (par_split d).1 hd

theorem sum_case (a b e P : Int) (hs : a + b = 6 * e) (hN : a * a + 11 * (b * b) = 12 * P) :
    F (a - 5 * e) (-e) = P := by
  have hb : b = 6 * e - a := by rw [← hs]; lib_int
  have k : 12 * F (a - 5 * e) (-e) = 12 * P := by
    rw [← hN, hb]; unfold F; lib_int
  have k' : F (a - 5 * e) (-e) * 12 = P * 12 := by
    have t1 : F (a - 5 * e) (-e) * 12 = 12 * F (a - 5 * e) (-e) := by lib_int
    have t2 : P * 12 = 12 * P := by lib_int
    rw [t1, t2]; exact k
  exact HeckeInert.int_cancel' _ _ 11 k'

theorem three_case (A B p : Nat) (h : A * A + 11 * (B * B) = 4 * (3 * p)) : Rep p := by
  have hpar := same_par A B (3 * p) h
  obtain ⟨qa, ea⟩ := md_spec 2 A
  obtain ⟨qb, eb⟩ := md_spec 2 B
  have hr := md_lt 2 A
  have hs := md_lt 2 B
  generalize md 2 A = r at ea hr
  generalize md 2 B = s at eb hs
  have h0 : md 2 (r * r + 11 * (s * s)) = 0 := by
    have e1 : A * A + 11 * (B * B) = (r * r + 11 * (s * s))
        + (2 * r * qa + 3 * (qa * qa) + 11 * (2 * s * qb + 3 * (qb * qb))) * (2 + 1) := by
      rw [ea, eb]; lib_nat
    have e2 : 4 * (3 * p) = 0 + (4 * p) * (2 + 1) := by lib_nat
    have hm := md_add_mul 2 (r * r + 11 * (s * s)) (2 * r * qa + 3 * (qa * qa) + 11 * (2 * s * qb + 3 * (qb * qb)))
    rw [← e1, h, e2, md_add_mul 2 0 (4 * p)] at hm
    exact hm.symm
  have h12 : A * A + 11 * (B * B) = 12 * p := h.trans (by lib_nat)
  rcases res3 r s hr hs h0 with ers | ers
  · subst ers
    obtain ⟨d, hd⟩ := Thue.dist_exists qa qb
    rcases hd with e | e
    · have hAB : A = B + 3 * d := by rw [ea, eb, e]; lib_nat
      rw [hAB] at hpar
      obtain ⟨f, hf⟩ := par_shift B d hpar
      apply rep_nat B f p
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 12 from Nat.succ_pos 11)
      rw [← h12, hAB, hf]; lib_nat
    · have hBA : B = A + 3 * d := by rw [ea, eb, e]; lib_nat
      rw [hBA] at hpar
      obtain ⟨f, hf⟩ := par_shift A d hpar.symm
      apply rep_nat (A + 5 * f) f p
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 12 from Nat.succ_pos 11)
      rw [← h12, hBA, hf]; lib_nat
  · have hsum0 : A + B = (r + s) + (qa + qb) * (2 + 1) := by rw [ea, eb]; lib_nat
    rw [ers] at hsum0
    have hsum : A + B = 3 * (1 + qa + qb) := hsum0.trans (by lib_nat)
    have hp0 : par (3 * (1 + qa + qb)) = false := by
      rw [← hsum, par_add, hpar]; cases par B <;> rfl
    obtain ⟨f, hf⟩ := par3 _ hp0
    have hs6 : A + B = 6 * f := by rw [hsum, hf]; lib_nat
    refine ⟨Int.ofNat A - 5 * Int.ofNat f, -Int.ofNat f, ?_⟩
    exact sum_case (Int.ofNat A) (Int.ofNat B) (Int.ofNat f) (Int.ofNat p)
      (congrArg Int.ofNat hs6) (congrArg Int.ofNat h12)

theorem dich_cases (A B p : Nat) (hodd : par p = true)
    (h : A * A + 11 * (B * B) = 4 * (1 * p) ∨ A * A + 11 * (B * B) = 4 * (2 * p)
      ∨ A * A + 11 * (B * B) = 4 * (3 * p) ∨ A * A + 11 * (B * B) = 4 * (4 * p)) : Rep p := by
  rcases h with h | h | h | h
  · exact rep_of_four A B p (h.trans (by lib_nat))
  · exact absurd (two_absurd A B p hodd h) (fun x => x)
  · exact three_case A B p h
  · exact four_case A B p h

end Dich11Cases

#print axioms Dich11Cases.rep_nat
#print axioms Dich11Cases.par_ev
#print axioms Dich11Cases.par_eq_of
#print axioms Dich11Cases.same_par
#print axioms Dich11Cases.par_eq_split
#print axioms Dich11Cases.key_neg
#print axioms Dich11Cases.rep_of_four
#print axioms Dich11Cases.half
#print axioms Dich11Cases.even_of
#print axioms Dich11Cases.two_absurd
#print axioms Dich11Cases.four_case
#print axioms Dich11Cases.res3
#print axioms Dich11Cases.par3
#print axioms Dich11Cases.par_shift
#print axioms Dich11Cases.sum_case
#print axioms Dich11Cases.three_case
#print axioms Dich11Cases.dich_cases
