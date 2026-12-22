/-
  lib/acc/AccBBR.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 195 (wall W34a, the upper
  side): the Barrington–Beigel–Rudich count function. With q2 a c = Π_{j<a} (1 + C(c, 2^j)) and
  q3 b c = Π_{j<b} (1 + 2 C(c, 3^j)^2), Lucas (lib/acc/AccLucasC.modB_pp_any) gives q2 ≡ [2^a ∣ c] (mod 2) and
  q3 ≡ [3^b ∣ c] (mod 3), so bb a b c = 3 (1 + q2) + 4 (2 + q3) is ≡ 0 (mod 6) at c = 0 (bb_zero) and ≢ 0 for
  0 < c < 2^a 3^b (bb_ne; the CRT step dvd23 uses only that 2 is invertible modulo 3^b).
    prime1_one, prime1_two, q2, q3, bb, sq3, q2_md, q3_md, md2_of_md6, md3_of_md6, odd3, half, halfs, dvd23,
    q2_c0, q3_c0, bb_zero, bb_ne
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasC
import lib.PrimePow

namespace LibAccBBR
open LibMod LibBinom LibZp LibAccLucasB LibAccLucasC LibAccFermatInd LibAccCRT

theorem prime1_one : Prime1 1 := fun d hd =>
  match d, hd with
  | 0, ⟨c, h⟩ => absurd (h.trans (Nat.zero_mul c)) (by decide)
  | 1, _ => Or.inl rfl
  | 2, _ => Or.inr rfl
  | d + 3, h => absurd (LibPrimePow.le_of_dvd (by decide : 0 < 2) h) (fun h' =>
      Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d)))) h'))))

theorem prime1_two : Prime1 2 := fun d hd =>
  match d, hd with
  | 0, ⟨c, h⟩ => absurd (h.trans (Nat.zero_mul c)) (by decide)
  | 1, _ => Or.inl rfl
  | 2, ⟨c, h⟩ =>
    match c, h with
    | 0, h => absurd h (by decide)
    | 1, h => absurd h (by decide)
    | c + 2, h => absurd (show 3 = 2 * c + 4 from h.trans (by lib_nat))
        (fun e => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
          (Nat.le_trans (Nat.le_add_left 4 (2 * c)) (Nat.le_of_eq e.symm))))))
  | 3, _ => Or.inr rfl
  | d + 4, h => absurd (LibPrimePow.le_of_dvd (by decide : 0 < 3) h) (fun h' =>
      Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))))) h')))))

def q2 (c : Nat) : Nat → Nat
  | 0 => 1
  | a + 1 => q2 c a * (1 + C c (pp 2 a))

def q3 (c : Nat) : Nat → Nat
  | 0 => 1
  | b + 1 => q3 c b * (1 + 2 * (C c (pp 3 b) * C c (pp 3 b)))

def bb (a b c : Nat) : Nat := 3 * (1 + q2 c a) + 4 * (2 + q3 c b)

theorem sq3 (X : Nat) : md 3 (1 + 2 * (X * X)) = md 3 (1 + 2 * (md 3 X * md 3 X)) := by
  have h3 : 0 < 3 := by decide
  rw [← md_add_r h3, ← md_mul_r h3, md_mul h3 X X, md_mul_r h3, md_add_r h3]

theorem q2_md (c : Nat) : ∀ a, md 2 (q2 c a) = (match anyC 2 a c with | false => 1 | true => 0)
  | 0 => rfl
  | a + 1 => by
    have h2 : 0 < 2 := by decide
    show md 2 (q2 c a * (1 + C c (pp 2 a))) =
      (match (anyC 2 a c || (match md 2 (C c (pp 2 a)) with | 0 => false | _ + 1 => true)) with
        | false => 1 | true => 0)
    rw [md_mul h2, q2_md c a, ← md_add_r h2]
    have hl := md_lt h2 (C c (pp 2 a))
    generalize md 2 (C c (pp 2 a)) = r at hl ⊢
    generalize anyC 2 a c = A
    match r, hl with
    | 0, _ => cases A <;> decide
    | 1, _ => cases A <;> decide
    | r + 2, hl => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl)) (Nat.not_succ_le_zero r)

theorem q3_md (c : Nat) : ∀ b, md 3 (q3 c b) = (match anyC 3 b c with | false => 1 | true => 0)
  | 0 => rfl
  | b + 1 => by
    have h3 : 0 < 3 := by decide
    show md 3 (q3 c b * (1 + 2 * (C c (pp 3 b) * C c (pp 3 b)))) =
      (match (anyC 3 b c || (match md 3 (C c (pp 3 b)) with | 0 => false | _ + 1 => true)) with
        | false => 1 | true => 0)
    rw [md_mul h3, q3_md c b, sq3]
    have hl := md_lt h3 (C c (pp 3 b))
    generalize md 3 (C c (pp 3 b)) = r at hl ⊢
    generalize anyC 3 b c = A
    match r, hl with
    | 0, _ => cases A <;> decide
    | 1, _ => cases A <;> decide
    | 2, _ => cases A <;> decide
    | r + 3, hl =>
      exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl))) (Nat.not_succ_le_zero r)

theorem md2_of_md6 (x : Nat) : md 2 x = md 2 (md 6 x) := by
  have e : 6 * dv 6 x + md 6 x = md 6 x + 2 * (3 * dv 6 x) := by
    generalize dv 6 x = q; generalize md 6 x = r; lib_nat
  exact (congrArg (md 2) ((spec 6 x).trans e)).trans (md_add_mul (by decide : 0 < 2) _ _)

theorem md3_of_md6 (x : Nat) : md 3 x = md 3 (md 6 x) := by
  have e : 6 * dv 6 x + md 6 x = md 6 x + 3 * (2 * dv 6 x) := by
    generalize dv 6 x = q; generalize md 6 x = r; lib_nat
  exact (congrArg (md 3) ((spec 6 x).trans e)).trans (md_add_mul (by decide : 0 < 3) _ _)

theorem odd3 : ∀ b, ∃ h, pp 3 b + 1 = 2 * h
  | 0 => ⟨1, rfl⟩
  | b + 1 =>
    match odd3 b with
    | ⟨0, e⟩ => absurd (Nat.le_of_eq e) (Nat.not_succ_le_zero _)
    | ⟨h + 1, e⟩ => ⟨3 * h + 2, by
        have e2 : pp 3 b = 2 * h + 1 := Nat.succ.inj (e.trans (by lib_nat : 2 * (h + 1) = 2 * h + 1 + 1))
        show 3 * pp 3 b + 1 = 2 * (3 * h + 2)
        rw [e2]; lib_nat⟩

/-- 2 is invertible modulo an odd N. -/
theorem half (N h w : Nat) (hN : 0 < N) (e : N + 1 = 2 * h) (hz : md N (2 * w) = 0) : md N w = 0 := by
  have e1 : w + N * w = h * (2 * w) := by
    have t : w + N * w = (N + 1) * w := by lib_nat
    rw [t, e]; lib_nat
  rw [← md_add_mul hN w w, e1, ← md_mul_r hN h (2 * w), hz, Nat.mul_zero]
  exact md_of_lt hN hN

theorem halfs (N h : Nat) (hN : 0 < N) (e : N + 1 = 2 * h) : ∀ a u, md N (pp 2 a * u) = 0 → md N u = 0
  | 0, u, hz => by
    have t : pp 2 0 * u = u := Nat.one_mul u
    rw [t] at hz; exact hz
  | a + 1, u, hz => by
    have t : pp 2 (a + 1) * u = 2 * (pp 2 a * u) := by
      show 2 * pp 2 a * u = 2 * (pp 2 a * u)
      generalize pp 2 a = P; lib_nat
    rw [t] at hz
    exact halfs N h hN e a u (half N h (pp 2 a * u) hN e hz)

/-- **CRT step.** 2^a ∣ c, 3^b ∣ c and c < 2^a 3^b force c = 0. -/
theorem dvd23 (a b c : Nat) (hc : c < pp 2 a * pp 3 b) (h2 : md (pp 2 a) c = 0) (h3 : md (pp 3 b) c = 0) :
    c = 0 := by
  have s := spec (pp 2 a) c
  rw [h2, Nat.add_zero] at s
  generalize dv (pp 2 a) c = u at s
  have hP3 := pp_pos (by decide : 0 < 3) b
  obtain ⟨h, e⟩ := odd3 b
  rw [s] at h3 hc
  have hu : md (pp 3 b) u = 0 := halfs (pp 3 b) h hP3 e a u h3
  have ul : u < pp 3 b :=
    match Nat.lt_or_ge u (pp 3 b) with
    | Or.inl l => l
    | Or.inr g => absurd (Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left (pp 2 a) g)) (Nat.lt_irrefl _)
  have u0 : u = 0 := (md_of_lt hP3 ul).symm.trans hu
  rw [s, u0]; rfl

theorem C0p (p j : Nat) (hp : 0 < p) : C 0 (pp p j) = 0 := by
  have hq := pp_pos hp j
  generalize pp p j = m at hq ⊢
  match m, hq with
  | 0, hq => exact absurd hq (Nat.lt_irrefl 0)
  | _ + 1, _ => rfl

theorem q2_c0 : ∀ a, q2 0 a = 1
  | 0 => rfl
  | a + 1 => by
    show q2 0 a * (1 + C 0 (pp 2 a)) = 1
    rw [q2_c0 a, C0p 2 a (by decide)]

theorem q3_c0 : ∀ b, q3 0 b = 1
  | 0 => rfl
  | b + 1 => by
    show q3 0 b * (1 + 2 * (C 0 (pp 3 b) * C 0 (pp 3 b))) = 1
    rw [q3_c0 b, C0p 3 b (by decide)]

/-- **bb vanishes mod 6 at c = 0.** -/
theorem bb_zero (a b : Nat) : md 6 (bb a b 0) = 0 := by
  show md 6 (3 * (1 + q2 0 a) + 4 * (2 + q3 0 b)) = 0
  rw [q2_c0, q3_c0]; decide

/-- **bb does not vanish mod 6 for 0 < c < 2^a 3^b.** -/
theorem bb_ne (a b c : Nat) (h0 : 0 < c) (hc : c < pp 2 a * pp 3 b) : md 6 (bb a b c) ≠ 0 := by
  intro hz
  have h2 : 0 < 2 := by decide
  have h3 : 0 < 3 := by decide
  have z2 : md 2 (bb a b c) = 0 := by rw [md2_of_md6, hz]; rfl
  have z3 : md 3 (bb a b c) = 0 := by rw [md3_of_md6, hz]; rfl
  have d2 : md (pp 2 a) c = 0 := by
    match e : anyC 2 a c with
    | false => exact modB_zero ((modB_pp_any prime1_one a c).trans e)
    | true =>
      have hq : md 2 (q2 c a) = 0 := by rw [q2_md, e]
      have ee : 3 * (1 + q2 c a) + 4 * (2 + q3 c b) = (1 + q2 c a) + 2 * ((1 + q2 c a) + 2 * (2 + q3 c b)) := by
        generalize q2 c a = X; generalize q3 c b = Y; lib_nat
      have t : md 2 (bb a b c) = 1 := by
        show md 2 (3 * (1 + q2 c a) + 4 * (2 + q3 c b)) = 1
        rw [ee, md_add_mul h2, ← md_add_r h2, hq]; rfl
      rw [z2] at t; exact Nat.noConfusion t
  have d3 : md (pp 3 b) c = 0 := by
    match e : anyC 3 b c with
    | false => exact modB_zero ((modB_pp_any prime1_two b c).trans e)
    | true =>
      have hq : md 3 (q3 c b) = 0 := by rw [q3_md, e]
      have ee : 3 * (1 + q2 c a) + 4 * (2 + q3 c b) = (2 + q3 c b) + 3 * ((1 + q2 c a) + (2 + q3 c b)) := by
        generalize q2 c a = X; generalize q3 c b = Y; lib_nat
      have t : md 3 (bb a b c) = 2 := by
        show md 3 (3 * (1 + q2 c a) + 4 * (2 + q3 c b)) = 2
        rw [ee, md_add_mul h3, ← md_add_r h3, hq]; rfl
      rw [z3] at t; exact Nat.noConfusion t
  have c0 := dvd23 a b c hc d2 d3
  rw [c0] at h0; exact Nat.lt_irrefl 0 h0

end LibAccBBR

#print axioms LibAccBBR.prime1_one
#print axioms LibAccBBR.prime1_two
#print axioms LibAccBBR.sq3
#print axioms LibAccBBR.q2_md
#print axioms LibAccBBR.q3_md
#print axioms LibAccBBR.md2_of_md6
#print axioms LibAccBBR.md3_of_md6
#print axioms LibAccBBR.odd3
#print axioms LibAccBBR.half
#print axioms LibAccBBR.halfs
#print axioms LibAccBBR.dvd23
#print axioms LibAccBBR.C0p
#print axioms LibAccBBR.q2_c0
#print axioms LibAccBBR.q3_c0
#print axioms LibAccBBR.bb_zero
#print axioms LibAccBBR.bb_ne
