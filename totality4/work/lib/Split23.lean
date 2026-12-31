/-
  lib/Split23.lean — T46 shared library (G1576, discriminant −23, class number 3): primes p dividing t² + t + 6 are
  represented by f₀ = x² + xy + 6y² or by f₁ = 2x² + xy + 3y² (f₁′ = 2x² − xy + 3y² is f₁(x, −y)).

    d2_0, d3_0      f₀(a, b) = 2N ⇒ f₁ = N;  f₀(a, b) = 3N ⇒ f₁ = N        (2 = f₁(1, 0), 3 = f₁(0, 1) split)
    d2_1, d3_1      f₁(a, b) = 2N or 3N ⇒ f₀ = N or f₁ = N
    inert0          residue table mod q ⇒ (q ∣ f₀(x, y) ⇒ q ∣ x, q ∣ y)     (q = 5, 7)
    rep_of_root23   p prime, p ∣ t² + t + 6 ⇒ p = f₀(u, v) or p = f₁(u, v)   (Thue: f₀(a, b) = kp, k ≤ 7)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split88
import lib.Split35

namespace LibSplit23
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11

def f0 (x y : Int) : Int := x * x + x * y + 6 * (y * y)
def f1 (x y : Int) : Int := 2 * (x * x) + x * y + 3 * (y * y)

theorem P2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem d2_0 {a b N : Int} (h : f0 a b = 2 * N) : ∃ u v : Int, f1 u v = N := by
  have hd : IDv ((2 : Nat) : Int) (a * (a + b)) := ⟨N - 3 * (b * b), by
    show a * (a + b) = 2 * (N - 3 * (b * b))
    rw [show a * (a + b) = f0 a b - 6 * (b * b) by unfold f0; lib_int, h]; lib_int⟩
  cases euclid_int P2.2 hd with
  | inl h' =>
    obtain ⟨c, hc⟩ := h'
    refine ⟨c, b, cancel_int (p := 2) (by decide) ?_⟩
    rw [← h, show a = 2 * c from hc]; unfold f0 f1; lib_int
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    refine ⟨c, -b, cancel_int (p := 2) (by decide) ?_⟩
    rw [← h, show a = 2 * c - b by rw [← show a + b = 2 * c from hc]; lib_int]; unfold f0 f1; lib_int

theorem d3_0 {a b N : Int} (h : f0 a b = 3 * N) : ∃ u v : Int, f1 u v = N := by
  have hd : IDv ((3 : Nat) : Int) (a * (a + b)) := ⟨N - 2 * (b * b), by
    show a * (a + b) = 3 * (N - 2 * (b * b))
    rw [show a * (a + b) = f0 a b - 6 * (b * b) by unfold f0; lib_int, h]; lib_int⟩
  cases euclid_int P3.2 hd with
  | inl h' =>
    obtain ⟨c, hc⟩ := h'
    refine ⟨b, c, cancel_int (p := 3) (by decide) ?_⟩
    rw [← h, show a = 3 * c from hc]; unfold f0 f1; lib_int
  | inr h' =>
    obtain ⟨c, hc⟩ := h'
    refine ⟨b, -c, cancel_int (p := 3) (by decide) ?_⟩
    rw [← h, show a = 3 * c - b by rw [← show a + b = 3 * c from hc]; lib_int]; unfold f0 f1; lib_int

theorem d2_1 {a b N : Int} (h : f1 a b = 2 * N) : ∃ u v : Int, f0 u v = N ∨ f1 u v = N := by
  have hd : IDv ((2 : Nat) : Int) (b * (a + b)) := ⟨N - a * a - b * b, by
    show b * (a + b) = 2 * (N - a * a - b * b)
    rw [show b * (a + b) = f1 a b - 2 * (a * a) - 2 * (b * b) by unfold f1; lib_int, h]; lib_int⟩
  cases euclid_int P2.2 hd with
  | inl h' =>
    obtain ⟨d, hd'⟩ := h'
    refine ⟨a, d, Or.inl (cancel_int (p := 2) (by decide) ?_)⟩
    rw [← h, show b = 2 * d from hd']; unfold f0 f1; lib_int
  | inr h' =>
    obtain ⟨e, he⟩ := h'
    refine ⟨e - a, e, Or.inr (cancel_int (p := 2) (by decide) ?_)⟩
    rw [← h, show b = 2 * e - a by rw [← show a + b = 2 * e from he]; lib_int]; unfold f1; lib_int

theorem d3_1 {a b N : Int} (h : f1 a b = 3 * N) : ∃ u v : Int, f0 u v = N ∨ f1 u v = N := by
  have hd : IDv ((3 : Nat) : Int) (a * (2 * a + b)) := ⟨N - b * b, by
    show a * (2 * a + b) = 3 * (N - b * b)
    rw [show a * (2 * a + b) = f1 a b - 3 * (b * b) by unfold f1; lib_int, h]; lib_int⟩
  cases euclid_int P3.2 hd with
  | inl h' =>
    obtain ⟨c, hc⟩ := h'
    refine ⟨b, c, Or.inl (cancel_int (p := 3) (by decide) ?_)⟩
    rw [← h, show a = 3 * c from hc]; unfold f0 f1; lib_int
  | inr h' =>
    obtain ⟨e, he⟩ := h'
    refine ⟨a - 2 * e, e - a, Or.inr (cancel_int (p := 3) (by decide) ?_)⟩
    rw [← h, show b = 3 * e - 2 * a by rw [← show 2 * a + b = 3 * e from he]; lib_int]; unfold f1; lib_int

def g0N (a b : Nat) : Nat := a * a + a * b + 6 * (b * b)

def tab0 (q : Nat) : Bool := allB q (fun r => allB q (fun s => !(Nat.beq (md q (g0N r s)) 0) || (Nat.beq r 0 && Nat.beq s 0)))

set_option maxRecDepth 100000 in
theorem tab5 : tab0 5 = true := by decide
set_option maxRecDepth 100000 in
theorem tab7 : tab0 7 = true := by decide

theorem cast_g0N (r s : Nat) : ((g0N r s : Nat) : Int) = f0 (r : Int) (s : Int) := by
  show ((r * r : Nat) : Int) + ((r * s : Nat) : Int) + 6 * ((s * s : Nat) : Int) = _
  unfold f0; rw [LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul']

/-- **Inert primes from a residue table.** -/
theorem inert0 (q : Nat) (hq : 0 < q) (tab : tab0 q = true) {x y : Int} (h : IDv (q : Int) (f0 x y)) :
    IDv (q : Int) x ∧ IDv (q : Int) y := by
  obtain ⟨r, A, hr, hx⟩ := LibComp35.resN hq x
  obtain ⟨s, B, hs, hy⟩ := LibComp35.resN hq y
  have hd : IDv (q : Int) ((g0N r s : Nat) : Int) := by
    rw [cast_g0N]
    refine idv_eq (idv_lin h (idv_self (q : Int)) 1
      (-(2 * ((r : Int) * A) + (q : Int) * (A * A) + ((r : Int) * B + (s : Int) * A + (q : Int) * (A * B)) + 6 * (2 * ((s : Int) * B) + (q : Int) * (B * B))))) ?_
    rw [hx, hy]; unfold f0; lib_int
  have h0 : md q (g0N r s) = 0 := md_zero_of_dvd hq (idv_natAbs hd)
  have t := allB_spec _ _ (allB_spec _ _ tab r hr) s hs
  have t' : (Nat.beq r 0 && Nat.beq s 0) = true := by
    have t2 : (!(Nat.beq (md q (g0N r s)) 0) || (Nat.beq r 0 && Nat.beq s 0)) = true := t
    rw [h0] at t2; exact t2
  obtain ⟨e1, e2⟩ := LibTwoSqPiQ.and_split t'
  have r0 := Nat.eq_of_beq_eq_true e1
  have s0 := Nat.eq_of_beq_eq_true e2
  refine ⟨⟨A, ?_⟩, ⟨B, ?_⟩⟩
  · rw [hx, r0]; show (0 : Int) + (q : Int) * A = (q : Int) * A; lib_int
  · rw [hy, s0]; show (0 : Int) + (q : Int) * B = (q : Int) * B; lib_int

theorem contra0 (q : Nat) (hQ : LibPrimePow.Prime q) (tab : tab0 q = true) {p : Nat} (hqp : ¬ q ∣ p)
    {a b : Int} (h : f0 a b = (p : Int) * (q : Int)) : False := by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := inert0 q hq0 tab (⟨(p : Int), by rw [h]; lib_int⟩ : IDv (q : Int) (f0 a b))
  have e : (q : Int) * ((q : Int) * f0 c d) = (q : Int) * (p : Int) := by
    rw [show (q : Int) * ((q : Int) * f0 c d) = f0 a b by rw [hc, hd]; unfold f0; lib_int, h]; lib_int
  have e2 := cancel_int (natCast_ne hq0) e
  exact hqp (idv_natAbs (⟨f0 c d, e2.symm⟩ : IDv (q : Int) (p : Int)))

theorem not_dvd_root (q : Nat) (hQ : LibPrimePow.Prime q) (tab : tab0 q = true) {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 6)) : ¬ q ∣ p := fun hd => by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  have e := LibSplit88.prime_eq hP hQ hd
  subst e
  obtain ⟨_, h1⟩ := inert0 p hq0 tab (show IDv (p : Int) (f0 (t : Int) 1) from idv_eq ht (by unfold f0; lib_int))
  have := LibGcd.dvd_one' (idv_natAbs h1)
  rw [this] at hP; exact Nat.lt_irrefl 1 hP.1

theorem lt_8 {p k : Nat} (h : p * k < p * 8) : k < 8 := by
  cases Nat.lt_or_ge k 8 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

/-- **Split primes.** p prime, p ∣ t² + t + 6 ⇒ p = f₀(u, v) or p = f₁(u, v). -/
theorem rep_of_root23 {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 6)) : ∃ u v : Int, f0 u v = (p : Int) ∨ f1 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have n5 := not_dvd_root 5 P5 tab5 hP t ht
  have n7 := not_dvd_root 7 P7 tab7 hP t ht
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (f0 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by unfold f0; lib_int)
  have i4 : 4 * f0 a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + 23 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + 23 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold f0; lib_int
  obtain ⟨M, hM⟩ := LibSplit11.nat_of_four i4
  rw [hM] at i4 hN
  have n4 := Int.ofNat.inj i4
  have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int) = ((3 * (a.natAbs * a.natAbs) + 13 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int) = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + 13 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold f0; lib_int
  have n2 := Int.ofNat.inj i2
  have hsp : s * s < p := by
    cases Nat.lt_or_ge (s * s) p with
    | inl h => exact h
    | inr h =>
      exfalso
      have e : s * s = p := Nat.le_antisymm hs.1 h
      cases hP.2 s ⟨s, e.symm⟩ with
      | inl h1 => rw [h1] at e; rw [← e] at hP; exact Nat.lt_irrefl 1 hP.1
      | inr h1 =>
        rw [h1] at e
        have : p = 1 := Nat.eq_of_mul_eq_mul_left hp0 (by rw [e]; lib_nat)
        rw [this] at hP; exact Nat.lt_irrefl 1 hP.1
  have hM8 : M < p * 8 := by
    have b1 : 2 * M ≤ 16 * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
      rw [n2, show 16 * (s * s) = 3 * (s * s) + 13 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left 13 (Nat.mul_le_mul hb hb)))
    have b2 : 2 * M < 2 * (p * 8) := Nat.lt_of_le_of_lt b1 (by
      rw [show 2 * (p * 8) = 16 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
    cases Nat.lt_or_ge M (p * 8) with
    | inl h => exact h
    | inr h => exact absurd (Nat.lt_of_lt_of_le b2 (Nat.mul_le_mul_left 2 h)) (Nat.lt_irrefl _)
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have z : (4 * 0 : Nat) = 0 := rfl
      rw [z] at n4
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w =>
          rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + 23 * (w + 1)
            = ((2 * a + b).natAbs * (2 * a + b).natAbs + 23 * w + 22) + 1 by lib_nat] at n4
          exact Nat.noConfusion n4
      have b0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + 23 * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
      have a0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ n4.symm)
      rw [b0] at a0 hne
      have : a = 0 := by
        have h2a : (2 : Int) * a = 0 := by rw [← a0]; lib_int
        cases LibInt.int_noZD 2 a h2a with
        | inl h => exact absurd h (natCast_ne (p := 2) (by decide))
        | inr h => exact h
      cases hne with
      | inl h => exact h this
      | inr h => exact h rfl
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk8 : k < 8 := lt_8 (by rw [← show M = p * k from hk]; exact hM8)
  have hMk : f0 a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
  match k, hk8, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : f0 a b = (p : Int) * 1 := h1
    exact ⟨a, b, Or.inl (by rw [h1]; lib_int)⟩
  | 2, _, h' =>
    have h' : f0 a b = (p : Int) * 2 := h'
    obtain ⟨u, v, e⟩ := d2_0 (N := (p : Int)) (by rw [h']; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 3, _, h' =>
    have h' : f0 a b = (p : Int) * 3 := h'
    obtain ⟨u, v, e⟩ := d3_0 (N := (p : Int)) (by rw [h']; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 4, _, h' =>
    have h' : f0 a b = (p : Int) * 4 := h'
    obtain ⟨u, v, e⟩ := d2_0 (N := 2 * (p : Int)) (by rw [h']; lib_int)
    exact d2_1 e
  | 5, _, h' => exact absurd (contra0 5 P5 tab5 n5 (show f0 a b = (p : Int) * ((5 : Nat) : Int) from h')) id
  | 6, _, h' =>
    have h' : f0 a b = (p : Int) * 6 := h'
    obtain ⟨u, v, e⟩ := d2_0 (N := 3 * (p : Int)) (by rw [h']; lib_int)
    exact d3_1 e
  | 7, _, h' => exact absurd (contra0 7 P7 tab7 n7 (show f0 a b = (p : Int) * ((7 : Nat) : Int) from h')) id
  | k + 8, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 k) h'))

end LibSplit23

#print axioms LibSplit23.d2_0
#print axioms LibSplit23.d3_0
#print axioms LibSplit23.d2_1
#print axioms LibSplit23.d3_1
#print axioms LibSplit23.inert0
#print axioms LibSplit23.rep_of_root23

#print axioms LibSplit23.P2
#print axioms LibSplit23.P3
#print axioms LibSplit23.P5
#print axioms LibSplit23.P7
#print axioms LibSplit23.tab5
#print axioms LibSplit23.tab7
#print axioms LibSplit23.cast_g0N
#print axioms LibSplit23.contra0
#print axioms LibSplit23.not_dvd_root
#print axioms LibSplit23.lt_8
