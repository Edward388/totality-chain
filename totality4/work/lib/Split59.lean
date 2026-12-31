/-
  lib/Split59.lean — T46 shared library (G1588c, discriminant −59, class number 3): primes p dividing t² + t + 15
  are represented by f₀ = x² + xy + 15y² or f_Q = 3x² + xy + 5y².  Thue: f₀(a, b) = kp, k ≤ 16;
  2, 11, 13 inert (tables), 3, 5, 7 split (descents from the packages of Pair59 / PairQd).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair59
import lib.FormDesc
import lib.Split88

namespace LibSplit59
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibFormRel LibFormRel3 LibPairQd LibPair59

def f0 (x y : Int) : Int := x * x + x * y + 15 * (y * y)
def f1 (x y : Int) : Int := 3 * (x * x) + x * y + 5 * (y * y)

def g0N (a b : Nat) : Nat := a * a + a * b + 15 * (b * b)

def tab0 (q : Nat) : Bool := allB q (fun r => allB q (fun s => !(Nat.beq (md q (g0N r s)) 0) || (Nat.beq r 0 && Nat.beq s 0)))

set_option maxRecDepth 100000 in
theorem tab2 : tab0 2 = true := by decide
set_option maxRecDepth 100000 in
theorem tab11 : tab0 11 = true := by decide
set_option maxRecDepth 100000 in
theorem tab13 : tab0 13 = true := by decide

theorem cast_g0N (r s : Nat) : ((g0N r s : Nat) : Int) = f0 (r : Int) (s : Int) := by
  show ((r * r : Nat) : Int) + ((r * s : Nat) : Int) + 15 * ((s * s : Nat) : Int) = _
  unfold f0; rw [LibGenus20.cast_mul', LibGenus20.cast_mul', LibGenus20.cast_mul']

/-- **Inert primes from a residue table.** -/
theorem inert0 (q : Nat) (hq : 0 < q) (tab : tab0 q = true) {x y : Int} (h : IDv (q : Int) (f0 x y)) :
    IDv (q : Int) x ∧ IDv (q : Int) y := by
  obtain ⟨r, A, hr, hx⟩ := LibComp35.resN hq x
  obtain ⟨s, B, hs, hy⟩ := LibComp35.resN hq y
  have hd : IDv (q : Int) ((g0N r s : Nat) : Int) := by
    rw [cast_g0N]
    refine idv_eq (idv_lin h (idv_self (q : Int)) 1
      (-(2 * ((r : Int) * A) + (q : Int) * (A * A) + ((r : Int) * B + (s : Int) * A + (q : Int) * (A * B)) + 15 * (2 * ((s : Int) * B) + (q : Int) * (B * B))))) ?_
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
    (kk : Nat) (hkk : ¬ q ∣ kk) {a b : Int} (h : f0 a b = (p : Int) * ((q : Int) * (kk : Int))) : False := by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := inert0 q hq0 tab (⟨(p : Int) * (kk : Int), by rw [h]; lib_int⟩ : IDv (q : Int) (f0 a b))
  have e : (q : Int) * ((q : Int) * f0 c d) = (q : Int) * ((p : Int) * (kk : Int)) := by
    rw [show (q : Int) * ((q : Int) * f0 c d) = f0 a b by rw [hc, hd]; unfold f0; lib_int, h]; lib_int
  have e2 := cancel_int (natCast_ne hq0) e
  cases euclid_int hQ.2 (⟨f0 c d, e2.symm⟩ : IDv (q : Int) ((p : Int) * (kk : Int))) with
  | inl h' => exact hqp (idv_natAbs h')
  | inr h' => exact hkk (idv_natAbs h')

theorem sq_down (q : Nat) (hQ : LibPrimePow.Prime q) (tab : tab0 q = true) {p : Nat} (kk : Int) {a b : Int}
    (h : f0 a b = (p : Int) * ((q : Int) * (q : Int) * kk)) : ∃ c d : Int, f0 c d = (p : Int) * kk := by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := inert0 q hq0 tab (⟨(p : Int) * ((q : Int) * kk), by rw [h]; lib_int⟩ : IDv (q : Int) (f0 a b))
  refine ⟨c, d, ?_⟩
  have e : ((q : Int) * (q : Int)) * f0 c d = ((q : Int) * (q : Int)) * ((p : Int) * kk) := by
    rw [show ((q : Int) * (q : Int)) * f0 c d = f0 a b by rw [hc, hd]; unfold f0; lib_int, h]; lib_int
  exact cancel_int (show (q : Int) * (q : Int) ≠ 0 from natCast_ne (p := q * q) (Nat.mul_pos hq0 hq0)) e

theorem not_dvd_root (q : Nat) (hQ : LibPrimePow.Prime q) (tab : tab0 q = true) {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 15)) : ¬ q ∣ p := fun hd => by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hQ.1
  have e := LibSplit88.prime_eq hP hQ hd
  subst e
  obtain ⟨_, h1⟩ := inert0 p hq0 tab (show IDv (p : Int) (f0 (t : Int) 1) from idv_eq ht (by unfold f0; lib_int))
  have := LibGcd.dvd_one' (idv_natAbs h1)
  rw [this] at hP; exact Nat.lt_irrefl 1 hP.1

theorem lt_17 {p k : Nat} (h : p * k < p * 17) : k < 17 := by
  cases Nat.lt_or_ge k 17 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

theorem P2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem P13 : LibPrimePow.Prime 13 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem nI {q n : Nat} (hq : 0 < q) (h : md q n ≠ 0) : ¬ IDv ((q : Nat) : Int) ((n : Nat) : Int) := fun hd =>
  LibSplit88.ndm hq h (idv_natAbs hd)

/-- the package at 7 = f_Q(1, −1) -/
def pair7 : FPair f0 f1 7 := pair01 2 4 (a := 1) (b := -1) (p := 7) rfl (by decide) P7.2
  (nI (q := 7) (n := 3) (by decide) (by decide)) (nI (q := 7) (n := 5) (by decide) (by decide)) (nI (q := 7) (n := 59) (by decide) (by decide))

theorem ndk (q k : Nat) (hq : 0 < q) (h : md q k ≠ 0) : ¬ q ∣ k := LibSplit88.ndm hq h

/-- **Split primes.** p prime, p ∣ t² + t + 15 ⇒ p = f₀(u, v) or p = f_Q(u, v). -/
theorem rep_of_root59 {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 15)) : ∃ u v : Int, f0 u v = (p : Int) ∨ f1 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have n2 := not_dvd_root 2 P2 tab2 hP t ht
  have n11 := not_dvd_root 11 P11 tab11 hP t ht
  have n13 := not_dvd_root 13 P13 tab13 hP t ht
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (f0 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by unfold f0; lib_int)
  have i4 : 4 * f0 a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + 59 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + 59 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold f0; lib_int
  obtain ⟨M, hM⟩ := LibSplit11.nat_of_four i4
  rw [hM] at i4 hN
  have n4 := Int.ofNat.inj i4
  have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int) = ((3 * (a.natAbs * a.natAbs) + 31 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int) = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + 31 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold f0; lib_int
  have n2' := Int.ofNat.inj i2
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
  have hM17 : M < p * 17 := by
    have b1 : 2 * M ≤ 34 * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
      rw [n2', show 34 * (s * s) = 3 * (s * s) + 31 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left 31 (Nat.mul_le_mul hb hb)))
    have b2 : 2 * M < 2 * (p * 17) := Nat.lt_of_le_of_lt b1 (by
      rw [show 2 * (p * 17) = 34 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
    cases Nat.lt_or_ge M (p * 17) with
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
          rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + 59 * (w + 1)
            = ((2 * a + b).natAbs * (2 * a + b).natAbs + 59 * w + 58) + 1 by lib_nat] at n4
          exact Nat.noConfusion n4
      have b0 := LibSplit11.natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + 59 * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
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
  have hk17 : k < 17 := lt_17 (by rw [← show M = p * k from hk]; exact hM17)
  have hMk : f0 a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
  have d3 : ∀ {x y m : Int}, f0 x y = 3 * m → ∃ u v : Int, f1 u v = m := fun h =>
    LibFormDesc.desc_pair LibPair59.pair01_3 (h.trans rfl)
  have d3' : ∀ {x y m : Int}, f1 x y = 3 * m → ∃ u v : Int, f0 u v = m ∨ f1 u v = m := fun h =>
    LibFormDesc.desc_tri LibPair59.trip_3 (h.trans rfl)
  have d5 : ∀ {x y m : Int}, f0 x y = 5 * m → ∃ u v : Int, f1 u v = m := fun h =>
    LibFormDesc.desc_pair LibPair59.pair01_5 (h.trans rfl)
  have d5' : ∀ {x y m : Int}, f1 x y = 5 * m → ∃ u v : Int, f0 u v = m ∨ f1 u v = m := fun h =>
    LibFormDesc.desc_tri LibPair59.trip_5 (h.trans rfl)
  match k, hk17, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : f0 a b = (p : Int) * 1 := h1
    exact ⟨a, b, Or.inl (by rw [h1]; lib_int)⟩
  | 2, _, h' => exact absurd (contra0 2 P2 tab2 n2 1 (ndk 2 1 (by decide) (by decide)) (show f0 a b = (p : Int) * ((2 : Nat) * ((1 : Nat) : Int)) from h')) id
  | 3, _, h' =>
    obtain ⟨u, v, e⟩ := d3 (m := (p : Int)) (show f0 a b = 3 * (p : Int) by rw [show f0 a b = (p : Int) * 3 from h']; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 4, _, h' =>
    obtain ⟨u, v, e⟩ := sq_down 2 P2 tab2 1 (show f0 a b = (p : Int) * ((2 : Nat) * (2 : Nat) * 1) from h')
    exact ⟨u, v, Or.inl (by rw [e]; lib_int)⟩
  | 5, _, h' =>
    obtain ⟨u, v, e⟩ := d5 (m := (p : Int)) (show f0 a b = 5 * (p : Int) by rw [show f0 a b = (p : Int) * 5 from h']; lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 6, _, h' => exact absurd (contra0 2 P2 tab2 n2 3 (ndk 2 3 (by decide) (by decide)) (show f0 a b = (p : Int) * ((2 : Nat) * ((3 : Nat) : Int)) from h')) id
  | 7, _, h' =>
    obtain ⟨u, v, e⟩ := LibFormDesc.desc_pair pair7 (m := (p : Int)) (show f0 a b = ((7 : Nat) : Int) * (p : Int) by rw [show f0 a b = (p : Int) * 7 from h']; show (p : Int) * 7 = 7 * (p : Int); lib_int)
    exact ⟨u, v, Or.inr e⟩
  | 8, _, h' =>
    obtain ⟨u, v, e⟩ := sq_down 2 P2 tab2 2 (show f0 a b = (p : Int) * ((2 : Nat) * (2 : Nat) * 2) from h')
    exact absurd (contra0 2 P2 tab2 n2 1 (ndk 2 1 (by decide) (by decide)) (show f0 u v = (p : Int) * ((2 : Nat) * ((1 : Nat) : Int)) by rw [e]; rfl)) id
  | 9, _, h' =>
    obtain ⟨u, v, e⟩ := d3 (m := 3 * (p : Int)) (show f0 a b = 3 * (3 * (p : Int)) by rw [show f0 a b = (p : Int) * 9 from h']; lib_int)
    exact d3' e
  | 10, _, h' => exact absurd (contra0 2 P2 tab2 n2 5 (ndk 2 5 (by decide) (by decide)) (show f0 a b = (p : Int) * ((2 : Nat) * ((5 : Nat) : Int)) from h')) id
  | 11, _, h' => exact absurd (contra0 11 P11 tab11 n11 1 (ndk 11 1 (by decide) (by decide)) (show f0 a b = (p : Int) * ((11 : Nat) * ((1 : Nat) : Int)) from h')) id
  | 12, _, h' =>
    obtain ⟨u, v, e⟩ := sq_down 2 P2 tab2 3 (show f0 a b = (p : Int) * ((2 : Nat) * (2 : Nat) * 3) from h')
    obtain ⟨u', v', e'⟩ := d3 (m := (p : Int)) (show f0 u v = 3 * (p : Int) by rw [e]; lib_int)
    exact ⟨u', v', Or.inr e'⟩
  | 13, _, h' => exact absurd (contra0 13 P13 tab13 n13 1 (ndk 13 1 (by decide) (by decide)) (show f0 a b = (p : Int) * ((13 : Nat) * ((1 : Nat) : Int)) from h')) id
  | 14, _, h' => exact absurd (contra0 2 P2 tab2 n2 7 (ndk 2 7 (by decide) (by decide)) (show f0 a b = (p : Int) * ((2 : Nat) * ((7 : Nat) : Int)) from h')) id
  | 15, _, h' =>
    obtain ⟨u, v, e⟩ := d3 (m := 5 * (p : Int)) (show f0 a b = 3 * (5 * (p : Int)) by rw [show f0 a b = (p : Int) * 15 from h']; lib_int)
    exact d5' e
  | 16, _, h' =>
    obtain ⟨u, v, e⟩ := sq_down 2 P2 tab2 4 (show f0 a b = (p : Int) * ((2 : Nat) * (2 : Nat) * 4) from h')
    obtain ⟨u', v', e'⟩ := sq_down 2 P2 tab2 1 (show f0 u v = (p : Int) * ((2 : Nat) * (2 : Nat) * 1) by rw [e]; rfl)
    exact ⟨u', v', Or.inl (by rw [e']; lib_int)⟩
  | k + 17, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 17 (Nat.lt_of_le_of_lt (Nat.le_add_left 17 k) h'))

end LibSplit59

#print axioms LibSplit59.inert0
#print axioms LibSplit59.rep_of_root59

#print axioms LibSplit59.tab2
#print axioms LibSplit59.tab11
#print axioms LibSplit59.tab13
#print axioms LibSplit59.cast_g0N
#print axioms LibSplit59.contra0
#print axioms LibSplit59.sq_down
#print axioms LibSplit59.not_dvd_root
#print axioms LibSplit59.lt_17
#print axioms LibSplit59.P2
#print axioms LibSplit59.P7
#print axioms LibSplit59.P11
#print axioms LibSplit59.P13
#print axioms LibSplit59.nI
#print axioms LibSplit59.ndk
