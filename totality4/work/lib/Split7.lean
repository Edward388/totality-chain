/-
  lib/Split7.lean — T46 shared library (G1522a): the character χ₋₇ and the primes of ℚ(√−7) (form x² + xy + 2y²).

    inert_table     q > 0 and a finite table (q ∣ N(r, s), r, s < q ⇒ r = s = 0)  ⇒  q ∣ N(x, y) ⇒ q ∣ x, q ∣ y
    three_inert7    3 ∣ x² + xy + 2y² ⇒ 3 ∣ x, 3 ∣ y
    F7, chi7        χ₋₇(n) = (n/7): 1, 2, 4 ↦ 1; 3, 5, 6 ↦ −1; 0 ↦ 0
    chi7_cmult      χ₋₇ is completely multiplicative
    pi_of_root7     p prime, p ∤ 2, p ∤ 3, p ∣ t² + t + 2  ⇒  p = x² + xy + 2y²   (Thue; N ∈ {p, 2p, 3p}; descent at 2 = N(0, 1); 3 inert)
    norm_sq7        p = x² + xy + 2y² ⇒ χ₋₇(p) ≠ −1                          (4N ≡ (2x + y)² mod 7)
    inert7          p prime, χ₋₇(p) = −1:  p ∣ x² + xy + 2y² ⇒ p ∣ x, p ∣ y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split3

namespace LibSplit7
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC LibSplit11 LibChi11

def tabB (q c : Nat) : Bool :=
  allB q (fun r => allB q (fun s => !(Nat.beq (md q (r * r + r * s + c * (s * s))) 0) || (Nat.beq r 0 && Nat.beq s 0)))

theorem inert_table {q c : Nat} (hq : 0 < q) (ht : tabB q c = true) :
    ∀ x y : Int, IDv (q : Int) (Nf c x y) → IDv (q : Int) x ∧ IDv (q : Int) y := by
  intro x y hN
  obtain ⟨xn, hx⟩ := res_nat hq x
  obtain ⟨yn, hy⟩ := res_nat hq y
  have hr := md_lt hq xn
  have hs := md_lt hq yn
  have hxr : IDv (q : Int) ((md q xn : Nat) - (xn : Int)) := LibThue.idv_of_md (md_md hq xn)
  have hys : IDv (q : Int) ((md q yn : Nat) - (yn : Int)) := LibThue.idv_of_md (md_md hq yn)
  generalize md q xn = r at hr hxr
  generalize md q yn = s at hs hys
  have hX : IDv (q : Int) ((r : Int) - x) :=
    LibNormPiC.idv_eq (idv_lin hxr hx 1 1) (by lib_int)
  have hY : IDv (q : Int) ((s : Int) - y) :=
    LibNormPiC.idv_eq (idv_lin hys hy 1 1) (by lib_int)
  have hNrs : IDv (q : Int) (Nf c (r : Int) (s : Int)) :=
    LibNormPiC.idv_eq (idv_lin (idv_lin hN hX 1 ((r : Int) + x + y)) hY 1 ((r : Int) + (c : Int) * ((s : Int) + y)))
      (by unfold Nf; lib_int)
  have eN : Nf c (r : Int) (s : Int) = ((r * r + r * s + c * (s * s) : Nat) : Int) := rfl
  rw [eN] at hNrs
  have hd : q ∣ r * r + r * s + c * (s * s) := idv_natAbs hNrs
  have t := allB_spec q _ (allB_spec q _ ht r hr) s hs
  rw [md_zero_of_dvd hq hd] at t
  obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split t
  have r0 := Nat.eq_of_beq_eq_true h1
  have s0 := Nat.eq_of_beq_eq_true h2
  rw [r0] at hX; rw [s0] at hY
  have hX' : IDv (q : Int) (0 - x) := hX
  have hY' : IDv (q : Int) (0 - y) := hY
  exact ⟨LibNormPiC.idv_eq (LibNormPiC.idv_mul_l (-1) hX') (by lib_int),
    LibNormPiC.idv_eq (LibNormPiC.idv_mul_l (-1) hY') (by lib_int)⟩

theorem tab3_true : tabB 3 2 = true := by decide

theorem three_inert7 : ∀ x y : Int, IDv (3 : Int) (Nf 2 x y) → IDv (3 : Int) x ∧ IDv (3 : Int) y :=
  inert_table (q := 3) (by decide) tab3_true

def F7 : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | 4 => 1
  | 5 => -1
  | 6 => -1
  | _ + 7 => 0

def chi7 (n : Nat) : Int := F7 (md 7 n)

def chkMul : Bool := allB 7 (fun u => allB 7 (fun v => ieq (F7 (md 7 (u * v))) (F7 u * F7 v)))

theorem chkMul_true : chkMul = true := by decide

theorem chi7_mul (x y : Nat) : chi7 (x * y) = chi7 x * chi7 y := by
  unfold chi7
  rw [md_mul (n := 7) (by decide)]
  exact LibSplit3.ieq_eq (allB_spec 7 _ (allB_spec 7 _ chkMul_true _ (md_lt (by decide) x)) _ (md_lt (by decide) y))

theorem chi7_cmult : LibDirTwist.CMult LibInt.intR chi7 := ⟨rfl, chi7_mul⟩

def chkSq : Bool := allB 7 (fun r => !(ieq (F7 (md 7 (r * r))) (-1)))

theorem chkSq_true : chkSq = true := by decide

theorem lt_four {p k : Nat} (h : p * k < p * 4) : k < 4 := by
  cases Nat.lt_or_ge k 4 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

theorem pi_of_root7 {p : Nat} (hP : LibPrimePow.Prime p) (hp3 : ¬ p ∣ 3) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 2)) : ∃ u v : Int, Nf 2 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (Nf 2 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by
    unfold Nf; show a * a + a * b + 2 * (b * b) = _; lib_int)
  have i4 : 4 * Nf 2 a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + 7 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + 7 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold Nf; show 4 * (a * a + a * b + 2 * (b * b)) = _; lib_int
  obtain ⟨M, hM⟩ := nat_of_four i4
  rw [hM] at i4 hN
  have n4 := Int.ofNat.inj i4
  have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int) = ((3 * (a.natAbs * a.natAbs) + 5 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int) = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + 5 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold Nf; show 2 * (a * a + a * b + 2 * (b * b)) + _ = _; lib_int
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
  have hM4 : M < p * 4 := by
    have b1 : 2 * M ≤ 8 * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
      rw [n2, show 8 * (s * s) = 3 * (s * s) + 5 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left 5 (Nat.mul_le_mul hb hb)))
    have b2 : 2 * M < 2 * (p * 4) := Nat.lt_of_le_of_lt b1 (by
      rw [show 2 * (p * 4) = 8 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
    cases Nat.lt_or_ge M (p * 4) with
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
          rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + 7 * (w + 1)
            = ((2 * a + b).natAbs * (2 * a + b).natAbs + 7 * w + 6) + 1 by lib_nat] at n4
          exact Nat.noConfusion n4
      have b0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + 7 * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
      have a0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ n4.symm)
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
  have hk4 : k < 4 := lt_four (by rw [← show M = p * k from hk]; exact hM4)
  have hMk : Nf 2 a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
  match k, hk4, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : Nf 2 a b = (p : Int) * 1 := h1
    exact ⟨a, b, by rw [h1]; lib_int⟩
  | 2, _, h2 =>
    have h2 : Nf 2 a b = (p : Int) * 2 := h2
    have h2P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
    have hq : Nf (1 + 1) 0 1 = ((2 : Nat) : Int) := by unfold Nf; rfl
    have hc := cover (c' := 1) (u := 0) (v := 1) (p := 2) hq (by decide) h2P.1 h2P.2
      ⟨(p : Int), by show Nf 2 a b = 2 * (p : Int); rw [h2]; lib_int⟩
    cases hc with
    | inl hA => exact descent 2 hq (by decide) hA (by show Nf 2 a b = 2 * (p : Int); rw [h2]; lib_int)
    | inr hB =>
      have hq' : Nf 2 (0 + 1) (-1) = ((2 : Nat) : Int) := by unfold Nf; rfl
      exact descent 2 hq' (by decide) hB (by show Nf 2 a b = 2 * (p : Int); rw [h2]; lib_int)
  | 3, _, h3 =>
    have h3 : Nf 2 a b = (p : Int) * 3 := h3
    exfalso
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := three_inert7 a b ⟨(p : Int), by show Nf 2 a b = _; rw [h3]; lib_int⟩
    rw [ha', hb', Nf_smul] at h3
    have e : (3 : Int) * (3 * Nf 2 a' b') = 3 * (p : Int) := by
      rw [show (3 : Int) * (3 * Nf 2 a' b') = 3 * 3 * Nf 2 a' b' by lib_int, h3]; lib_int
    have e2 := cancel_int (natCast_ne (p := 3) (by decide)) e
    have h3p : 3 ∣ p := idv_natAbs (p := 3) ⟨Nf 2 a' b', e2.symm⟩
    cases hP.2 3 h3p with
    | inl e1 => exact absurd e1 (by decide)
    | inr e1 => exact hp3 (by rw [← e1]; exact ⟨1, rfl⟩)
  | k + 4, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 k) h'))

theorem norm_sq7 {x y : Int} {p : Nat} (h : Nf 2 x y = (p : Int)) : chi7 p ≠ -1 := by
  -- 4N = (2x + y)² + 7y², and 4 = 2² is a square mod 7, so N ≡ (4(2x + y))² mod 7 (16 ≡ 2, 2·4 = 8 ≡ 1)
  have hc : IDv ((7 : Nat) : Int) ((p : Int) - (((8 * x + 4 * y).natAbs * (8 * x + 4 * y).natAbs : Nat) : Int)) :=
    ⟨-(9 * (x * x)) - 9 * (x * y) - 2 * (y * y), by
      rw [← sq_natAbs, ← h]; unfold Nf
      show (x * x + x * y + 2 * (y * y)) - (8 * x + 4 * y) * (8 * x + 4 * y) = 7 * (-(9 * (x * x)) - 9 * (x * y) - 2 * (y * y))
      lib_int⟩
  have e := md_eq_of_idv (by decide) hc
  unfold chi7
  rw [e, md_mul (n := 7) (by decide)]
  have hr := md_lt (n := 7) (by decide) (8 * x + 4 * y).natAbs
  generalize md 7 (8 * x + 4 * y).natAbs = r at hr ⊢
  have hs := allB_spec _ _ chkSq_true r hr
  intro hm
  rw [hm, ieq_self] at hs
  exact Bool.noConfusion hs

theorem inert7 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi7 p = -1) :
    ∀ x y : Int, IDv (p : Int) (Nf 2 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show p = 3 ∨ ¬ p ∣ 3 from by
    cases e : Nat.beq p 3
    · exact Or.inr (fun hd => by
        have h3 : p = 3 := by
          have p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
          cases p3.2 p hd with
          | inl e1 => exact absurd (e1 ▸ hP.1) (Nat.lt_irrefl 1)
          | inr e1 => exact e1
        rw [h3] at e; exact Bool.noConfusion e)
    · exact Or.inl (Nat.eq_of_beq_eq_true e)) with
  | inl h3 => subst h3; exact three_inert7 x y hN
  | inr h3 =>
    cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
      cases e : dB p y
      · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
      · exact Or.inl (dB_true e)) with
    | inl hy =>
      have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(x + 2 * y)))
        (by unfold Nf; show _ = 1 * (x * x + x * y + 2 * (y * y)) + _; lib_int)
      exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
    | inr hy =>
      exfalso
      obtain ⟨w, hw⟩ := inv_mod hP.2 hy
      have ht : IDv (p : Int) ((w * x) * (w * x) + w * x + 2) :=
        LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(w * x + 2 * (1 + w * y))))
          (by unfold Nf; show _ = 1 * (w * w * (x * x + x * y + 2 * (y * y))) + _; lib_int)
      obtain ⟨tn, htn⟩ := res_nat hp0 (w * x)
      have ht' : IDv (p : Int) ((tn : Int) * tn + tn + 2) :=
        LibNormPiC.idv_eq (idv_lin ht htn 1 ((tn : Int) + w * x + 1)) (by lib_int)
      obtain ⟨u, v, huv⟩ := pi_of_root7 hP h3 tn ht'
      exact norm_sq7 huv hc

end LibSplit7

#print axioms LibSplit7.inert_table
#print axioms LibSplit7.three_inert7
#print axioms LibSplit7.chi7_cmult
#print axioms LibSplit7.chkSq_true
#print axioms LibSplit7.pi_of_root7
#print axioms LibSplit7.norm_sq7
#print axioms LibSplit7.inert7

#print axioms LibSplit7.tab3_true
#print axioms LibSplit7.chkMul_true
#print axioms LibSplit7.chi7_mul
#print axioms LibSplit7.lt_four
