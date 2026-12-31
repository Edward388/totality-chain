/-
  lib/Split3.lean — T46 shared library (G1519b): the character χ₋₃ and the primes of ℤ[ω] (form x² + xy + y²).

    F3, chi3        χ₋₃(n): 1 ↦ 1, 2 ↦ −1, 0 ↦ 0 (mod 3)
    chi3_cmult      χ₋₃ is completely multiplicative
    pi_of_root3     p odd prime, p ∣ t² + t + 1  ⇒  p = x² + xy + y²      (Thue; N(a, b) ∈ {p, 2p}, 2p excluded at 2)
    norm_sq3        p = x² + xy + y² ⇒ χ₋₃(p) ≠ −1                      (N ≡ (2x + y)² mod 3)
    inert3          p prime, χ₋₃(p) = −1:  p ∣ x² + xy + y² ⇒ p ∣ x, p ∣ y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Chi11

namespace LibSplit3
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC LibSplit11 LibChi11

def F3 : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | _ + 3 => 0

def chi3 (n : Nat) : Int := F3 (md 3 n)

def chkMul : Bool := allB 3 (fun u => allB 3 (fun v => ieq (F3 (md 3 (u * v))) (F3 u * F3 v)))

theorem chkMul_true : chkMul = true := by decide

theorem ieq_eq {a b : Int} (h : ieq a b = true) : a = b := by
  cases e : Int.decEq a b with
  | isTrue h' => exact h'
  | isFalse h' => rw [ieq_false h'] at h; exact Bool.noConfusion h

theorem F3_mul {u v : Nat} (hu : u < 3) (hv : v < 3) : F3 (md 3 (u * v)) = F3 u * F3 v :=
  ieq_eq (allB_spec 3 _ (allB_spec 3 _ chkMul_true u hu) v hv)

theorem chi3_mul (x y : Nat) : chi3 (x * y) = chi3 x * chi3 y := by
  unfold chi3
  rw [md_mul (n := 3) (by decide)]
  exact F3_mul (md_lt (by decide) x) (md_lt (by decide) y)

theorem chi3_cmult : LibDirTwist.CMult LibInt.intR chi3 := ⟨rfl, chi3_mul⟩

def chkSq : Bool := allB 3 (fun r => !(ieq (F3 (md 3 (r * r))) (-1)))

theorem chkSq_true : chkSq = true := by decide

theorem lt_three {p k : Nat} (h : p * k < p * 3) : k < 3 := by
  cases Nat.lt_or_ge k 3 with
  | inl h' => exact h'
  | inr h' => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left p h')) (Nat.lt_irrefl _)

theorem pi_of_root3 {p : Nat} (hP : LibPrimePow.Prime p) (hp2 : ¬ p ∣ 2) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + t + 1)) : ∃ u v : Int, Nf 1 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (Nf 1 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b + b) (b * b)) (by
    unfold Nf; show a * a + a * b + 1 * (b * b) = _; lib_int)
  have i4 : 4 * Nf 1 a b = (((2 * a + b).natAbs * (2 * a + b).natAbs + 3 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = (((2 * a + b).natAbs * (2 * a + b).natAbs : Nat) : Int) + 3 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; unfold Nf; show 4 * (a * a + a * b + 1 * (b * b)) = _; lib_int
  obtain ⟨M, hM⟩ := nat_of_four i4
  rw [hM] at i4 hN
  have n4 := Int.ofNat.inj i4
  have i2 : ((2 * M + (a - b).natAbs * (a - b).natAbs : Nat) : Int) = ((3 * (a.natAbs * a.natAbs) + 3 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show 2 * (M : Int) + (((a - b).natAbs * (a - b).natAbs : Nat) : Int) = 3 * ((a.natAbs * a.natAbs : Nat) : Int) + 3 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← hM]; unfold Nf; show 2 * (a * a + a * b + 1 * (b * b)) + _ = _; lib_int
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
  have hM3 : M < p * 3 := by
    have b1 : 2 * M ≤ 6 * (s * s) := Nat.le_trans (Nat.le_add_right _ _) (by
      rw [n2, show 6 * (s * s) = 3 * (s * s) + 3 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha ha)) (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hb hb)))
    have b2 : 2 * M < 2 * (p * 3) := Nat.lt_of_le_of_lt b1 (by
      rw [show 2 * (p * 3) = 6 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
    cases Nat.lt_or_ge M (p * 3) with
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
          rw [e, show (2 * a + b).natAbs * (2 * a + b).natAbs + 3 * (w + 1)
            = ((2 * a + b).natAbs * (2 * a + b).natAbs + 3 * w + 2) + 1 by lib_nat] at n4
          exact Nat.noConfusion n4
      have b0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      rw [hb0, show (2 * a + b).natAbs * (2 * a + b).natAbs + 3 * 0 = (2 * a + b).natAbs * (2 * a + b).natAbs by lib_nat] at n4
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
  have hk3 : k < 3 := lt_three (by rw [← show M = p * k from hk]; exact hM3)
  have hMk : Nf 1 a b = (p : Int) * (k : Int) := by rw [hM, show M = p * k from hk]; rfl
  match k, hk3, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : Nf 1 a b = (p : Int) * 1 := h1
    exact ⟨a, b, by rw [h1]; lib_int⟩
  | 2, _, h2 =>
    have h2 : Nf 1 a b = (p : Int) * 2 := h2
    exfalso
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := two_inert 0 (a := a) (b := b) ⟨(p : Int), by show Nf 1 a b = _; rw [h2]; lib_int⟩
    rw [ha', hb', Nf_smul] at h2
    have e : (2 : Int) * (2 * Nf 1 a' b') = 2 * (p : Int) := by
      rw [show (2 : Int) * (2 * Nf 1 a' b') = 2 * 2 * Nf 1 a' b' by lib_int, h2]; lib_int
    have e2 := cancel_int (natCast_ne (p := 2) (by decide)) e
    have h2p : (2 : Nat) ∣ p := idv_natAbs ⟨Nf 1 a' b', e2.symm⟩
    cases hP.2 2 h2p with
    | inl h => exact Nat.noConfusion (Nat.succ.inj h)
    | inr h => exact hp2 ⟨1, by rw [← h]⟩
  | k + 3, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h'))

theorem norm_sq3 {x y : Int} {p : Nat} (h : Nf 1 x y = (p : Int)) : chi3 p ≠ -1 := by
  have hc : IDv ((3 : Nat) : Int) ((p : Int) - (((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int)) :=
    ⟨-(x * x) - x * y, by
      rw [← sq_natAbs, ← h]; unfold Nf
      show (x * x + x * y + 1 * (y * y)) - (2 * x + y) * (2 * x + y) = 3 * (-(x * x) - x * y)
      lib_int⟩
  have e := md_eq_of_idv (by decide) hc
  unfold chi3
  rw [e, md_mul (n := 3) (by decide)]
  have hr := md_lt (n := 3) (by decide) (2 * x + y).natAbs
  generalize md 3 (2 * x + y).natAbs = r at hr ⊢
  have hs := allB_spec _ _ chkSq_true r hr
  intro hm
  rw [hm, ieq_self] at hs
  exact Bool.noConfusion hs

theorem inert3 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi3 p = -1) :
    ∀ x y : Int, IDv (p : Int) (Nf 1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show p = 2 ∨ ¬ p ∣ 2 from by
    cases e : Nat.beq p 2
    · exact Or.inr (fun hd => by
        have h2 : p = 2 := Nat.le_antisymm (LibPrimePow.le_of_dvd (by decide) hd) hP.1
        rw [h2] at e; exact Bool.noConfusion e)
    · exact Or.inl (Nat.eq_of_beq_eq_true e)) with
  | inl h2 => subst h2; exact two_inert 0 hN
  | inr hodd =>
    cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
      cases e : dB p y
      · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
      · exact Or.inl (dB_true e)) with
    | inl hy =>
      have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(x + y)))
        (by unfold Nf; show _ = 1 * (x * x + x * y + 1 * (y * y)) + _; lib_int)
      exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
    | inr hy =>
      exfalso
      obtain ⟨w, hw⟩ := inv_mod hP.2 hy
      have ht : IDv (p : Int) ((w * x) * (w * x) + w * x + 1) :=
        LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(w * x + 1 + w * y)))
          (by unfold Nf; show _ = 1 * (w * w * (x * x + x * y + 1 * (y * y))) + _; lib_int)
      obtain ⟨tn, htn⟩ := res_nat hp0 (w * x)
      have ht' : IDv (p : Int) ((tn : Int) * tn + tn + 1) :=
        LibNormPiC.idv_eq (idv_lin ht htn 1 ((tn : Int) + w * x + 1)) (by lib_int)
      obtain ⟨u, v, huv⟩ := pi_of_root3 hP hodd tn ht'
      exact norm_sq3 huv hc

end LibSplit3

#print axioms LibSplit3.chkMul_true
#print axioms LibSplit3.chi3_cmult
#print axioms LibSplit3.chkSq_true
#print axioms LibSplit3.pi_of_root3
#print axioms LibSplit3.norm_sq3
#print axioms LibSplit3.inert3

#print axioms LibSplit3.ieq_eq
#print axioms LibSplit3.F3_mul
#print axioms LibSplit3.chi3_mul
#print axioms LibSplit3.lt_three
