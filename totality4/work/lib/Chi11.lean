/-
  lib/Chi11.lean — T46 shared library (G1520c): the character χ₋₁₁ and the inert primes of ℚ(√−11).

    F11, chi11       χ₋₁₁(n) = (n/11) by table: squares 1, 3, 4, 5, 9 ↦ 1, non-squares ↦ −1, 0 ↦ 0
    allB, allB_spec  finite Boolean checks
    chi11_cmult      χ₋₁₁ is completely multiplicative
    md_eq_of_idv     n ∣ A − B (Int) ⇒ A ≡ B (mod n) as Nat residues
    norm_sq11        p = x² + xy + 3y² ⇒ χ₋₁₁(p) ≠ −1      (N ≡ (x + 6y)² mod 11)
    inv_mod, res_nat Bezout inverse mod p; Nat representative of an Int residue
    inert11          p prime, χ₋₁₁(p) = −1:  p ∣ x² + xy + 3y² ⇒ p ∣ x, p ∣ y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split11

namespace LibChi11
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC LibSplit11

def F11 : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => -1
  | 7 => -1
  | 8 => -1
  | 9 => 1
  | 10 => -1
  | _ + 11 => 0

def chi11 (n : Nat) : Int := F11 (md 11 n)

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allB n f && f n

theorem allB_spec : ∀ n f, allB n f = true → ∀ i, i < n → f i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, f, h, i, hi => by
    obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
    cases Nat.lt_or_ge i n with
    | inl hl => exact allB_spec n f h1 i hl
    | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hg]; exact h2

def chkMul : Bool := allB 11 (fun u => allB 11 (fun v => ieq (F11 (md 11 (u * v))) (F11 u * F11 v)))

theorem chkMul_true : chkMul = true := by decide

theorem F11_mul {u v : Nat} (hu : u < 11) (hv : v < 11) : F11 (md 11 (u * v)) = F11 u * F11 v :=
  eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkMul_true u hu) v hv)

theorem chi11_mul (x y : Nat) : chi11 (x * y) = chi11 x * chi11 y := by
  unfold chi11
  rw [md_mul (n := 11) (by decide) x y]
  exact F11_mul (md_lt (n := 11) (by decide) x) (md_lt (n := 11) (by decide) y)

theorem chi11_cmult : LibDirTwist.CMult LibInt.intR chi11 := ⟨rfl, chi11_mul⟩

def chkSq : Bool := allB 11 (fun r => !(ieq (F11 (md 11 (r * r))) (-1)))

theorem chkSq_true : chkSq = true := by decide

theorem md_eq_of_idv {n A B : Nat} (hn : 0 < n) (h : IDv (n : Int) ((A : Int) - (B : Int))) : md n A = md n B := by
  have sA := spec n A
  have sB := spec n B
  have rA := md_lt hn A
  have rB := md_lt hn B
  generalize dv n A = qa at sA
  generalize dv n B = qb at sB
  generalize md n A = ra at sA rA
  generalize md n B = rb at sB rB
  obtain ⟨k, hk⟩ := h
  have hr : IDv (n : Int) ((ra : Int) - (rb : Int)) := by
    refine ⟨k - ((qa : Int) - (qb : Int)), ?_⟩
    rw [sA, sB] at hk
    have e' : (n : Int) * (qa : Int) + (ra : Int) - ((n : Int) * (qb : Int) + (rb : Int)) = (n : Int) * k := hk
    rw [show (ra : Int) - (rb : Int) = ((n : Int) * (qa : Int) + (ra : Int) - ((n : Int) * (qb : Int) + (rb : Int)))
      - (n : Int) * ((qa : Int) - (qb : Int)) by lib_int, e']
    lib_int
  obtain ⟨q, hq⟩ := LibHeckeRel.ex_add hn
  have hn' : n = q + 1 := hq
  subst hn'
  have hle := LibThue.natAbs_sub_le (Nat.le_of_lt_succ rA) (Nat.le_of_lt_succ rB)
  have hd := idv_natAbs hr
  cases e : ((ra : Int) - (rb : Int)).natAbs with
  | zero => exact Int.ofNat.inj (LibThue.int_eq_of_sub (natAbs_zero e))
  | succ w =>
    rw [e] at hd hle
    have := LibTwoSqUniq.eq_of_dvd_le hd (Nat.zero_lt_succ w) (Nat.le_trans hle (Nat.le_succ q))
    rw [this] at hle; exact absurd hle (Nat.not_succ_le_self q)

theorem norm_sq11 {x y : Int} {p : Nat} (h : Nf 3 x y = (p : Int)) : chi11 p ≠ -1 := by
  have hc : IDv ((11 : Nat) : Int) ((p : Int) - (((x + 6 * y).natAbs * (x + 6 * y).natAbs : Nat) : Int)) :=
    ⟨x * x - (p : Int), by
      rw [← sq_natAbs, ← h]; unfold Nf
      show (x * x + x * y + 3 * (y * y)) - (x + 6 * y) * (x + 6 * y) = 11 * (x * x - (x * x + x * y + 3 * (y * y)))
      lib_int⟩
  have e := md_eq_of_idv (by decide) hc
  unfold chi11
  rw [e, md_mul (n := 11) (by decide)]
  have hr := md_lt (n := 11) (by decide) (x + 6 * y).natAbs
  generalize md 11 (x + 6 * y).natAbs = r at hr ⊢
  have hs := allB_spec _ _ chkSq_true r hr
  intro hm
  rw [hm, ieq_self] at hs
  exact Bool.noConfusion hs

theorem inv_mod {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) {y : Int} (hy : ¬ IDv (p : Int) y) :
    ∃ w : Int, IDv (p : Int) (w * y - 1) := by
  obtain ⟨a, b, hab⟩ := coprime_bezout (m := p) (n := y.natAbs) (fun d h1 h2 => by
    cases hP d h1 with
    | inl h => exact h
    | inr h => rw [h] at h2; exact absurd (natAbs_idv h2) hy)
  cases y with
  | ofNat m => exact ⟨b, ⟨-a, by
      have e : a * (p : Int) + b * (m : Int) = 1 := hab
      show b * (m : Int) - 1 = _; rw [← e]; lib_int⟩⟩
  | negSucc m => exact ⟨-b, ⟨-a, by
      have e : a * (p : Int) + b * ((m : Int) + 1) = 1 := hab
      show -b * Int.negSucc m - 1 = (p : Int) * -a
      rw [show Int.negSucc m = -((m : Int) + 1) from rfl]
      generalize (m : Int) + 1 = M at e ⊢
      rw [← e]; lib_int⟩⟩

theorem res_nat {P : Nat} (hP : 0 < P) : ∀ t : Int, ∃ tn : Nat, IDv (P : Int) ((tn : Int) - t)
  | Int.ofNat m => ⟨m, ⟨0, by show (m : Int) - (m : Int) = _; lib_int⟩⟩
  | Int.negSucc m => by
    obtain ⟨q, hq⟩ := LibHeckeRel.ex_add hP
    refine ⟨q * (m + 1), ⟨(m : Int) + 1, ?_⟩⟩
    rw [← LibIntBox.negSucc_eq, hq]
    show (q : Int) * ((m : Int) + 1) - -((m : Int) + 1) = ((q : Int) + 1) * ((m : Int) + 1); lib_int

theorem inert11 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi11 p = -1) :
    ∀ x y : Int, IDv (p : Int) (Nf 3 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  -- p = 2
  cases (show p = 2 ∨ ¬ p ∣ 2 from by
    cases e : Nat.beq p 2
    · exact Or.inr (fun hd => by
        have h2 : p = 2 := Nat.le_antisymm (LibPrimePow.le_of_dvd (by decide) hd) hP.1
        rw [h2] at e; exact Bool.noConfusion e)
    · exact Or.inl (Nat.eq_of_beq_eq_true e)) with
  | inl h2 => subst h2; exact two_inert 1 hN
  | inr hodd =>
    cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
      cases e : dB p y
      · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
      · exact Or.inl (dB_true e)) with
    | inl hy =>
      have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(x + 3 * y)))
        (by unfold Nf; show _ = 1 * (x * x + x * y + 3 * (y * y)) + _; lib_int)
      exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
    | inr hy =>
      exfalso
      obtain ⟨w, hw⟩ := inv_mod hP.2 hy
      have ht : IDv (p : Int) ((w * x) * (w * x) + w * x + 3) :=
        LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(w * x + 3 * (1 + w * y))))
          (by unfold Nf; show _ = 1 * (w * w * (x * x + x * y + 3 * (y * y))) + _; lib_int)
      obtain ⟨tn, htn⟩ := res_nat hp0 (w * x)
      have ht' : IDv (p : Int) ((tn : Int) * tn + tn + 3) :=
        LibNormPiC.idv_eq (idv_lin ht htn 1 ((tn : Int) + w * x + 1)) (by lib_int)
      obtain ⟨u, v, huv⟩ := pi_of_root11 hP hodd tn ht'
      exact norm_sq11 huv hc

end LibChi11

#print axioms LibChi11.allB_spec
#print axioms LibChi11.chkMul_true
#print axioms LibChi11.F11_mul
#print axioms LibChi11.chi11_mul
#print axioms LibChi11.chi11_cmult
#print axioms LibChi11.chkSq_true
#print axioms LibChi11.md_eq_of_idv
#print axioms LibChi11.norm_sq11
#print axioms LibChi11.inv_mod
#print axioms LibChi11.res_nat
#print axioms LibChi11.inert11
