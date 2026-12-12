/-
  bsd/PtReduce.lean — T39 goal T39-n1a: every point of PtY n reduces to a point in lowest terms (NT n P).
  Given v² = u(u² − n²d⁴) with d ≠ 0, v ≠ 0: if a prime p divides u and d, then p² ∣ u and p³ ∣ v
  (p ∣ v twice, then p ∣ u(u² − n²p²e⁴)/p, so p ∣ u/p), and (u/p², d/p, v/p³) is again a point. Descent on d
  ends at gcd(|u|, d) = 1, where Bezout gives s·u + t·d = 1.
    idv_pmN, ieuclid, idv_eq', ne_of_pos, pcancel, sq_step, red_step, lt_mul2, coprime_st, descend, pt_nt
  Lean 4 core plus stmt/T39, bsd/HalfDesc (Pt, NT), bsd/SqRes (PM), lib/PrimePow, lib/GcdFun, lib/NoZDBasics.
-/
import stmt.T39
import bsd.HalfDesc
import bsd.SqRes
import lib.PrimePow
import lib.GcdFun
import lib.NoZDBasics

namespace PtReduce
open LibGcd LibInt SqRes HalfDesc

/-- p ∣ A with A = ±a ⇒ p ∣ a -/
theorem idv_pmN {A : Int} {a p : Nat} (ha : PM A a) (h : IDv (Int.ofNat p) A) : p ∣ a := by
  obtain ⟨c, hc⟩ := h
  apply idv_nat
  cases ha with
  | inl e => exact ⟨c, e.symm.trans hc⟩
  | inr e =>
    refine ⟨-c, ?_⟩
    calc Int.ofNat a = -A := by rw [e]; lib_int
      _ = -(Int.ofNat p * c) := by rw [hc]
      _ = Int.ofNat p * -c := by lib_int

/-- Euclid's lemma over ℤ for a prime p -/
theorem ieuclid {p : Nat} (hp : LibPrimePow.Prime p) {x y : Int} (h : IDv (Int.ofNat p) (x * y)) :
    IDv (Int.ofNat p) x ∨ IDv (Int.ofNat p) y := by
  obtain ⟨a, ha⟩ := pm_exists x
  obtain ⟨b, hb⟩ := pm_exists y
  cases euclid_prime hp.2 (idv_pmN (pm_mul ha hb) h) with
  | inl h1 => exact Or.inl (pm_dvd ha h1)
  | inr h2 => exact Or.inr (pm_dvd hb h2)

theorem idv_eq' {g a b : Int} (h : IDv g a) (e : a = b) : IDv g b := e ▸ h

theorem ne_of_pos {p : Nat} (hp : 0 < p) : Int.ofNat p ≠ 0 := fun e =>
  Nat.lt_irrefl 0 ((Int.ofNat.inj e : p = 0) ▸ hp)

theorem pcancel {p : Nat} (hp : 0 < p) {A B : Int} (h : Int.ofNat p * A = Int.ofNat p * B) : A = B :=
  LibNoZD.mul_cancel intR int_noZD (Int.ofNat p) A B (ne_of_pos hp) h

theorem pos_of_prime {p : Nat} (hp : LibPrimePow.Prime p) : 0 < p := Nat.lt_trans (Nat.zero_lt_one) hp.1

/-- v² = p²·Y ⇒ v = p·w, w² = Y -/
theorem sq_step {p : Nat} (hp : LibPrimePow.Prime p) {v Y : Int}
    (h : v * v = Int.ofNat p * (Int.ofNat p * Y)) : ∃ w, v = Int.ofNat p * w ∧ w * w = Y := by
  have hv : IDv (Int.ofNat p) v := by
    cases ieuclid hp ⟨Int.ofNat p * Y, h⟩ with
    | inl h1 => exact h1
    | inr h2 => exact h2
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, hw, ?_⟩
  have e : Int.ofNat p * (Int.ofNat p * (w * w)) = Int.ofNat p * (Int.ofNat p * Y) := by
    rw [← h, hw]; lib_int
  exact pcancel (pos_of_prime hp) (pcancel (pos_of_prime hp) e)

/-- **One descent step: p ∣ u, d = p·e ⇒ u = p²u′, v = p³v′ with v′² = u′(u′² − n²e⁴).** -/
theorem red_step {p : Nat} (hp : LibPrimePow.Prime p) (u v n E : Int) (hu : IDv (Int.ofNat p) u)
    (hv : v * v = u * (u * u - n * n * ((Int.ofNat p * E) * (Int.ofNat p * E) * ((Int.ofNat p * E) * (Int.ofNat p * E))))) :
    ∃ u' v' : Int, u = Int.ofNat p * (Int.ofNat p * u') ∧
      v = Int.ofNat p * (Int.ofNat p * (Int.ofNat p * v')) ∧ v' * v' = u' * (u' * u' - n * n * (E * E * (E * E))) := by
  have hp0 := pos_of_prime hp
  obtain ⟨w, hw⟩ := hu
  -- p ∣ w
  have h1 : v * v = Int.ofNat p * (Int.ofNat p * (Int.ofNat p *
      (w * (w * w - n * n * (Int.ofNat p * Int.ofNat p * (E * E * (E * E))))))) := by
    rw [hv, hw]; lib_int
  obtain ⟨v1, _, hv1⟩ := sq_step hp h1
  have hv1d : IDv (Int.ofNat p) v1 := by
    cases ieuclid hp ⟨_, hv1⟩ with
    | inl h => exact h
    | inr h => exact h
  obtain ⟨v2, hv2⟩ := hv1d
  have e2 : Int.ofNat p * (Int.ofNat p * (v2 * v2))
      = Int.ofNat p * (w * (w * w - n * n * (Int.ofNat p * Int.ofNat p * (E * E * (E * E))))) := by
    rw [← hv1, hv2]; lib_int
  have e3 := pcancel hp0 e2
  have hwp : IDv (Int.ofNat p) w := by
    cases ieuclid hp ⟨_, e3.symm⟩ with
    | inl h => exact h
    | inr h =>
      have hww : IDv (Int.ofNat p) (w * w) :=
        idv_eq' (idv_lin h (⟨Int.ofNat p * (n * n * (E * E * (E * E))), rfl⟩ :
          IDv (Int.ofNat p) (Int.ofNat p * (Int.ofNat p * (n * n * (E * E * (E * E)))))) 1 1) (by lib_int)
      cases ieuclid hp hww with
      | inl h' => exact h'
      | inr h' => exact h'
  obtain ⟨u', hu'⟩ := hwp
  have hu2 : u = Int.ofNat p * (Int.ofNat p * u') := by rw [hw, hu']
  have h6 : v * v = Int.ofNat p * (Int.ofNat p * (Int.ofNat p * (Int.ofNat p * (Int.ofNat p * (Int.ofNat p *
      (u' * (u' * u' - n * n * (E * E * (E * E))))))))) := by
    rw [hv, hu2]; lib_int
  obtain ⟨a, ha, ha2⟩ := sq_step hp h6
  obtain ⟨b, hb, hb2⟩ := sq_step hp ha2
  obtain ⟨c, hc, hc2⟩ := sq_step hp hb2
  exact ⟨u', c, hu2, by rw [ha, hb, hc], hc2⟩

/-- e < q·e for q ≥ 2, e > 0 -/
theorem lt_mul2 {q e : Nat} (hq : 1 < q) (he : 0 < e) : e < q * e := by
  have h1 : 2 * e ≤ q * e := Nat.mul_le_mul_right e hq
  have h2 : e < 2 * e := by
    show e < Nat.succ 1 * e
    rw [Nat.succ_mul, Nat.one_mul]
    exact Nat.add_lt_add_left he e
  exact Nat.lt_of_lt_of_le h2 h1

/-- gcd(a, d) = 1 and u = ±a ⇒ s·u + t·d = 1 -/
theorem coprime_st {u : Int} {a d : Nat} (ha : PM u a) (hg : LibGcdF.gcd a d = 1) :
    ∃ s t : Int, s * u + t * Int.ofNat d = 1 := by
  obtain ⟨s, t, hst⟩ := coprime_bezout (m := a) (n := d) (fun e e1 e2 => by
    have := LibGcdF.dvd_gcd e1 e2
    rw [hg] at this
    exact dvd_one' this)
  cases ha with
  | inl e => exact ⟨s, t, by rw [e]; exact hst⟩
  | inr e => exact ⟨-s, t, by rw [e, ← hst]; lib_int⟩

/-- **Descent on d.** -/
theorem descend (n : Int) : ∀ N (u v : Int) (d : Nat), d ≤ N → 0 < d → v ≠ 0 →
    v * v = u * (u * u - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d))) → ∃ P : Pt, NT n P
  | 0, _, _, _, hN, hd, _, _ => absurd (Nat.lt_of_lt_of_le hd hN) (Nat.lt_irrefl 0)
  | N + 1, u, v, d, hN, hd, hv0, hv => by
    obtain ⟨a, ha⟩ := pm_exists u
    have hgp := LibGcdF.gcd_pos (a := a) hd
    match hg : LibGcdF.gcd a d, hgp with
    | 0, hgp' => exact absurd hgp' (Nat.lt_irrefl 0)
    | 1, _ =>
      exact ⟨⟨u, d, v⟩, hd, coprime_st ha hg, hv, hv0⟩
    | k + 2, _ =>
      obtain ⟨q, hq, hqg⟩ := LibPrimePow.exists_prime_dvd (k + 2) (k + 2) (Nat.le_refl _)
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
      have hga : k + 2 ∣ a := Eq.mp (congrArg (fun g => g ∣ a) hg) (LibGcdF.gcd_dvd_left a d)
      have hgd : k + 2 ∣ d := Eq.mp (congrArg (fun g => g ∣ d) hg) (LibGcdF.gcd_dvd_right a d)
      have hqa : q ∣ a := dvd_trans' hqg hga
      have hqd : q ∣ d := dvd_trans' hqg hgd
      obtain ⟨e, he⟩ := hqd
      have he0 : 0 < e := by
        cases e with
        | zero => exact absurd (he.trans (Nat.mul_zero q)) (Nat.ne_of_gt hd)
        | succ j => exact Nat.succ_pos j
      have hD : Int.ofNat d = Int.ofNat q * Int.ofNat e := by rw [he] <;> rfl
      rw [hD] at hv
      obtain ⟨u', v', _, hvv, hv'⟩ := red_step hq u v n (Int.ofNat e) (pm_dvd ha hqa) hv
      have hv'0 : v' ≠ 0 := fun z => hv0 (by rw [hvv, z] <;> rfl)
      have hed : e < d := by rw [he]; exact lt_mul2 hq.1 he0
      exact descend n N u' v' e (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hed hN)) he0 hv'0 hv'

/-- **T39-n1a: a point of PtY n gives a reduced point NT n P.** -/
theorem pt_nt (n : Nat) (h : Open.BSD.PtY n) : ∃ P : Pt, NT (Int.ofNat n) P := by
  obtain ⟨u, v, d, hd0, hv0, hv⟩ := h
  obtain ⟨dd, hdd⟩ := pm_exists d
  have hsq : d * d = Int.ofNat dd * Int.ofNat dd := pm_sq hdd
  have hpos : 0 < dd := by
    cases dd with
    | zero => exact absurd (show d = 0 by cases hdd with | inl e => exact e | inr e => exact e.trans rfl) hd0
    | succ j => exact Nat.succ_pos j
  rw [hsq] at hv
  exact descend (Int.ofNat n) dd u v dd (Nat.le_refl dd) hpos hv0 hv

end PtReduce

#print axioms PtReduce.idv_pmN
#print axioms PtReduce.ieuclid
#print axioms PtReduce.idv_eq'
#print axioms PtReduce.ne_of_pos
#print axioms PtReduce.pcancel
#print axioms PtReduce.pos_of_prime
#print axioms PtReduce.sq_step
#print axioms PtReduce.red_step
#print axioms PtReduce.lt_mul2
#print axioms PtReduce.coprime_st
#print axioms PtReduce.descend
#print axioms PtReduce.pt_nt
