/-
  lib/NormPiD.lean — T46 shared library (G1518, theta series of x² + xy + c·y²): split primes.

  R = RZ c' (representation numbers of x² + xy + (c'+1)y²), π = u + vω with N(π) = p prime, p ∤ 4c' + 3:
    rel_C           R(pn) + C(n) = 2R(n),  C(n) = #{N(w) = pn, π ∣ w, π̄ ∣ w}
    C_zero, C_eq    C(n) = 0 (p ∤ n);  C(pm) = R(m)   (w = p·z)
    split_ndvd      p ∤ n ⇒ R(pn) = 2R(n)
    split_dvd       R(p·pm) + R(m) = 2R(pm)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiC

namespace LibNormPiD
open LibMod LibSumScale LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC

section
variable {c' : Nat} {u v : Int} {p : Nat}
variable (hp : Nf (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hD : ¬ p ∣ 4 * c' + 3)

def Cn (c' : Nat) (u v : Int) (p n : Nat) : Nat :=
  CntZ (fun x y => ieq (Nf (c' + 1) x y) ((p * n : Nat) : Int) && piB (c' + 1) u v p x y && piB (c' + 1) (u + v) (-v) p x y)
    (Bx c' (p * n))

include hp hp1 hP in
theorem rel_C (n : Nat) : RZ c' (p * n) + Cn c' u v p n = RZ c' n + RZ c' n := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  have hp' : Nf (c' + 1) (u + v) (-v) = (p : Int) := by rw [N_conj]; exact hp
  have h := cnt_incl_excl (fun x y => ieq (Nf (c' + 1) x y) ((p * n : Nat) : Int)) (piB (c' + 1) u v p)
    (piB (c' + 1) (u + v) (-v) p) (Bx c' (p * n))
    (fun x y hq => cover hp hp0 hp1 hP ⟨(n : Int), by rw [eq_of_ieq hq]; rfl⟩)
  rw [count_pi c' hp hp0 n, count_pi c' hp' hp0 n] at h
  exact h

theorem cnt_zero (P : Int → Int → Bool) (L : Nat) (h : ∀ x y, P x y = false) : CntZ P L = 0 := by
  unfold CntZ
  refine (S1_ext _ (fun _ => 0) _ (fun i _ => ?_)).trans (LibCountBij.S1_zero_fn _)
  show cond (P _ _) 1 0 = 0
  rw [h]; rfl

include hp hp1 hP hD in
theorem C_zero {n : Nat} (hn : ¬ p ∣ n) : Cn c' u v p n = 0 := by
  have hpI := natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)
  refine cnt_zero _ _ (fun x y => ?_)
  cases e : (ieq (Nf (c' + 1) x y) ((p * n : Nat) : Int) && piB (c' + 1) u v p x y && piB (c' + 1) (u + v) (-v) p x y)
  · rfl
  · exfalso
    obtain ⟨e12, eB⟩ := LibTwoSqPiQ.and_split e
    obtain ⟨eN, eA⟩ := LibTwoSqPiQ.and_split e12
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := both_dvd hp hp1 hP hD eA eB
    have hN := eq_of_ieq eN
    rw [ha, hb, Nf_smul] at hN
    have e2 : (p : Int) * ((p : Int) * Nf (c' + 1) a b) = (p : Int) * (n : Int) := by
      rw [show (p : Int) * ((p : Int) * Nf (c' + 1) a b) = (p : Int) * (p : Int) * Nf (c' + 1) a b by lib_int, hN]; rfl
    exact hn (idv_natAbs ⟨_, (cancel_int hpI e2).symm⟩)

include hp hp1 hP hD in
theorem C_eq (m : Nat) : Cn c' u v p (p * m) = RZ c' m := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  have hpI := natCast_ne hp0
  unfold Cn RZ
  symm
  refine count_bij_Z _ _ _ _ (fun x y => ((p : Int) * x, (p : Int) * y)) (fun x y => (dvI p x, dvI p y))
    (fun x y _ _ hP' => ?_) (fun x y _ _ hQ => ?_)
  · have hm := eq_of_ieq hP'
    have hN : Nf (c' + 1) ((p : Int) * x) ((p : Int) * y) = ((p * (p * m) : Nat) : Int) := by
      rw [Nf_smul, hm]; show (p : Int) * (p : Int) * (m : Int) = (p : Int) * ((p : Int) * (m : Int)); lib_int
    have hb := Nf_bound c' (p * (p * m)) _ _ hN
    obtain ⟨dA, dB'⟩ := dvd_both (c' := c') (u := u) (v := v) hp0 ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · show (ieq (Nf (c' + 1) _ _) _ && piB (c' + 1) u v p _ _ && piB (c' + 1) (u + v) (-v) p _ _) = true
      rw [hN, ieq_self, dA, dB']; rfl
    · show (dvI p ((p : Int) * x), dvI p ((p : Int) * y)) = (x, y)
      rw [dvI_mul hp0, dvI_mul hp0]
  · obtain ⟨e12, eB⟩ := LibTwoSqPiQ.and_split hQ
    obtain ⟨eN, eA⟩ := LibTwoSqPiQ.and_split e12
    obtain ⟨hx, hy⟩ := both_dvd hp hp1 hP hD eA eB
    have ax := idv_dvI hp0 hx
    have ay := idv_dvI hp0 hy
    have hN := eq_of_ieq eN
    generalize dvI p x = a at ax ⊢
    generalize dvI p y = b at ay ⊢
    have hab : Nf (c' + 1) a b = (m : Int) := by
      rw [ax, ay, Nf_smul] at hN
      have e2 : (p : Int) * ((p : Int) * Nf (c' + 1) a b) = (p : Int) * ((p : Int) * (m : Int)) := by
        rw [show (p : Int) * ((p : Int) * Nf (c' + 1) a b) = (p : Int) * (p : Int) * Nf (c' + 1) a b by lib_int, hN]; rfl
      exact cancel_int hpI (cancel_int hpI e2)
    have hb := Nf_bound c' m _ _ hab
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hab, ieq_self], ?_⟩
    show ((p : Int) * a, (p : Int) * b) = (x, y)
    rw [← ax, ← ay]

include hp hp1 hP hD in
theorem split_ndvd {n : Nat} (hn : ¬ p ∣ n) : RZ c' (p * n) = RZ c' n + RZ c' n := by
  have h := rel_C hp hp1 hP n
  rw [C_zero hp hp1 hP hD hn, Nat.add_zero] at h
  exact h

include hp hp1 hP hD in
theorem split_dvd (m : Nat) : RZ c' (p * (p * m)) + RZ c' m = RZ c' (p * m) + RZ c' (p * m) := by
  have h := rel_C hp hp1 hP (p * m)
  rw [C_eq hp hp1 hP hD m] at h
  exact h

end

end LibNormPiD

#print axioms LibNormPiD.rel_C
#print axioms LibNormPiD.cnt_zero
#print axioms LibNormPiD.C_zero
#print axioms LibNormPiD.C_eq
#print axioms LibNormPiD.split_ndvd
#print axioms LibNormPiD.split_dvd
