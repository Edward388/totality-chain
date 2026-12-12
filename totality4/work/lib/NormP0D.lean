/-
  lib/NormP0D.lean — T46 shared library (G1535c, theta series of x² + c·y²): the split prime relation.

  π = u + v√−c, N(π) = p prime, p ∤ 4c (c = c' + 1), R = RZ (count of x² + c·y² = n):
    rel_C, C_zero, C_eq   inclusion–exclusion over π ∣ w, π̄ ∣ w
    split_ndvd            p ∤ n ⇒ R(pn) = 2R(n)
    split_dvd             R(p·pm) + R(m) = 2R(pm)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormP0C
import lib.NormPiD

namespace LibNormP0D
open LibMod LibSumScale LibGcd LibIntBox LibNormPiA LibNormP0B LibNormP0C

section
variable {c' : Nat} {u v : Int} {p : Nat}
variable (hp : N0 (c' + 1) u v = (p : Int)) (hp1 : 1 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hD : ¬ p ∣ 4 * (c' + 1))

def Cn (c' : Nat) (u v : Int) (p n : Nat) : Nat :=
  CntZ (fun x y => ieq (N0 (c' + 1) x y) ((p * n : Nat) : Int) && piB (c' + 1) u v p x y && piB (c' + 1) u (-v) p x y)
    (Bx c' (p * n))

include hp hp1 hP in
theorem rel_C (n : Nat) : RZ c' (p * n) + Cn c' u v p n = RZ c' n + RZ c' n := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp1
  have hp' : N0 (c' + 1) u (-v) = (p : Int) := by rw [N_conj]; exact hp
  have h := LibNormPiC.cnt_incl_excl (fun x y => ieq (N0 (c' + 1) x y) ((p * n : Nat) : Int)) (piB (c' + 1) u v p)
    (piB (c' + 1) u (-v) p) (Bx c' (p * n))
    (fun x y hq => cover hp hp0 hp1 hP ⟨(n : Int), by rw [eq_of_ieq hq]; rfl⟩)
  rw [count_pi c' hp hp0 n, count_pi c' hp' hp0 n] at h
  exact h

include hp hp1 hP hD in
theorem C_zero {n : Nat} (hn : ¬ p ∣ n) : Cn c' u v p n = 0 := by
  have hpI := natCast_ne (Nat.lt_trans Nat.zero_lt_one hp1)
  refine LibNormPiD.cnt_zero _ _ (fun x y => ?_)
  cases e : (ieq (N0 (c' + 1) x y) ((p * n : Nat) : Int) && piB (c' + 1) u v p x y && piB (c' + 1) u (-v) p x y)
  · rfl
  · exfalso
    obtain ⟨e12, eB⟩ := LibTwoSqPiQ.and_split e
    obtain ⟨eN, eA⟩ := LibTwoSqPiQ.and_split e12
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := both_dvd hp hp1 hP hD eA eB
    have hN := eq_of_ieq eN
    rw [ha, hb, N0_smul] at hN
    have e2 : (p : Int) * ((p : Int) * N0 (c' + 1) a b) = (p : Int) * (n : Int) := by
      rw [show (p : Int) * ((p : Int) * N0 (c' + 1) a b) = (p : Int) * (p : Int) * N0 (c' + 1) a b by lib_int, hN]; rfl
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
    have hN : N0 (c' + 1) ((p : Int) * x) ((p : Int) * y) = ((p * (p * m) : Nat) : Int) := by
      rw [N0_smul, hm]; show (p : Int) * (p : Int) * (m : Int) = (p : Int) * ((p : Int) * (m : Int)); lib_int
    have hb := N0_bound c' (p * (p * m)) _ _ hN
    obtain ⟨dA, dB'⟩ := dvd_both (c' := c') (u := u) (v := v) hp0 ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · show (ieq (N0 (c' + 1) _ _) _ && piB (c' + 1) u v p _ _ && piB (c' + 1) u (-v) p _ _) = true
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
    have hab : N0 (c' + 1) a b = (m : Int) := by
      rw [ax, ay, N0_smul] at hN
      have e2 : (p : Int) * ((p : Int) * N0 (c' + 1) a b) = (p : Int) * ((p : Int) * (m : Int)) := by
        rw [show (p : Int) * ((p : Int) * N0 (c' + 1) a b) = (p : Int) * (p : Int) * N0 (c' + 1) a b by lib_int, hN]; rfl
      exact cancel_int hpI (cancel_int hpI e2)
    have hb := N0_bound c' m _ _ hab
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

end LibNormP0D

#print axioms LibNormP0D.rel_C
#print axioms LibNormP0D.C_zero
#print axioms LibNormP0D.C_eq
#print axioms LibNormP0D.split_ndvd
#print axioms LibNormP0D.split_dvd
