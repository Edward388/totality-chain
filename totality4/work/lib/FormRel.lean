/-
  lib/FormRel.lean — T46 shared library (G1547d, two-form Hecke framework): the split-prime relation for a pair
  of binary forms (F, G) and a prime p "splitting" into two conjugate multiplications (A, B), (A′, B′).

    RF F n          #{(x, y) : F(x, y) = n}   (box n)
    FPair F G p     the hypotheses: bounds, F(kx, ky) = k²F, both count_gen packages, cover (p ∣ F ⇒ p ∣ B ∨ p ∣ B′),
                    both (p ∣ B and p ∣ B′ ⇒ p ∣ x, y), dvdb (p ∣ x, y ⇒ p ∣ B and p ∣ B′)
    rel             RF F (pn) + C(n) = 2 RF G n,   C(n) = #{F = pn, p ∣ B, p ∣ B′}
    C_zero, C_eq    C(n) = 0 for p ∤ n,   C(pm) = RF F m
    split_ndvd      p ∤ n ⇒ RF F (pn) = 2 RF G n
    split_dvd       RF F (p²m) + RF F m = 2 RF G (pm)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormCount

namespace LibFormRel
open LibMod LibGcd LibIntBox LibNormPiA LibFormCount

def RF (F : Int → Int → Int) (n : Nat) : Nat := CntZ (fun x y => ieq (F x y) (n : Int)) n

structure FPair (F G : Int → Int → Int) (p : Nat) where
  A : Int → Int → Int × Int
  B : Int → Int → Int × Int
  A' : Int → Int → Int × Int
  B' : Int → Int → Int × Int
  hp1 : 1 < p
  hP : ∀ d, d ∣ p → d = 1 ∨ d = p
  hFb : ∀ (m : Nat) x y, F x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m
  hGb : ∀ (m : Nat) x y, G x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m
  hFs : ∀ k a b, F (k * a) (k * b) = k * k * F a b
  hGs : ∀ k a b, G (k * a) (k * b) = k * k * G a b
  hFA : ∀ x y, F (A x y).1 (A x y).2 = (p : Int) * G x y
  hGB : ∀ x y, G (B x y).1 (B x y).2 = (p : Int) * F x y
  hBA1 : ∀ x y, (B (A x y).1 (A x y).2).1 = (p : Int) * x
  hBA2 : ∀ x y, (B (A x y).1 (A x y).2).2 = (p : Int) * y
  hAB1 : ∀ x y, (A (B x y).1 (B x y).2).1 = (p : Int) * x
  hAB2 : ∀ x y, (A (B x y).1 (B x y).2).2 = (p : Int) * y
  hA1 : ∀ k a b, (A (k * a) (k * b)).1 = k * (A a b).1
  hA2 : ∀ k a b, (A (k * a) (k * b)).2 = k * (A a b).2
  hFA' : ∀ x y, F (A' x y).1 (A' x y).2 = (p : Int) * G x y
  hGB' : ∀ x y, G (B' x y).1 (B' x y).2 = (p : Int) * F x y
  hBA1' : ∀ x y, (B' (A' x y).1 (A' x y).2).1 = (p : Int) * x
  hBA2' : ∀ x y, (B' (A' x y).1 (A' x y).2).2 = (p : Int) * y
  hAB1' : ∀ x y, (A' (B' x y).1 (B' x y).2).1 = (p : Int) * x
  hAB2' : ∀ x y, (A' (B' x y).1 (B' x y).2).2 = (p : Int) * y
  hA1' : ∀ k a b, (A' (k * a) (k * b)).1 = k * (A' a b).1
  hA2' : ∀ k a b, (A' (k * a) (k * b)).2 = k * (A' a b).2
  cover : ∀ x y, IDv (p : Int) (F x y) → divB B p x y = true ∨ divB B' p x y = true
  both : ∀ x y, divB B p x y = true → divB B' p x y = true → IDv (p : Int) x ∧ IDv (p : Int) y
  dvdb : ∀ x y, IDv (p : Int) x → IDv (p : Int) y → divB B p x y = true ∧ divB B' p x y = true

variable {F G : Int → Int → Int} {p : Nat} (h : FPair F G p)

def Cn (n : Nat) : Nat :=
  CntZ (fun x y => ieq (F x y) ((p * n : Nat) : Int) && divB h.B p x y && divB h.B' p x y) (p * n)

theorem rel (n : Nat) : RF F (p * n) + Cn h n = RF G n + RF G n := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one h.hp1
  have e := LibNormPiC.cnt_incl_excl (fun x y => ieq (F x y) ((p * n : Nat) : Int)) (divB h.B p) (divB h.B' p) (p * n)
    (fun x y hq => h.cover x y ⟨(n : Int), by rw [eq_of_ieq hq]; rfl⟩)
  rw [count_gen F G h.A h.B hp0 n h.hFb h.hGb h.hFA h.hGB h.hBA1 h.hBA2 h.hAB1 h.hAB2 h.hA1 h.hA2 h.hGs,
    count_gen F G h.A' h.B' hp0 n h.hFb h.hGb h.hFA' h.hGB' h.hBA1' h.hBA2' h.hAB1' h.hAB2' h.hA1' h.hA2' h.hGs] at e
  exact e

theorem C_zero {n : Nat} (hn : ¬ p ∣ n) : Cn h n = 0 := by
  have hpI := natCast_ne (Nat.lt_trans Nat.zero_lt_one h.hp1)
  refine LibNormPiD.cnt_zero _ _ (fun x y => ?_)
  cases e : (ieq (F x y) ((p * n : Nat) : Int) && divB h.B p x y && divB h.B' p x y)
  · rfl
  · exfalso
    obtain ⟨e12, eB⟩ := LibTwoSqPiQ.and_split e
    obtain ⟨eN, eA⟩ := LibTwoSqPiQ.and_split e12
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h.both x y eA eB
    have hN := eq_of_ieq eN
    rw [ha, hb, h.hFs] at hN
    have e2 : (p : Int) * ((p : Int) * F a b) = (p : Int) * (n : Int) := by
      rw [show (p : Int) * ((p : Int) * F a b) = (p : Int) * (p : Int) * F a b by lib_int, hN]; rfl
    exact hn (idv_natAbs ⟨_, (cancel_int hpI e2).symm⟩)

theorem C_eq (m : Nat) : Cn h (p * m) = RF F m := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one h.hp1
  have hpI := natCast_ne hp0
  unfold Cn RF
  symm
  refine count_bij_Z _ _ _ _ (fun x y => ((p : Int) * x, (p : Int) * y)) (fun x y => (dvI p x, dvI p y))
    (fun x y _ _ hP' => ?_) (fun x y _ _ hQ => ?_)
  · have hm := eq_of_ieq hP'
    have hN : F ((p : Int) * x) ((p : Int) * y) = ((p * (p * m) : Nat) : Int) := by
      rw [h.hFs, hm]; show (p : Int) * (p : Int) * (m : Int) = (p : Int) * ((p : Int) * (m : Int)); lib_int
    have hb := h.hFb (p * (p * m)) _ _ hN
    obtain ⟨dA, dB'⟩ := h.dvdb _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · show (ieq (F _ _) _ && divB h.B p _ _ && divB h.B' p _ _) = true
      rw [hN, ieq_self, dA, dB']; rfl
    · show (dvI p ((p : Int) * x), dvI p ((p : Int) * y)) = (x, y)
      rw [dvI_mul hp0, dvI_mul hp0]
  · obtain ⟨e12, eB⟩ := LibTwoSqPiQ.and_split hQ
    obtain ⟨eN, eA⟩ := LibTwoSqPiQ.and_split e12
    obtain ⟨hx, hy⟩ := h.both x y eA eB
    have ax := idv_dvI hp0 hx
    have ay := idv_dvI hp0 hy
    have hN := eq_of_ieq eN
    generalize dvI p x = a at ax ⊢
    generalize dvI p y = b at ay ⊢
    have hab : F a b = (m : Int) := by
      rw [ax, ay, h.hFs] at hN
      have e2 : (p : Int) * ((p : Int) * F a b) = (p : Int) * ((p : Int) * (m : Int)) := by
        rw [show (p : Int) * ((p : Int) * F a b) = (p : Int) * (p : Int) * F a b by lib_int, hN]; rfl
      exact cancel_int hpI (cancel_int hpI e2)
    have hb := h.hFb m _ _ hab
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hab, ieq_self], ?_⟩
    show ((p : Int) * a, (p : Int) * b) = (x, y)
    rw [← ax, ← ay]

include h in
theorem split_ndvd {n : Nat} (hn : ¬ p ∣ n) : RF F (p * n) = RF G n + RF G n := by
  have e := rel h n
  rw [C_zero h hn, Nat.add_zero] at e
  exact e

include h in
theorem split_dvd (m : Nat) : RF F (p * (p * m)) + RF F m = RF G (p * m) + RF G (p * m) := by
  have e := rel h (p * m)
  rw [C_eq h m] at e
  exact e

end LibFormRel

#print axioms LibFormRel.rel
#print axioms LibFormRel.C_zero
#print axioms LibFormRel.C_eq
#print axioms LibFormRel.split_ndvd
#print axioms LibFormRel.split_dvd
