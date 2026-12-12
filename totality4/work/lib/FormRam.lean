/-
  lib/FormRam.lean — T46 shared library (G1547e, two-form framework): inert and ramified primes for an arbitrary
  binary form F (generalising NormP0E).

    inert_zero    p ∣ F(x, y) ⇒ p ∣ x, y  (inert)  ⇒  RF F (pn) = 0 for p ∤ n
    inert_scale   (inert)  ⇒  RF F (p²m) = RF F m
    ram_gen       count_gen package (F, G, A, B) and every representation of a multiple of p has p ∣ B ⇒ RF F (pn) = RF G n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRel

namespace LibFormRam
open LibMod LibSumScale LibGcd LibIntBox LibNormPiA LibFormCount LibFormRel

theorem inert_zero {F : Int → Int → Int} {p : Nat} (hp0 : 0 < p) (hFs : ∀ k a b, F (k * a) (k * b) = k * k * F a b)
    (hI : ∀ x y : Int, IDv (p : Int) (F x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    {n : Nat} (hn : ¬ p ∣ n) : RF F (p * n) = 0 := by
  have hpI := natCast_ne hp0
  refine LibNormPiD.cnt_zero _ _ (fun x y => ?_)
  cases e : ieq (F x y) ((p * n : Nat) : Int)
  · rfl
  · exfalso
    have hN := eq_of_ieq e
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hI x y ⟨(n : Int), by rw [hN]; rfl⟩
    rw [ha, hb, hFs] at hN
    have e2 : (p : Int) * ((p : Int) * F a b) = (p : Int) * (n : Int) := by
      rw [show (p : Int) * ((p : Int) * F a b) = (p : Int) * (p : Int) * F a b by lib_int, hN]; rfl
    exact hn (idv_natAbs ⟨_, (cancel_int hpI e2).symm⟩)

theorem inert_scale {F : Int → Int → Int} {p : Nat} (hp0 : 0 < p) (hFs : ∀ k a b, F (k * a) (k * b) = k * k * F a b)
    (hFb : ∀ (m : Nat) x y, F x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
    (hI : ∀ x y : Int, IDv (p : Int) (F x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    (m : Nat) : RF F (p * (p * m)) = RF F m := by
  have hpI := natCast_ne hp0
  unfold RF
  symm
  refine count_bij_Z _ _ _ _ (fun x y => ((p : Int) * x, (p : Int) * y)) (fun x y => (dvI p x, dvI p y))
    (fun x y _ _ hP' => ?_) (fun x y _ _ hQ => ?_)
  · have hm := eq_of_ieq hP'
    have hN : F ((p : Int) * x) ((p : Int) * y) = ((p * (p * m) : Nat) : Int) := by
      rw [hFs, hm]; show (p : Int) * (p : Int) * (m : Int) = (p : Int) * ((p : Int) * (m : Int)); lib_int
    have hb := hFb (p * (p * m)) _ _ hN
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hN, ieq_self], ?_⟩
    show (dvI p ((p : Int) * x), dvI p ((p : Int) * y)) = (x, y)
    rw [dvI_mul hp0, dvI_mul hp0]
  · have hN := eq_of_ieq hQ
    obtain ⟨hx, hy⟩ := hI x y ⟨((p * m : Nat) : Int), by rw [hN]; rfl⟩
    have ax := idv_dvI hp0 hx
    have ay := idv_dvI hp0 hy
    generalize dvI p x = a at ax ⊢
    generalize dvI p y = b at ay ⊢
    have hab : F a b = (m : Int) := by
      rw [ax, ay, hFs] at hN
      have e2 : (p : Int) * ((p : Int) * F a b) = (p : Int) * ((p : Int) * (m : Int)) := by
        rw [show (p : Int) * ((p : Int) * F a b) = (p : Int) * (p : Int) * F a b by lib_int, hN]; rfl
      exact cancel_int hpI (cancel_int hpI e2)
    have hb := hFb m _ _ hab
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hab, ieq_self], ?_⟩
    show ((p : Int) * a, (p : Int) * b) = (x, y)
    rw [← ax, ← ay]

theorem ram_gen (F G : Int → Int → Int) (A Bm : Int → Int → Int × Int) {p : Nat} (hp0 : 0 < p) (n : Nat)
    (hFb : ∀ (m : Nat) x y, F x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
    (hGb : ∀ (m : Nat) x y, G x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
    (hFA : ∀ x y, F (A x y).1 (A x y).2 = (p : Int) * G x y)
    (hGB : ∀ x y, G (Bm x y).1 (Bm x y).2 = (p : Int) * F x y)
    (hBA1 : ∀ x y, (Bm (A x y).1 (A x y).2).1 = (p : Int) * x)
    (hBA2 : ∀ x y, (Bm (A x y).1 (A x y).2).2 = (p : Int) * y)
    (hAB1 : ∀ x y, (A (Bm x y).1 (Bm x y).2).1 = (p : Int) * x)
    (hAB2 : ∀ x y, (A (Bm x y).1 (Bm x y).2).2 = (p : Int) * y)
    (hA1 : ∀ k a b, (A (k * a) (k * b)).1 = k * (A a b).1)
    (hA2 : ∀ k a b, (A (k * a) (k * b)).2 = k * (A a b).2)
    (hGs : ∀ k a b, G (k * a) (k * b) = k * k * G a b)
    (hR : ∀ x y : Int, IDv (p : Int) (F x y) → divB Bm p x y = true) : RF F (p * n) = RF G n := by
  unfold RF
  rw [← count_gen F G A Bm hp0 n hFb hGb hFA hGB hBA1 hBA2 hAB1 hAB2 hA1 hA2 hGs]
  unfold CntZ
  refine S1_ext _ _ _ (fun i _ => ?_)
  show cond (ieq (F _ _) _) 1 0 = cond (ieq (F _ _) _ && divB Bm p _ _) 1 0
  cases e : ieq (F (dz (p * n) (dv (p * n + p * n + 1) i)) (dz (p * n) (md (p * n + p * n + 1) i))) ((p * n : Nat) : Int)
  · rfl
  · rw [hR _ _ ⟨(n : Int), by rw [eq_of_ieq e]; rfl⟩]; rfl

end LibFormRam

#print axioms LibFormRam.inert_zero
#print axioms LibFormRam.inert_scale
#print axioms LibFormRam.ram_gen
