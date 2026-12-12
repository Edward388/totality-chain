/-
  lib/NormP0E.lean — T46 shared library (G1535d, theta series of x² + c·y²): inert and ramified primes.

  R = RZ c' (representation numbers of x² + (c'+1)y², LibNormP0B).
    inert_zero      (p ∣ N(w) ⇒ p ∣ w)  and p ∤ n  ⇒  R(pn) = 0
    inert_scale     (p ∣ N(w) ⇒ p ∣ w)  ⇒  R(p·pm) = R(m)
    ram             N(π) = p, (p ∣ N(w) ⇒ π ∣ w)  ⇒  R(pn) = R(n)
    ram_dvd2        c = 2, p = 2, π = √−2: 2 ∣ N(w) ⇒ π ∣ w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormP0D
import lib.PrimeBridge

namespace LibNormP0E
open LibMod LibSumScale LibGcd LibIntBox LibNormPiA LibNormP0B LibNormP0C LibNormP0D

theorem inert_zero {c' p : Nat} (hp0 : 0 < p) (hI : ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    {n : Nat} (hn : ¬ p ∣ n) : RZ c' (p * n) = 0 := by
  have hpI := natCast_ne hp0
  refine LibNormPiD.cnt_zero _ _ (fun x y => ?_)
  cases e : ieq (N0 (c' + 1) x y) ((p * n : Nat) : Int)
  · rfl
  · exfalso
    have hN := eq_of_ieq e
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hI x y ⟨(n : Int), by rw [hN]; rfl⟩
    rw [ha, hb, N0_smul] at hN
    have e2 : (p : Int) * ((p : Int) * N0 (c' + 1) a b) = (p : Int) * (n : Int) := by
      rw [show (p : Int) * ((p : Int) * N0 (c' + 1) a b) = (p : Int) * (p : Int) * N0 (c' + 1) a b by lib_int, hN]; rfl
    exact hn (idv_natAbs ⟨_, (cancel_int hpI e2).symm⟩)

theorem inert_scale {c' p : Nat} (hp0 : 0 < p) (hI : ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    (m : Nat) : RZ c' (p * (p * m)) = RZ c' m := by
  have hpI := natCast_ne hp0
  unfold RZ
  symm
  refine count_bij_Z _ _ _ _ (fun x y => ((p : Int) * x, (p : Int) * y)) (fun x y => (dvI p x, dvI p y))
    (fun x y _ _ hP' => ?_) (fun x y _ _ hQ => ?_)
  · have hm := eq_of_ieq hP'
    have hN : N0 (c' + 1) ((p : Int) * x) ((p : Int) * y) = ((p * (p * m) : Nat) : Int) := by
      rw [N0_smul, hm]; show (p : Int) * (p : Int) * (m : Int) = (p : Int) * ((p : Int) * (m : Int)); lib_int
    have hb := N0_bound c' (p * (p * m)) _ _ hN
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hN, ieq_self], ?_⟩
    show (dvI p ((p : Int) * x), dvI p ((p : Int) * y)) = (x, y)
    rw [dvI_mul hp0, dvI_mul hp0]
  · have hN := eq_of_ieq hQ
    obtain ⟨hx, hy⟩ := hI x y ⟨((p * m : Nat) : Int), by rw [hN]; rfl⟩
    have ax := idv_dvI hp0 hx
    have ay := idv_dvI hp0 hy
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

theorem ram {c' p : Nat} {u v : Int} (hp : N0 (c' + 1) u v = (p : Int)) (hp0 : 0 < p)
    (hR : ∀ x y : Int, IDv (p : Int) (N0 (c' + 1) x y) → piB (c' + 1) u v p x y = true) (n : Nat) : RZ c' (p * n) = RZ c' n := by
  rw [← count_pi c' hp hp0 n]
  unfold RZ CntZ
  refine S1_ext _ _ _ (fun i _ => ?_)
  show cond (ieq (N0 (c' + 1) _ _) _) 1 0 = cond (ieq (N0 (c' + 1) _ _) _ && piB (c' + 1) u v p _ _) 1 0
  cases e : ieq (N0 (c' + 1) (dz (Bx c' (p * n)) (dv (Bx c' (p * n) + Bx c' (p * n) + 1) i))
      (dz (Bx c' (p * n)) (md (Bx c' (p * n) + Bx c' (p * n) + 1) i))) ((p * n : Nat) : Int)
  · rfl
  · rw [hR _ _ ⟨(n : Int), by rw [eq_of_ieq e]; rfl⟩]; rfl

/-- the ramified prime of ℤ[√−2]: 2 ∣ x² + 2y² ⇒ √−2 ∣ x + y√−2 -/
theorem ram_dvd2 : ∀ x y : Int, IDv ((2 : Nat) : Int) (N0 (1 + 1) x y) → piB (1 + 1) 0 1 2 x y = true := by
  intro x y hN
  have h2P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  have hx2 : IDv ((2 : Nat) : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN (LibNormPiC.idv_self ((2 : Nat) : Int)) 1 (-(y * y)))
    (by unfold N0; show x * x = 1 * (x * x + 2 * (y * y)) + -(y * y) * 2; lib_int)
  have hx := (euclid_int h2P.2 hx2).elim id id
  unfold piB
  rw [LibNormP0C.cA1, LibNormP0C.cA2, dB_of (by decide) (LibNormPiC.idv_eq (LibNormPiC.idv_mul_l y (LibNormPiC.idv_self ((2 : Nat) : Int))) (by show (0 : Int) * x + 2 * 1 * y = y * 2; lib_int)),
    dB_of (by decide) (LibNormPiC.idv_eq (LibNormPiC.idv_mul_l (-1) hx) (by lib_int))]
  rfl

end LibNormP0E

#print axioms LibNormP0E.inert_zero
#print axioms LibNormP0E.inert_scale
#print axioms LibNormP0E.ram
#print axioms LibNormP0E.ram_dvd2
