/-
  lib/NormPiE.lean — T46 shared library (G1518, theta series of x² + xy + c·y²): inert and ramified primes.

  R = RZ c' (representation numbers of x² + xy + (c'+1)y²).
    inert_zero      (p ∣ N(w) ⇒ p ∣ w)  and p ∤ n  ⇒  R(pn) = 0
    inert_scale     (p ∣ N(w) ⇒ p ∣ w)  ⇒  R(p·pm) = R(m)
    ram_dvd         p odd prime, p ∣ 4c' + 3, N(π) = p:  p ∣ N(w) ⇒ π ∣ w
    ram             R(pn) = R(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormPiD

namespace LibNormPiE
open LibMod LibSumScale LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC LibNormPiD

theorem inert_zero {c' p : Nat} (hp0 : 0 < p) (hI : ∀ x y : Int, IDv (p : Int) (Nf (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    {n : Nat} (hn : ¬ p ∣ n) : RZ c' (p * n) = 0 := by
  have hpI := natCast_ne hp0
  refine cnt_zero _ _ (fun x y => ?_)
  cases e : ieq (Nf (c' + 1) x y) ((p * n : Nat) : Int)
  · rfl
  · exfalso
    have hN := eq_of_ieq e
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hI x y ⟨(n : Int), by rw [hN]; rfl⟩
    rw [ha, hb, Nf_smul] at hN
    have e2 : (p : Int) * ((p : Int) * Nf (c' + 1) a b) = (p : Int) * (n : Int) := by
      rw [show (p : Int) * ((p : Int) * Nf (c' + 1) a b) = (p : Int) * (p : Int) * Nf (c' + 1) a b by lib_int, hN]; rfl
    exact hn (idv_natAbs ⟨_, (cancel_int hpI e2).symm⟩)

theorem inert_scale {c' p : Nat} (hp0 : 0 < p) (hI : ∀ x y : Int, IDv (p : Int) (Nf (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
    (m : Nat) : RZ c' (p * (p * m)) = RZ c' m := by
  have hpI := natCast_ne hp0
  unfold RZ
  symm
  refine count_bij_Z _ _ _ _ (fun x y => ((p : Int) * x, (p : Int) * y)) (fun x y => (dvI p x, dvI p y))
    (fun x y _ _ hP' => ?_) (fun x y _ _ hQ => ?_)
  · have hm := eq_of_ieq hP'
    have hN : Nf (c' + 1) ((p : Int) * x) ((p : Int) * y) = ((p * (p * m) : Nat) : Int) := by
      rw [Nf_smul, hm]; show (p : Int) * (p : Int) * (m : Int) = (p : Int) * ((p : Int) * (m : Int)); lib_int
    have hb := Nf_bound c' (p * (p * m)) _ _ hN
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hN, ieq_self], ?_⟩
    show (dvI p ((p : Int) * x), dvI p ((p : Int) * y)) = (x, y)
    rw [dvI_mul hp0, dvI_mul hp0]
  · have hN := eq_of_ieq hQ
    obtain ⟨hx, hy⟩ := hI x y ⟨((p * m : Nat) : Int), by rw [hN]; rfl⟩
    have ax := idv_dvI hp0 hx
    have ay := idv_dvI hp0 hy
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

theorem ram_dvd {c' p : Nat} {u v : Int} (hp : Nf (c' + 1) u v = (p : Int)) (hp0 : 0 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (h2 : ¬ p ∣ 2) (hD : p ∣ 4 * c' + 3) {x y : Int} (hN : IDv (p : Int) (Nf (c' + 1) x y)) :
    piB (c' + 1) u v p x y = true := by
  have hDI : IDv (p : Int) ((4 * c' + 3 : Nat) : Int) := natAbs_idv hD
  -- p ∣ (2x + y)²
  have s1 : IDv (p : Int) ((2 * x + y) * (2 * x + y)) :=
    idv_eq (idv_lin hN hDI 4 (-(y * y))) (by
      unfold Nf; show _ = 4 * (x * x + x * y + ((c' : Int) + 1) * (y * y)) + -(y * y) * (4 * (c' : Int) + 3); lib_int)
  have t := (euclid_int hP s1).elim id id
  -- p ∣ (2u + v)²
  have s2 : IDv (p : Int) ((2 * u + v) * (2 * u + v)) :=
    idv_eq (idv_lin (idv_self (p : Int)) hDI 4 (-(v * v))) (by
      rw [← hp]; unfold Nf; show _ = 4 * (u * u + u * v + ((c' : Int) + 1) * (v * v)) + -(v * v) * (4 * (c' : Int) + 3); lib_int)
  have r := (euclid_int hP s2).elim id id
  -- coordinates of π̄ w: (u + v)x + (c'+1)vy and uy − vx
  have k2 : IDv (p : Int) (u * y - v * x) := idv_eq (idv_lin t r u (-x)) (by lib_int)
  have k1'' : IDv (p : Int) (2 * (2 * ((u + v) * x + ((c' + 1 : Nat) : Int) * v * y))) :=
    idv_eq (idv_lin (idv_lin t r (2 * (u + v)) (-y)) (idv_mul_l v hDI) 1 y) (by
      show 2 * (2 * ((u + v) * x + ((c' : Int) + 1) * v * y))
        = 1 * (2 * (u + v) * (2 * x + y) + -y * (2 * u + v)) + y * (v * (4 * (c' : Int) + 3)); lib_int)
  have n2 : ¬ IDv (p : Int) 2 := fun h => h2 (idv_natAbs h)
  have k1' := (euclid_int hP k1'').resolve_left n2
  have k1 := (euclid_int hP k1').resolve_left n2
  unfold piB; rw [cA1, cA2, dB_of hp0 k1, dB_of hp0 k2]; rfl

theorem ram {c' p : Nat} {u v : Int} (hp : Nf (c' + 1) u v = (p : Int)) (hp0 : 0 < p) (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (h2 : ¬ p ∣ 2) (hD : p ∣ 4 * c' + 3) (n : Nat) : RZ c' (p * n) = RZ c' n := by
  rw [← count_pi c' hp hp0 n]
  unfold RZ CntZ
  refine S1_ext _ _ _ (fun i _ => ?_)
  show cond (ieq (Nf (c' + 1) _ _) _) 1 0 = cond (ieq (Nf (c' + 1) _ _) _ && piB (c' + 1) u v p _ _) 1 0
  cases e : ieq (Nf (c' + 1) (dz (Bx c' (p * n)) (dv (Bx c' (p * n) + Bx c' (p * n) + 1) i))
      (dz (Bx c' (p * n)) (md (Bx c' (p * n) + Bx c' (p * n) + 1) i))) ((p * n : Nat) : Int)
  · rfl
  · rw [ram_dvd hp hp0 hP h2 hD ⟨(n : Int), by rw [eq_of_ieq e]; rfl⟩]; rfl

end LibNormPiE

#print axioms LibNormPiE.inert_zero
#print axioms LibNormPiE.inert_scale
#print axioms LibNormPiE.ram_dvd
#print axioms LibNormPiE.ram
