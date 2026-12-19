/-
  lang/CompDet — the Laplace determinant of the (transposed) companion table (LGL P2d-0, K7c, MG9d-3c-3h: towards
  charPoly (mulMatT h θ) = G). For c : ℕ → ℤ and n ≥ 1 the table Base c n is X I − A^T for the companion matrix:
      row i < n − 1 :  x at (i, i),  −1 at (i, i + 1),  0 elsewhere,
      row n − 1     :  c_j at (n − 1, j) for j < n − 1,  x + c_(n−1) at (n − 1, n − 1),
  and E a c n is the same table with the entry (0, 0) replaced by a (+ c_0 when n = 1). The first row of E is
  [a, −1, 0, …, 0], so the first-row expansion (lang/DetPTab.detP_tab) only meets the signs of the columns 0 and 1,
  never the parity of a symbolic column (the core lemmas on n % 2 depend on propext, work/AXIOMS_PROBE.txt). The
  minor of (0, 0) is Base of the shifted coefficients, the minor of (0, 1) is E with a = 0 for c_0, c_2, c_3, …:
      det E a c (k+1) = a · Gc (c ∘ succ) k + c_0                                                     (cdB)
      det Base c n    = Gc c n = c_0 + c_1 x + … + c_(n−1) x^(n−1) + x^n                              (comp_det)
  coefficientwise (congruences modulo 0, lang/DetPZero).
    Gc, Base, E, cz, cf_z0, cf_mul1, cf_one_mul, x_shift, neg_neg, c_one, base_e, minor1_e, cdB, comp_det
  Lean 4 core plus lang/DetPZero; proofs by hand (lib_int), no axioms.
-/
import lang.DetPZero
import lib.IntRing

namespace CompDet

open NumField GalRep CharPolyMod DetPTab DetPZero

/-- c_0 :: c_1 :: … :: c_(n−1) :: [1]. -/
def Gc (c : Nat → Int) : Nat → ZP
  | 0 => [1]
  | n + 1 => c 0 :: Gc (fun j => c (j + 1)) n

/-- X I − A^T for the companion matrix of Gc c n. -/
def Base (c : Nat → Int) (n : Nat) (i j : Nat) : ZP :=
  cond (Nat.beq (i + 1) n) (cond (Nat.beq (j + 1) n) [c j, 1] [c j])
    (cond (Nat.beq j i) [0, 1] (cond (Nat.beq j (i + 1)) [-1] []))

/-- the same table with the entry (0, 0) replaced by a (+ c_0 when n = 1). -/
def E (a : ZP) (c : Nat → Int) (n : Nat) (i j : Nat) : ZP :=
  cond (Nat.beq j 0) (cond (Nat.beq i 0) (addZ a (cond (Nat.beq 1 n) [c 0] [])) (Base c n i 0)) (Base c n i j)

/-- c_0, c_2, c_3, …. -/
def cz (c : Nat → Int) : Nat → Int
  | 0 => c 0
  | j + 1 => c (j + 2)

theorem cf_z0 : ∀ i, cf [0] i = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem cf_mul1 : ∀ (p : ZP) (i : Nat), cf (mulZ p [1]) i = cf p i
  | [], _ => rfl
  | a :: p, 0 => by
    show cf (addZ (scZ a [1]) (0 :: mulZ p [1])) 0 = a
    rw [ZPDeg.cf_addZ, ZPDeg.cf_scZ]
    show a * 1 + 0 = a
    lib_int
  | a :: p, i + 1 => by
    show cf (addZ (scZ a [1]) (0 :: mulZ p [1])) (i + 1) = cf p i
    rw [ZPDeg.cf_addZ, ZPDeg.cf_scZ]
    show a * cf [] i + cf (mulZ p [1]) i = cf p i
    rw [cf_mul1 p i, ZPDeg.cf_nil]
    lib_int

theorem cf_one_mul (p : ZP) (i : Nat) : cf (mulZ [1] p) i = cf p i := by
  show cf (addZ (scZ 1 p) [0]) i = cf p i
  rw [ZPDeg.cf_addZ, ZPDeg.cf_scZ, cf_z0]
  lib_int

/-- **x · p + c_0 = c_0 :: p.** -/
theorem x_shift (p : ZP) (c0 : Int) : PEqMod 0 (addZ (mulZ [0, 1] p) [c0]) (c0 :: p) := fun i =>
  match i with
  | 0 => ⟨0, by
      show cf (addZ (addZ (scZ 0 p) (0 :: mulZ [1] p)) [c0]) 0 - c0 = 0 * 0
      rw [ZPDeg.cf_addZ, ZPDeg.cf_addZ, ZPDeg.cf_scZ]
      show 0 * cf p 0 + 0 + c0 - c0 = 0 * 0
      lib_int⟩
  | i + 1 => ⟨0, by
      show cf (addZ (addZ (scZ 0 p) (0 :: mulZ [1] p)) [c0]) (i + 1) - cf p i = 0 * 0
      rw [ZPDeg.cf_addZ, ZPDeg.cf_addZ, ZPDeg.cf_scZ]
      show 0 * cf p (i + 1) + cf (mulZ [1] p) i + cf [] i - cf p i = 0 * 0
      rw [cf_one_mul, ZPDeg.cf_nil]
      lib_int⟩

/-- **(−1) · ((−1) · p) = p.** -/
theorem neg_neg (p : ZP) : PEqMod 0 (scZ (-1) (mulZ [-1] p)) p := fun i => ⟨0, by
  show cf (scZ (-1) (addZ (scZ (-1) p) [0])) i - cf p i = 0 * 0
  rw [ZPDeg.cf_scZ, ZPDeg.cf_addZ, ZPDeg.cf_scZ, cf_z0]
  lib_int⟩

theorem c_one (c0 : Int) : PEqMod 0 [c0, 1] (addZ [0, 1] [c0]) := fun i =>
  match i with
  | 0 => ⟨0, by
      show c0 - (0 + c0) = 0 * 0
      lib_int⟩
  | 1 => ⟨0, by
      show (1 : Int) - 1 = 0 * 0
      lib_int⟩
  | i + 2 => ⟨0, by
      show cf [] i - cf [] i = 0 * 0
      lib_int⟩

/-- **Base c (k+1) and E [x] c (k+1) agree.** -/
theorem base_e (c : Nat → Int) : ∀ k i j, i < k + 1 → j < k + 1 →
    PEqMod 0 (Base c (k + 1) i j) (E [0, 1] c (k + 1) i j)
  | _, _, _ + 1, _, _ => pm_refl 0 _
  | _, _ + 1, 0, _, _ => pm_refl 0 _
  | 0, 0, 0, _, _ => c_one (c 0)
  | _ + 1, 0, 0, _, _ => pm_refl 0 _

/-- **the minor of the entry (0, 1) of E a c (k+2) is E 0 (cz c) (k+1).** -/
theorem minor1_e (a : ZP) (c : Nat → Int) : ∀ (k i j : Nat), i < k + 1 → j < k + 1 →
    PEqMod 0 (E a c (k + 1 + 1) (i + 1) (skip 1 j)) (E [] (cz c) (k + 1) i j)
  | _, _, _ + 1, _, _ => pm_refl 0 _
  | _, 0, 0, _, _ => pm_refl 0 _
  | 0, _ + 1, 0, hi, _ => absurd (Nat.le_of_succ_le_succ hi) (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, 0, _, _ => pm_refl 0 _

/-- **det E a c (k+1) = a · Gc (c ∘ succ) k + c_0.** -/
theorem cdB : ∀ (k : Nat) (a : ZP) (c : Nat → Int),
    PEqMod 0 (detP (k + 1) (tab (E a c (k + 1)) (k + 1))) (addZ (mulZ a (Gc (fun j => c (j + 1)) k)) [c 0])
  | 0, a, c => by
    rw [detP_tab]
    show PEqMod 0 (addZ (scZ (if 0 % 2 == 0 then 1 else -1) (mulZ (addZ a [c 0]) [1])) []) (addZ (mulZ a [1]) [c 0])
    have h1 : PEqMod 0 (mulZ (addZ a [c 0]) [1]) (addZ a [c 0]) := fun i => ⟨0, by
      rw [cf_mul1]
      lib_int⟩
    have h2 : PEqMod 0 a (mulZ a [1]) := fun i => ⟨0, by
      rw [cf_mul1]
      lib_int⟩
    exact lead_term _ _ [] (IrrEx.pm_trans 0 _ _ _ h1 (pm_add 0 a (mulZ a [1]) [c 0] [c 0] h2 (pm_refl 0 [c 0])))
      (pm_refl 0 [])
  | k + 1, a, c => by
    rw [detP_tab]
    have hA : PEqMod 0 (detP (k + 1) (tab (Base (fun j => c (j + 1)) (k + 1)) (k + 1)))
        (Gc (fun j => c (j + 1)) (k + 1)) :=
      IrrEx.pm_trans 0 _ _ _ (pm_tab 0 (k + 1) _ _ (base_e (fun j => c (j + 1)) k))
        (IrrEx.pm_trans 0 _ _ _ (cdB k [0, 1] (fun j => c (j + 1))) (x_shift _ (c 1)))
    have h1 : PEqMod 0 (detP (k + 1) (tab (fun i j => E a c (k + 1 + 1) (i + 1) (skip 1 j)) (k + 1))) [c 0] :=
      IrrEx.pm_trans 0 _ _ _ (pm_tab 0 (k + 1) _ _ (minor1_e a c k)) (cdB k [] (cz c))
    have hz : Z0 (lapSum (fun j => detP (k + 1) (tab (fun i c' => E a c (k + 1 + 1) (i + 1) (skip j c')) (k + 1)))
        (lst (fun j => E a c (k + 1 + 1) 0 (j + 1 + 1)) k) (0 + 1 + 1)) :=
      lap_zero _ k _ _ (fun _ _ => z_mul_l _ _ (pm_refl 0 []))
    show PEqMod 0 (addZ (scZ (if 0 % 2 == 0 then 1 else -1)
        (mulZ (addZ a []) (detP (k + 1) (tab (Base (fun j => c (j + 1)) (k + 1)) (k + 1)))))
        (addZ (scZ (if (0 + 1) % 2 == 0 then 1 else -1)
          (mulZ [-1] (detP (k + 1) (tab (fun i j => E a c (k + 1 + 1) (i + 1) (skip 1 j)) (k + 1)))))
          (lapSum (fun j => detP (k + 1) (tab (fun i c' => E a c (k + 1 + 1) (i + 1) (skip j c')) (k + 1)))
            (lst (fun j => E a c (k + 1 + 1) 0 (j + 1 + 1)) k) (0 + 1 + 1))))
      (addZ (mulZ a (Gc (fun j => c (j + 1)) (k + 1))) [c 0])
    exact pm_add 0 _ _ _ _
      (IrrEx.pm_trans 0 _ _ _ (sc_one _) (IrrEx.pm_mul2 0 _ _ _ _ (add_nil a) hA))
      (IrrEx.pm_trans 0 _ _ _ (pm_add 0 _ _ _ _ (IrrEx.pm_trans 0 _ _ _ (neg_neg _) h1) hz) (add_nil [c 0]))

/-- **the determinant of the companion table is Gc c n**: c_0 + c_1 x + … + x^n. -/
theorem comp_det : ∀ (n : Nat) (c : Nat → Int), PEqMod 0 (detP n (tab (Base c n) n)) (Gc c n)
  | 0, _ => pm_refl 0 [1]
  | k + 1, c => IrrEx.pm_trans 0 _ _ _ (pm_tab 0 (k + 1) _ _ (base_e c k))
      (IrrEx.pm_trans 0 _ _ _ (cdB k [0, 1] c) (x_shift _ (c 0)))

end CompDet

#print axioms CompDet.Gc
#print axioms CompDet.Base
#print axioms CompDet.E
#print axioms CompDet.cz
#print axioms CompDet.cf_z0
#print axioms CompDet.cf_mul1
#print axioms CompDet.cf_one_mul
#print axioms CompDet.x_shift
#print axioms CompDet.neg_neg
#print axioms CompDet.c_one
#print axioms CompDet.base_e
#print axioms CompDet.minor1_e
#print axioms CompDet.cdB
#print axioms CompDet.comp_det
