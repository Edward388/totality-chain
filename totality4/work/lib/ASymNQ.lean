/-
  lib/ASymNQ.lean — T46 shared library (G2565, for agent1 (Sym^n of CM forms at inert primes, all n)):
  q inert with aZ(q²) = −q, Frobenius eigenvalues ±i√q:
    prQ, prQ_inv          the component ψ^j ⊗ |·|^i at q: poly2 0 (c²·(−(−q)^j)) inverts c^m aJ_j(q^m)
                          (c = (−q)^i; the odd coefficients vanish, so the sign of c does not matter)
    compsOQ, compsEQ      the components of Sym^{2r+1} and Sym^{2r} (the last one of Sym^{2r} is (χ_d |·|)^r, value (−q)^r)
    symNQ_odd, symNQ_even L(Sym^n f) factors at q, for every n
    cv_deg, poly2_deg, degO, degE, degOQ, degEQ   the Sym^n Euler polynomial has degree ≤ n + 1 (split and inert)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymNL

namespace LibASymNQ
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibASymNL LibInertA

section inert
variable (k e : Nat) (q : Nat)

def prQ (c : Int) (j : Nat) : Pair :=
  (poly2 (c * 0) (c * c * -powZ (-(q : Int)) j), fun m => powZ c m * (aJ k e j (pN q m)).1)

def compsOQ : Int → Nat → List Pair
  | c, 0 => [prQ k e q c 1]
  | c, r + 1 => prQ k e q c (2 * (r + 1) + 1) :: compsOQ (c * -(q : Int)) r

def compsEQ : Int → Nat → List Pair
  | c, 0 => [(poly2 c 0, fun m => powZ c m)]
  | c, r + 1 => prQ k e q c (2 * (r + 1)) :: compsEQ (c * -(q : Int)) r

end inert

theorem prQ_inv (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (c : Int) (j : Nat) :
    ∀ n, cv intR (prQ k e q c j).1 (prQ k e q c j).2 n = dl intR 1 n := fun n => by
  show cv intR (poly2 (c * 0) (c * c * -powZ (-(q : Int)) j)) (fun m => powZ c m * (aJ k e j (pN q m)).1) n = _
  rw [cv_ext intR n _ _ (fun m => powZ c m * (aJ k e j (pN q m)).1) (V (c * 0) (c * c * -powZ (-(q : Int)) j))
    (fun _ => rfl) (fun m => by
      show powZ c m * (aJ k e j (pN q m)).1 = _
      rw [aJ_inert_Vj k e j h1d hp hn hpm hK q h1 hI hqd hneg m]
      exact (v_scale c _ _ m).1)]
  exact inv_V _ _ n

/-- **Sym^{2r+1} of a CM form at an inert prime.** -/
theorem symNQ_odd (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) :
    ∀ r c n, cv intR (prodF (compsOQ k e q c r)) (prodS (compsOQ k e q c r)) n = dl intR 1 n := by
  intro r
  have hall : ∀ r c, AllInv (compsOQ k e q c r) := by
    intro r
    induction r with
    | zero => intro c; exact ⟨prQ_inv k e h1d hp hn hpm hK q h1 hI hqd hneg c 1, trivial⟩
    | succ r ih => intro c; exact ⟨prQ_inv k e h1d hp hn hpm hK q h1 hI hqd hneg c _, ih _⟩
  intro c
  exact inv_list _ (hall r c)

/-- **Sym^{2r} of a CM form at an inert prime.** -/
theorem symNQ_even (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) :
    ∀ r c n, cv intR (prodF (compsEQ k e q c r)) (prodS (compsEQ k e q c r)) n = dl intR 1 n := by
  intro r
  have hall : ∀ r c, AllInv (compsEQ k e q c r) := by
    intro r
    induction r with
    | zero =>
      intro c
      refine ⟨fun n => ?_, trivial⟩
      show cv intR (poly2 c 0) (fun m => powZ c m) n = _
      rw [cv_ext intR n _ _ (fun m => powZ c m) (V c 0) (fun _ => rfl) (fun m => (geo_V c m).1)]
      exact inv_V _ _ n
    | succ r ih => intro c; exact ⟨prQ_inv k e h1d hp hn hpm hK q h1 hI hqd hneg c _, ih _⟩
  intro c
  exact inv_list _ (hall r c)

theorem cv_deg : ∀ (a : Nat) (f g : Nat → Int) (b : Nat), (∀ i, a < i → f i = 0) → (∀ i, b < i → g i = 0) →
    ∀ k, a + b < k → cv intR f g k = 0
  | _, _, _, _, _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, f, g, b, hf, hg, k + 1, h => by
    show f 0 * g (k + 1) + cv intR (fun i => f (i + 1)) g k = 0
    have hb : b < k + 1 := by rw [Nat.zero_add] at h; exact h
    rw [hg (k + 1) hb, cv_zeroL k (fun i => f (i + 1)) g (fun i => hf (i + 1) (Nat.succ_pos i))]
    lib_int
  | a + 1, f, g, b, hf, hg, k + 1, h => by
    show f 0 * g (k + 1) + cv intR (fun i => f (i + 1)) g k = 0
    have h' : a + b < k := Nat.lt_of_succ_lt_succ (by rw [show a + 1 + b = a + b + 1 by lib_nat] at h; exact h)
    have hb : b < k + 1 := Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left b a) h')
    rw [hg (k + 1) hb, cv_deg a (fun i => f (i + 1)) g b (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)) hg k h']
    lib_int

theorem poly2_deg (t p : Int) : ∀ i, 2 < i → poly2 t p i = 0
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, h => absurd h (Nat.lt_irrefl 2)
  | _ + 3, _ => rfl

theorem lin_deg (c : Int) : ∀ i, 1 < i → poly2 c 0 i = 0
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (Nat.lt_irrefl 1)
  | 2, _ => rfl
  | _ + 3, _ => rfl

theorem dl_deg : ∀ i, 0 < i → dl intR (1 : Int) i = 0
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _ => rfl

/-- **Degree of the split Sym^{2r+1} Euler polynomial.** -/
theorem degO (k e p : Nat) (T : Int) : ∀ r c i, 2 * (r + 1) < i → prodF (compsO k e p T c r) i = 0
  | 0, c, i, h => cv_deg 2 _ _ 0 (poly2_deg _ _) dl_deg i h
  | r + 1, c, i, h => cv_deg 2 _ _ (2 * (r + 1)) (poly2_deg _ _) (degO k e p T r _) i
      (by rw [show 2 + 2 * (r + 1) = 2 * (r + 1 + 1) by lib_nat]; exact h)

/-- **Degree of the split Sym^{2r} Euler polynomial.** -/
theorem degE (k e p : Nat) (T : Int) : ∀ r c i, 2 * r + 1 < i → prodF (compsE k e p T c r) i = 0
  | 0, c, i, h => cv_deg 1 _ _ 0 (lin_deg c) dl_deg i h
  | r + 1, c, i, h => cv_deg 2 _ _ (2 * r + 1) (poly2_deg _ _) (degE k e p T r _) i
      (by rw [show 2 + (2 * r + 1) = 2 * (r + 1) + 1 by lib_nat]; exact h)

theorem degOQ (k e q : Nat) : ∀ r c i, 2 * (r + 1) < i → prodF (compsOQ k e q c r) i = 0
  | 0, c, i, h => cv_deg 2 _ _ 0 (poly2_deg _ _) dl_deg i h
  | r + 1, c, i, h => cv_deg 2 _ _ (2 * (r + 1)) (poly2_deg _ _) (degOQ k e q r _) i
      (by rw [show 2 + 2 * (r + 1) = 2 * (r + 1 + 1) by lib_nat]; exact h)

theorem degEQ (k e q : Nat) : ∀ r c i, 2 * r + 1 < i → prodF (compsEQ k e q c r) i = 0
  | 0, c, i, h => cv_deg 1 _ _ 0 (lin_deg c) dl_deg i h
  | r + 1, c, i, h => cv_deg 2 _ _ (2 * r + 1) (poly2_deg _ _) (degEQ k e q r _) i
      (by rw [show 2 + (2 * r + 1) = 2 * (r + 1) + 1 by lib_nat]; exact h)

end LibASymNQ

#print axioms LibASymNQ.prQ_inv
#print axioms LibASymNQ.symNQ_odd
#print axioms LibASymNQ.symNQ_even
#print axioms LibASymNQ.cv_deg
#print axioms LibASymNQ.degO
#print axioms LibASymNQ.degE
#print axioms LibASymNQ.degOQ
#print axioms LibASymNQ.degEQ

#print axioms LibASymNQ.poly2_deg
#print axioms LibASymNQ.lin_deg
#print axioms LibASymNQ.dl_deg
