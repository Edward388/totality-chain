/-
  lib/ASym2Ram.lean — T46 shared library (G2632–G2633, for agent1 (size of the symmetric square coefficients)):
    cvA, cv_abs     |(f ∗ g)(k)| ≤ Σ |f_i||g_{k−i}|                      (triangle inequality for power series products)
    cvA_le          |f_i| ≤ C P^i, |g_j| ≤ P^j (i, j ≤ k) ⇒ Σ |f_i||g_{k−i}| ≤ (k + 1) C P^k
    chiD_abs        |χ_d(p^m)| ≤ 1 for every prime p
    sym2_pp         every prime p:  |a_{Sym² f}(p^m)| ≤ (m + 1)² p^m
    sym2_ram        class number one, every prime split or inert:  |a_{Sym² f}(n)| ≤ τ(n)² n   (all n > 0)
    sym2_ram7, sym2_ram163
  Here a_{Sym² f} = gEf k e 0 1 = aJ₂ ⋆ (χ_d(n) n) (LibASymNE).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARamGen
import lib.ASymNE
import lib.ARamSym

namespace LibASym2Ram
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibARamanujan LibDirConv LibDirConvPow
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAMult LibARat LibAEuler
  LibAHeckeRel LibAHeckeTp LibFactorStrict LibARSPair2 LibARamGlobal LibAHeckeJ LibAJMult2 LibAJInert LibASym2L
  LibHeckeS LibAJRec LibNormSplit LibASym3G LibARamGen LibASymNE LibASymNG LibAChi LibASym3L

def cvA : (Nat → Int) → (Nat → Int) → Nat → Nat
  | f, g, 0 => (f 0).natAbs * (g 0).natAbs
  | f, g, k + 1 => (f 0).natAbs * (g (k + 1)).natAbs + cvA (fun i => f (i + 1)) g k

theorem cv_abs : ∀ (k : Nat) (f g : Nat → Int), (cv intR f g k).natAbs ≤ cvA f g k
  | 0, f, g => by show (f 0 * g 0).natAbs ≤ _; rw [natAbs_mul]; exact Nat.le_refl _
  | k + 1, f, g => by
    show (f 0 * g (k + 1) + cv intR (fun i => f (i + 1)) g k).natAbs ≤ (f 0).natAbs * (g (k + 1)).natAbs + cvA (fun i => f (i + 1)) g k
    refine Nat.le_trans (natAbs_add_le' _ _) ?_
    rw [natAbs_mul]
    exact Nat.add_le_add (Nat.le_refl _) (cv_abs k _ g)

theorem cvA_le (P : Nat) : ∀ (k : Nat) (C : Nat) (f g : Nat → Int),
    (∀ i, i ≤ k → (f i).natAbs ≤ C * P ^ i) → (∀ j, j ≤ k → (g j).natAbs ≤ P ^ j) → cvA f g k ≤ (k + 1) * C * P ^ k
  | 0, C, f, g, hf, hg => by
    show (f 0).natAbs * (g 0).natAbs ≤ (0 + 1) * C * P ^ 0
    have h := Nat.mul_le_mul (hf 0 (Nat.le_refl 0)) (hg 0 (Nat.le_refl 0))
    refine Nat.le_trans h (Nat.le_of_eq ?_)
    show C * P ^ 0 * P ^ 0 = (0 + 1) * C * P ^ 0
    show C * 1 * 1 = (0 + 1) * C * 1
    lib_nat
  | k + 1, C, f, g, hf, hg => by
    show (f 0).natAbs * (g (k + 1)).natAbs + cvA (fun i => f (i + 1)) g k ≤ (k + 1 + 1) * C * P ^ (k + 1)
    have h1 := Nat.mul_le_mul (hf 0 (Nat.zero_le _)) (hg (k + 1) (Nat.le_refl _))
    have h2 := cvA_le P k (C * P) (fun i => f (i + 1)) g
      (fun i hi => by
        have := hf (i + 1) (Nat.succ_le_succ hi)
        rw [show C * P ^ (i + 1) = C * P * P ^ i by rw [show P ^ (i + 1) = P ^ i * P from rfl]; lib_nat] at this
        exact this)
      (fun j hj => hg j (Nat.le_succ_of_le hj))
    refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
    show C * P ^ 0 * P ^ (k + 1) + (k + 1) * (C * P) * P ^ k = (k + 1 + 1) * C * P ^ (k + 1)
    rw [show P ^ (k + 1) = P ^ k * P from rfl]
    show C * 1 * (P ^ k * P) + (k + 1) * (C * P) * P ^ k = (k + 1 + 1) * C * (P ^ k * P)
    lib_nat

theorem poly2_abs (m : Nat) : (poly2 1 0 m).natAbs ≤ 1 := by
  match m with
  | 0 => exact Nat.le_refl 1
  | 1 => exact Nat.le_refl 1
  | 2 => exact Nat.zero_le 1
  | _ + 3 => exact Nat.zero_le 1

theorem natAbs_powZ_neg1 : ∀ m, (powZ (-1 : Int) m).natAbs = 1
  | 0 => rfl
  | m + 1 => by show (-1 * powZ (-1) m).natAbs = 1; rw [natAbs_mul, natAbs_powZ_neg1 m]; rfl

theorem chiD_abs (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (m : Nat) :
    (chiD k e (p ^ m)).natAbs ≤ 1 := by
  cases LibPrimePow.dvd_dec (e + 1) p (Nat.lt_trans Nat.zero_lt_one h1d) with
  | inl hdp =>
    have hpd : p = e + 1 := by
      cases hpP.2 (e + 1) hdp with
      | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
      | inr h => exact h.symm
    rw [hpd, LibARamSym.chiD_dpow k e h1d hp hK hn (by rw [← hpd]; exact hpP) m]
    exact poly2_abs m
  | inr hndp =>
    have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
    have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
    cases hDich p hpP with
    | inl hs =>
      obtain ⟨π, hπ⟩ := hs
      obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
      obtain ⟨x, y⟩ := π'
      rw [chiD_split k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n m]; exact Nat.le_refl 1
    | inr hI =>
      rw [chiD_inert k e h1d hp hn hpm hK hpP hI hqd (LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd) m,
        natAbs_powZ_neg1]
      exact Nat.le_refl 1

/-- |aJ_2(p^i)| ≤ (i + 1) p^i, from the squared bound. -/
theorem aJ2_abs (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (i : Nat) :
    (aJ k e 2 (p ^ i)).1.natAbs ≤ (i + 1) * p ^ i := by
  have h := local_bound (fun n => (aJ k e 2 n).1) 2 hpP (localJ k e 2 h1d hp hn hpm hK hE hDich p hpP) i
  have hG : ramGw 2 (p ^ i) = (i + 1) * (i + 1) * (p ^ i) ^ 2 := by unfold ramGw; rw [tau_pow hpP i]; rfl
  rw [hG] at h
  apply LibTwoSqUniq.le_of_sq_le
  rw [show (i + 1) * p ^ i * ((i + 1) * p ^ i) = (i + 1) * (i + 1) * (p ^ i) ^ 2 by
    rw [show (p ^ i) ^ 2 = 1 * p ^ i * p ^ i from rfl]; lib_nat]
  exact h

/-- **Symmetric square coefficients at prime powers.** -/
theorem sym2_pp (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (m : Nat) :
    (gEf k e 0 1 (p ^ m)).natAbs ≤ (m + 1) * (m + 1) * p ^ m := by
  have e1 : gEf k e 0 1 (p ^ m) = cv intR (fun i => comp k e 0 2 (p ^ i)) (fun j => lastF k e 1 (p ^ j)) m := by
    show dconv intR (comp k e 0 (2 * (0 + 1))) (gEf k e (0 + 1) 0) (p ^ m) = _
    rw [dconv_pow intR hpP]; rfl
  rw [e1]
  refine Nat.le_trans (cv_abs m _ _) ?_
  rw [show (m + 1) * (m + 1) * p ^ m = (m + 1) * (m + 1) * p ^ m from rfl]
  refine cvA_le p m (m + 1) _ _ (fun i hi => ?_) (fun j _ => ?_)
  · show (powZ ((p ^ i : Nat) : Int) 0 * (aJ k e 2 (p ^ i)).1).natAbs ≤ (m + 1) * p ^ i
    show (1 * (aJ k e 2 (p ^ i)).1).natAbs ≤ (m + 1) * p ^ i
    rw [show (1 : Int) * (aJ k e 2 (p ^ i)).1 = (aJ k e 2 (p ^ i)).1 by lib_int]
    exact Nat.le_trans (aJ2_abs k e h1d hp hn hpm hK hE hDich hpP i) (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi))
  · show (powZ (chiD k e (p ^ j) * ((p ^ j : Nat) : Int)) 1).natAbs ≤ p ^ j
    show (chiD k e (p ^ j) * ((p ^ j : Nat) : Int) * 1).natAbs ≤ p ^ j
    rw [natAbs_mul, natAbs_mul]
    show (chiD k e (p ^ j)).natAbs * (p ^ j) * 1 ≤ p ^ j
    have h := Nat.mul_le_mul_right (p ^ j) (chiD_abs k e h1d hp hn hpm hK hE hDich hpP j)
    rw [Nat.mul_one, Nat.one_mul] at *
    exact h

/-- **Size of the symmetric square coefficients.** -/
theorem sym2_ram (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → (gEf k e 0 1 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * n := fun n hn0 =>
  mult_dom (fun n => (gEf k e 0 1 n).natAbs) ramG
    (fun x y hx hy hc => by
      show (gEf k e 0 1 (x * y)).natAbs = _
      rw [gEf_mult k e hK hMJ 1 0 x y hx hy hc]
      exact natAbs_mul _ _)
    ramG_mult
    (by
      have h := sym2_pp k e h1d hp hn hpm hK hE hDich LibMultUnique.prime2 0
      have hG := ramG_pow LibMultUnique.prime2 0
      rw [Nat.pow_zero] at h hG
      show (gEf k e 0 1 1).natAbs ≤ ramG 1
      rw [hG]; exact h)
    (fun _ j hpP => by
      have h := sym2_pp k e h1d hp hn hpm hK hE hDich hpP (j + 1)
      show _ ≤ ramG _
      rw [ramG_pow hpP]; exact h) n n (Nat.le_refl n) hn0

open LibNormAll in
theorem sym2_ram7 : ∀ n, 0 < n → (gEf 0 6 0 1 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * n :=
  sym2_ram 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amultJ7 dich7

theorem sym2_ram163 : ∀ n, 0 < n → (gEf 39 162 0 1 n).natAbs ≤ (tau n).natAbs * (tau n).natAbs * n :=
  sym2_ram 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163)

end LibASym2Ram

#print axioms LibASym2Ram.cv_abs
#print axioms LibASym2Ram.cvA_le
#print axioms LibASym2Ram.poly2_abs
#print axioms LibASym2Ram.natAbs_powZ_neg1
#print axioms LibASym2Ram.chiD_abs
#print axioms LibASym2Ram.aJ2_abs
#print axioms LibASym2Ram.sym2_pp
#print axioms LibASym2Ram.sym2_ram
#print axioms LibASym2Ram.sym2_ram7
#print axioms LibASym2Ram.sym2_ram163
