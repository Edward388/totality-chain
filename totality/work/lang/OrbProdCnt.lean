/-
  lang/OrbProdCnt — LGL Shimura step E11, the product fibre count for every prime p = 2 m + 3:
      #{(b, c) ∈ F_p^2 : b c = k} = (p − 1) + p · [k = 0]                                         (prod_count)
  (p − 1 for k ≠ 0, 2 p − 1 for k = 0; checked for p = 3, 5, 7 in lang/OrbCount7). For b ≠ 0 the map c ↦ b c is a
  bijection (lang/Jacobsthal.reindex_mul), so the inner count is 1 (inner_ne); for b = 0 it is p [k = 0] (inner_zero);
  the list of residues has p elements (len_allZ). This is the first general step of the E11 count
  #{M ∈ M_2(F_p) : tr M = t, det M = d} = p^2 + p χ(t^2 − 4 d) (lang/OrbCount2, lang/OrbSquare, lang/SqCount).
    len_allZ, len_L, delta_self, delta_ne, inner_ne, inner_zero, inner_pt, prod_count
  Lean 4 core plus lang/Jacobsthal; proofs by hand (lib_int), no axioms.
-/
import lang.Jacobsthal

namespace OrbProdCnt

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- the residue list allZ n k has k elements. -/
theorem len_allZ (n : Nat) : ∀ k, sumK LibInt.intR (fun _ : Zp n => (1 : Int)) (CMInert.allZ n k) = (k : Int)
  | 0 => rfl
  | k + 1 => by
    show sumK LibInt.intR (fun _ : Zp n => (1 : Int)) (CMInert.allZ n k ++ [mk n k]) = _
    rw [CMInert.sumK_app' LibInt.intR, len_allZ n k]
    show (k : Int) + (1 + 0) = ((k + 1 : Nat) : Int)
    rfl

/-- **the list of all residues mod p has p elements.** -/
theorem len_L : sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) :=
  len_allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)

theorem delta_self (z : Zp (2 * m + 1 + 1)) : delta LibInt.intR z z = 1 := by
  unfold delta
  exact ite_pos' _ _ rfl

theorem delta_ne (y z : Zp (2 * m + 1 + 1)) (h : y ≠ z) : delta LibInt.intR y z = 0 := by
  unfold delta
  exact ite_neg' _ _ h

/-- **b ≠ 0: exactly one c with b c = k.** -/
theorem inner_ne (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b k : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : sumK LibInt.intR (fun c => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul b c) k) (L m) = 1 :=
  (Jacobsthal.reindex_mul m hpr b hb (fun y => delta LibInt.intR y k)).trans
    (CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR k)

/-- **b = 0: p choices of c when k = 0, none otherwise.** -/
theorem inner_zero (k : Zp (2 * m + 1 + 1)) : sumK LibInt.intR (fun c => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero c) k) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR (ring (2 * m + 1 + 1)).zero k := by
  have e : ∀ c : Zp (2 * m + 1 + 1), delta LibInt.intR ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero c) k = delta LibInt.intR (ring (2 * m + 1 + 1)).zero k * 1 := fun c => by
    rw [DetChain.zero_mul']
    show delta LibInt.intR (ring (2 * m + 1 + 1)).zero k = delta LibInt.intR (ring (2 * m + 1 + 1)).zero k * 1
    lib_int
  rw [sumK_ext LibInt.intR _ _ e (L m)]
  have h := (mul_sumK LibInt.intR (delta LibInt.intR (ring (2 * m + 1 + 1)).zero k) (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m)).symm
  have h2 : sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => delta LibInt.intR (ring (2 * m + 1 + 1)).zero k * 1) (L m) = delta LibInt.intR (ring (2 * m + 1 + 1)).zero k * ((2 * m + 1 + 1 + 1 : Nat) : Int) := by
    rw [← len_L m]
    exact h
  rw [h2]
  lib_int

/-- **the inner count as 1 + [b = 0] (p [k = 0] − 1).** -/
theorem inner_pt (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b k : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun c => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul b c) k) (L m) = 1 + delta LibInt.intR b (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR (ring (2 * m + 1 + 1)).zero k - 1) := by
  by_cases hb : b = (ring (2 * m + 1 + 1)).zero
  · rw [hb, inner_zero m k, delta_self m]
    lib_int
  · rw [inner_ne m hpr b k hb, delta_ne m b _ hb]
    lib_int

/-- **#{(b, c) : b c = k} = (p − 1) + p [k = 0].** -/
theorem prod_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (k : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun b => sumK LibInt.intR (fun c => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul b c) k) (L m)) (L m) = (((2 * m + 1 + 1 + 1 : Nat) : Int) - 1) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR (ring (2 * m + 1 + 1)).zero k := by
  rw [sumK_ext LibInt.intR _ _ (fun b => inner_pt m hpr b k) (L m)]
  have hs := sumK_add LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int))
    (fun b => delta LibInt.intR b (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR (ring (2 * m + 1 + 1)).zero k - 1)) (L m)
  have hd := delta_sum LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => ((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR (ring (2 * m + 1 + 1)).zero k - 1) (ring (2 * m + 1 + 1)).zero (L m)
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero
  have e1 : sumK LibInt.intR (fun b => 1 + delta LibInt.intR b (ring (2 * m + 1 + 1)).zero * (((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR (ring (2 * m + 1 + 1)).zero k - 1)) (L m)
      = sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m)
        + sumK LibInt.intR (fun b => delta LibInt.intR b (ring (2 * m + 1 + 1)).zero) (L m) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * delta LibInt.intR (ring (2 * m + 1 + 1)).zero k - 1) :=
    hs.trans (congrArg (fun x => sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m) + x) hd)
  rw [e1, len_L m]
  have hc' : sumK LibInt.intR (fun b => delta LibInt.intR b (ring (2 * m + 1 + 1)).zero) (L m) = 1 := hc
  rw [hc']
  lib_int

end OrbProdCnt

#print axioms OrbProdCnt.len_allZ
#print axioms OrbProdCnt.len_L
#print axioms OrbProdCnt.delta_self
#print axioms OrbProdCnt.delta_ne
#print axioms OrbProdCnt.inner_ne
#print axioms OrbProdCnt.inner_zero
#print axioms OrbProdCnt.inner_pt
#print axioms OrbProdCnt.prod_count
