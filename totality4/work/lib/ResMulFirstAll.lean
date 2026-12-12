/-
  lib/ResMulFirstAll.lean — T46 shared library: multiplicativity of the resultant in the first argument for
  every g:  Res_n(f1 f2, g) = Res_n(f1, g) · Res_n(f2, g)  for f1, f2 monic and deg g ≤ n (any commutative ring).
  Route: G = g + x^(n+1) f1 f2 is monic of degree n + 1 + deg(f1 f2); lib/ResTop.res_mod replaces g by G in
  each of the three resultants (signs ((−1)^m)^(M+1)), and lib/ResMulGen.res_mul_first_gen splits Res(f1 f2, G).
    cf_mulP_zs        cf (p q) j = Σ_(k < |p|) p_k · cf (x^k q) j
    cf_mulP_comm      cf (p q) j = cf (q p) j
    cf_mulP_shift     cf ((x^k p) q) j = cf (x^k (p q)) j
    cf_zeros_top      cf (x^k L) (k + j) = cf L j
    monic_mul         f1 f2 monic ⇒ f1 f2 monic, of length p1 + p2 + 3
    res_mul_first_all the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMulGen
import lib.MonicDeg
import lib.MacMahon

namespace LibResMulFirstAll
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResSwap LibResTop LibCfMul LibSylvScal

variable {R : Type} (K : CRing R)

theorem cf_mulP_zs (q : List R) : ∀ (p : List R) (j : Nat),
    cf K (mulP K p q) j = sum (toSemi K) (fun k => K.mul (cf K p k) (cf K (zeros K k ++ q) j)) (rng p.length)
  | [], _ => rfl
  | a :: p, 0 => by
    show cf K (addP K (mulC K a q) (K.zero :: mulP K p q)) 0 = sum (toSemi K) (fun k => K.mul (cf K (a :: p) k) (cf K (zeros K k ++ q) 0)) (rng (p.length + 1))
    rw [cf_addP, cf_mulC, LibResMulB.sum_first K _ p.length,
      LibResMulB.sum_none K (fun k => K.mul (cf K (a :: p) (k + 1)) (cf K (zeros K (k + 1) ++ q) 0)) p.length
        (fun k _ => by show K.mul (cf K p k) K.zero = K.zero; lib_ring)]
    show K.add (K.mul a (cf K q 0)) K.zero = K.add (K.mul a (cf K q 0)) K.zero
    rfl
  | a :: p, j + 1 => by
    show cf K (addP K (mulC K a q) (K.zero :: mulP K p q)) (j + 1) = sum (toSemi K) (fun k => K.mul (cf K (a :: p) k) (cf K (zeros K k ++ q) (j + 1))) (rng (p.length + 1))
    rw [cf_addP, cf_mulC, LibResMulB.sum_first K _ p.length]
    show K.add (K.mul a (cf K q (j + 1))) (cf K (mulP K p q) j) = K.add (K.mul a (cf K q (j + 1))) _
    rw [cf_mulP_zs q p j]
    rfl

theorem add_sub_r : ∀ i u : Nat, i + u - u = i
  | _, 0 => rfl
  | i, u + 1 => (Nat.succ_sub_succ (i + u) u).trans (add_sub_r i u)

theorem sub_sub_self' (i j : Nat) (h : i ≤ j) : j - (j - i) = i := by
  obtain ⟨u, hu⟩ := Nat.le.dest h
  rw [← hu, add_sub_left' i u]
  exact add_sub_r i u

theorem cf_mulP_comm (p q : List R) (j : Nat) : cf K (mulP K p q) j = cf K (mulP K q p) j := by
  rw [cf_mulP, cf_mulP, LibMacMahon.sum_rev K (fun i => K.mul (cf K q i) (cf K p (j - i))) j]
  exact sum_ext_mem (toSemi K) _ _ (rng (j + 1)) (fun i hi => by
    have hij : i ≤ j := Nat.le_of_lt_succ (LibBinom.mem_rng hi)
    show K.mul (cf K p i) (cf K q (j - i)) = K.mul (cf K q (j - i)) (cf K p (j - (j - i)))
    rw [sub_sub_self' i j hij]; lib_ring)

theorem cf_mulP_shift (q : List R) : ∀ (k : Nat) (p : List R) (j : Nat),
    cf K (mulP K (zeros K k ++ p) q) j = cf K (zeros K k ++ mulP K p q) j
  | 0, _, _ => rfl
  | k + 1, p, 0 => by
    show cf K (addP K (mulC K K.zero q) (K.zero :: mulP K (zeros K k ++ p) q)) 0 = K.zero
    rw [cf_addP, cf_mulC]
    show K.add (K.mul K.zero (cf K q 0)) K.zero = K.zero
    lib_ring
  | k + 1, p, j + 1 => by
    show cf K (addP K (mulC K K.zero q) (K.zero :: mulP K (zeros K k ++ p) q)) (j + 1) = cf K (zeros K k ++ mulP K p q) j
    rw [cf_addP, cf_mulC]
    show K.add (K.mul K.zero (cf K q (j + 1))) (cf K (mulP K (zeros K k ++ p) q) j) = _
    rw [cf_mulP_shift q k p j]
    lib_ring

theorem cf_zeros_top (L : List R) : ∀ (k j : Nat), cf K (zeros K k ++ L) (k + j) = cf K L j
  | 0, j => by rw [Nat.zero_add]; rfl
  | k + 1, j => by
    rw [show k + 1 + j = (k + j) + 1 by lib_nat]
    exact cf_zeros_top L k j

theorem cf_one_mul (F : List R) (j : Nat) : cf K (mulP K [K.one] F) j = cf K F j := by
  show cf K (addP K (mulC K K.one F) [K.zero]) j = _
  rw [cf_addP, cf_mulC]
  have h0 : cf K [K.zero] j = K.zero := by
    cases j with
    | zero => rfl
    | succ j => rfl
  rw [h0]; lib_ring

theorem monic_mul (p1 p2 : Nat) (f1 f2 : List R) (hf1 : f1.length = p1 + 2) (hf2 : f2.length = p2 + 2)
    (hm1 : cf K f1 (p1 + 1) = K.one) (hm2 : cf K f2 (p2 + 1) = K.one) :
    And ((mulP K f1 f2).length = (p1 + p2 + 1 + 1) + 1) (cf K (mulP K f1 f2) (p1 + p2 + 1 + 1) = K.one) := by
  refine ⟨?_, ?_⟩
  · cases f1 with
    | nil => exact absurd hf1 (fun h => nomatch h)
    | cons a p =>
      have hp : p.length = p1 + 1 := Nat.succ.inj hf1
      rw [LibResMulG.len_mulP K (p2 + 1) f2 hf2 a p, hp]; lib_nat
  · have e := LibMonicDeg.top_coeff K p1 f1 f2 hf1 hm1 (p2 + 1)
    rw [hm2, LibResMulB.sum_none K _ (p1 + 1) (fun i hi => by
      obtain ⟨u, hu⟩ := Nat.le.dest hi
      have hidx : p1 + 1 + (p2 + 1) - i = p2 + 2 + u := by
        rw [show p1 + 1 + (p2 + 1) = i + (p2 + 2 + u) by rw [← hu]; lib_nat]; exact add_sub_left' i _
      rw [hidx, cf_ge K f2 _ (by rw [hf2]; exact Nat.le_add_right _ u)]
      lib_ring)] at e
    rw [show p1 + p2 + 1 + 1 = p1 + 1 + (p2 + 1) by lib_nat, e]
    lib_ring

/-- **Res_n(f1 f2, g) = Res_n(f1, g) · Res_n(f2, g)** for f1, f2 monic of degrees p1 + 1, p2 + 1 and deg g ≤ n. -/
theorem res_mul_first_all (n p1 p2 : Nat) (f1 f2 g : List R) (hf1 : f1.length = p1 + 2) (hf2 : f2.length = p2 + 2)
    (hm1 : cf K f1 (p1 + 1) = K.one) (hm2 : cf K f2 (p2 + 1) = K.one) (hg : g.length ≤ n + 1) :
    det K (n + (p1 + p2 + 1 + 1)) (sylv K n (mulP K f1 f2) g)
      = K.mul (det K (n + (p1 + 1)) (sylv K n f1 g)) (det K (n + (p2 + 1)) (sylv K n f2 g)) := by
  have hFF := monic_mul K p1 p2 f1 f2 hf1 hf2 hm1 hm2
  have hz : ∀ j, n + 1 ≤ j → cf K g j = K.zero := fun j hj => cf_ge K g j (Nat.le_trans hg hj)
  have hlenX : (zeros K (n + 1) ++ mulP K f1 f2).length = (n + (p1 + p2 + 1 + 1)) + 2 := by
    rw [len_zeros_app, hFF.1]; lib_nat
  have hG : (addP K g (zeros K (n + 1) ++ mulP K f1 f2)).length = (n + (p1 + p2 + 1 + 1)) + 2 := by
    rw [LibResMulG.len_addP_le' K _ _ (by rw [hlenX]; exact Nat.le_trans hg (Nat.le_trans (Nat.le_add_right (n + 1) (p1 + p2 + 1 + 1 + 1))
      (Nat.le_of_eq (by lib_nat)))), hlenX]
  have hGm : cf K (addP K g (zeros K (n + 1) ++ mulP K f1 f2)) (n + (p1 + p2 + 1 + 1) + 1) = K.one := by
    rw [cf_addP, hz (n + (p1 + p2 + 1 + 1) + 1) (Nat.le_trans (Nat.le_add_right (n + 1) (p1 + p2 + 1 + 1)) (Nat.le_of_eq (by lib_nat))),
      show n + (p1 + p2 + 1 + 1) + 1 = (n + 1) + (p1 + p2 + 1 + 1) by lib_nat, cf_zeros_top, hFF.2]
    lib_ring
  -- the three reductions
  have hgF : ∀ j, cf K (addP K g (zeros K (n + 1) ++ mulP K f1 f2)) j
      = K.add (cf K g j) (sum (toSemi K) (fun k => K.mul (cf K (zeros K (n + 1) ++ [K.one]) k)
          (cf K (zeros K k ++ mulP K f1 f2) j)) (rng (n + 2))) := fun j => by
    rw [cf_addP]
    refine congrArg (K.add _) ?_
    have hl : (zeros K (n + 1) ++ [K.one]).length = n + 2 := len_zeros_app K _ (n + 1)
    rw [← hl, ← cf_mulP_zs, cf_mulP_shift]
    exact cf_zeros_congr K _ _ (fun c => (cf_one_mul K _ c).symm) (n + 1) j
  have hg1 : ∀ j, cf K (addP K g (zeros K (n + 1) ++ mulP K f1 f2)) j
      = K.add (cf K g j) (sum (toSemi K) (fun k => K.mul (cf K (zeros K (n + 1) ++ f2) k)
          (cf K (zeros K k ++ f1) j)) (rng (n + 1 + (p2 + 2)))) := fun j => by
    rw [cf_addP]
    refine congrArg (K.add _) ?_
    have hl : (zeros K (n + 1) ++ f2).length = n + 1 + (p2 + 2) := by rw [len_zeros_app, hf2]
    rw [← hl, ← cf_mulP_zs, cf_mulP_shift]
    exact cf_zeros_congr K _ _ (fun c => cf_mulP_comm K f1 f2 c) (n + 1) j
  have hg2 : ∀ j, cf K (addP K g (zeros K (n + 1) ++ mulP K f1 f2)) j
      = K.add (cf K g j) (sum (toSemi K) (fun k => K.mul (cf K (zeros K (n + 1) ++ f1) k)
          (cf K (zeros K k ++ f2) j)) (rng (n + 1 + (p1 + 2)))) := fun j => by
    rw [cf_addP]
    refine congrArg (K.add _) ?_
    have hl : (zeros K (n + 1) ++ f1).length = n + 1 + (p1 + 2) := by rw [len_zeros_app, hf1]
    rw [← hl, ← cf_mulP_zs, cf_mulP_shift]
  have e0 : det K ((n + (p1 + p2 + 1 + 1) + 1) + (p1 + p2 + 1 + 1))
        (sylv K (n + (p1 + p2 + 1 + 1) + 1) (mulP K f1 f2) (addP K g (zeros K (n + 1) ++ mulP K f1 f2)))
      = K.mul (pw K (sg K (p1 + p2 + 1 + 1)) (p1 + p2 + 1 + 1 + 1)) (det K (n + (p1 + p2 + 1 + 1)) (sylv K n (mulP K f1 f2) g)) :=
    res_mod K n (p1 + p2 + 1 + 1 + 1) (p1 + p2 + 1 + 1) (n + 2) (mulP K f1 f2) g _ _ hFF.1 hFF.2 hz
      (Nat.le_of_eq (by lib_nat)) hgF
  have e1 : det K ((n + (p1 + p2 + 1 + 1) + 1) + (p1 + 1))
        (sylv K (n + (p1 + p2 + 1 + 1) + 1) f1 (addP K g (zeros K (n + 1) ++ mulP K f1 f2)))
      = K.mul (pw K (sg K (p1 + 1)) (p1 + p2 + 1 + 1 + 1)) (det K (n + (p1 + 1)) (sylv K n f1 g)) :=
    res_mod K n (p1 + p2 + 1 + 1 + 1) (p1 + 1) (n + 1 + (p2 + 2)) f1 g _ _ hf1 hm1 hz
      (Nat.le_of_eq (by lib_nat)) hg1
  have e2 : det K ((n + (p1 + p2 + 1 + 1) + 1) + (p2 + 1))
        (sylv K (n + (p1 + p2 + 1 + 1) + 1) f2 (addP K g (zeros K (n + 1) ++ mulP K f1 f2)))
      = K.mul (pw K (sg K (p2 + 1)) (p1 + p2 + 1 + 1 + 1)) (det K (n + (p2 + 1)) (sylv K n f2 g)) :=
    res_mod K n (p1 + p2 + 1 + 1 + 1) (p2 + 1) (n + 1 + (p1 + 2)) f2 g _ _ hf2 hm2 hz
      (Nat.le_of_eq (by lib_nat)) hg2
  have hmul := LibResMulGen.res_mul_first_gen K p1 p2 (n + (p1 + p2 + 1 + 1)) f1 f2 _ hf1 hf2 hG hGm
  rw [e0, e1, e2] at hmul
  have hs : K.mul (pw K (sg K (p1 + 1)) (p1 + p2 + 1 + 1 + 1)) (pw K (sg K (p2 + 1)) (p1 + p2 + 1 + 1 + 1))
      = pw K (sg K (p1 + p2 + 1 + 1)) (p1 + p2 + 1 + 1 + 1) := by
    rw [sg_pw, sg_pw, sg_pw, ← sg_add]
    exact congrArg (sg K) (by lib_nat)
  have hsq : K.mul (pw K (sg K (p1 + p2 + 1 + 1)) (p1 + p2 + 1 + 1 + 1)) (pw K (sg K (p1 + p2 + 1 + 1)) (p1 + p2 + 1 + 1 + 1)) = K.one := by
    rw [sg_pw, sg_sq]
  generalize pw K (sg K (p1 + 1)) (p1 + p2 + 1 + 1 + 1) = s1 at hmul hs
  generalize pw K (sg K (p2 + 1)) (p1 + p2 + 1 + 1 + 1) = s2 at hmul hs
  generalize pw K (sg K (p1 + p2 + 1 + 1)) (p1 + p2 + 1 + 1 + 1) = s at hmul hs hsq
  generalize det K (n + (p1 + p2 + 1 + 1)) (sylv K n (mulP K f1 f2) g) = A at hmul ⊢
  generalize det K (n + (p1 + 1)) (sylv K n f1 g) = B at hmul ⊢
  generalize det K (n + (p2 + 1)) (sylv K n f2 g) = C at hmul ⊢
  calc A = K.mul (K.mul s s) A := by rw [hsq]; lib_ring
    _ = K.mul s (K.mul s A) := by lib_ring
    _ = K.mul s (K.mul (K.mul s1 B) (K.mul s2 C)) := by rw [hmul]
    _ = K.mul s (K.mul (K.mul s1 s2) (K.mul B C)) := by lib_ring
    _ = K.mul (K.mul s s) (K.mul B C) := by rw [hs]; lib_ring
    _ = K.mul B C := by rw [hsq]; lib_ring

theorem demo_rmfa : det LibInt.intR (2 + 3) (sylv LibInt.intR 2 (mulP LibInt.intR [-2, 0, 1] [1, 1]) [3, 0, 1])
    = det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [-2, 0, 1] [3, 0, 1]) * det LibInt.intR (2 + 1) (sylv LibInt.intR 2 [1, 1] [3, 0, 1]) := by
  rfl

end LibResMulFirstAll

#print axioms LibResMulFirstAll.cf_mulP_zs
#print axioms LibResMulFirstAll.add_sub_r
#print axioms LibResMulFirstAll.sub_sub_self'
#print axioms LibResMulFirstAll.cf_mulP_comm
#print axioms LibResMulFirstAll.cf_mulP_shift
#print axioms LibResMulFirstAll.cf_zeros_top
#print axioms LibResMulFirstAll.cf_one_mul
#print axioms LibResMulFirstAll.monic_mul
#print axioms LibResMulFirstAll.res_mul_first_all
#print axioms LibResMulFirstAll.demo_rmfa
