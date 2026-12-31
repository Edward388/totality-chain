/-
  ym/LocClose — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l10a): a closed system of inequalities for the differences of the local observables.
  d_k is the difference, between the full box and two half boxes, of the mean of the observable k times the volume; ν_k ≥ 0 are weights and |d_k| ≤ ν_k M is a bound of the family.
    Cl      the system: from any bound M of the family follows b |d_k| ≤ ν_k (a + c M)
    half    a bound 2 a/b + m gives the bound 2 a/b + m/2, when 2 c ≤ b
    small   **so any bound at all, however large, gives |d_k| ≤ ν_k (2 a/b + δ) for every δ > 0**
    fin     **and b |d_k| ≤ 2 ν_k a**
  With b = β the identities of ym/FieldId have this form if the divergence and the remainder are observables of the family; the constant c then depends on the number of steps N.
  That such a family exists for the lattice, with c ≤ β/2, is OPEN; by hand it can hold only while log L is at most of the order of β.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CurlOp
import ym.GridAll
import ym.LimLe
import ym.HaarGenS

namespace LocClose

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec CurlOp
open YMChain (Pos)
open SU2Char (cN)

section
variable {K : Type} (ν d : K → Q) (a b c : Q)

/-- a bound of the family -/
def Bn (M : Q) : Prop := ∀ k, Ab (d k) (ratR.mul (ν k) M)

/-- **the system** -/
def Cl : Prop := ∀ M, ratO.le ratR.zero M → Bn ν d M → ∀ k, Ab (ratR.mul b (d k)) (ratR.mul (ν k) (ratR.add a (ratR.mul c M)))

theorem ab_le (x y z : Q) (h : Ab x y) (k : ratO.le y z) : Ab x z := by
  have e := UVRec.to_sub ratR ratO _ _ k
  constructor
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h.1 e) ?_
    lib_ring
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ h.2 e) ?_
    lib_ring

theorem ab_c (t x y : Q) (t0 : ratO.le ratR.zero t) (h : Ab x y) : Ab (ratR.mul t x) (ratR.mul t y) := by
  constructor
  · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ t0 h.1) ?_
    lib_ring
  · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ t0 h.2) ?_
    lib_ring

variable (n0 : ∀ k, ratO.le ratR.zero (ν k)) (a0 : ratO.le ratR.zero a) (hb : Pos ratR ratO b) (hc : ratO.le (ratR.add c c) b)

/-- 2 a / b -/
def lv : Q := ratR.mul (ratR.add a a) (invQ b)

include a0 hb in
theorem lv_nn : ratO.le ratR.zero (lv a b) := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ a0 a0) (SphPos.inv_pos b hb).1

include n0 in
theorem bn_mono (M M' : Q) (h : ratO.le M M') (k : Bn ν d M) : Bn ν d M' := fun i => ab_le _ _ _ (k i) (by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (n0 i) (UVRec.to_sub ratR ratO _ _ h)) ?_
  lib_ring)

include n0 a0 hb hc in
/-- **the excess is halved** -/
theorem half (H : Cl ν d a b c) (m m' : Q) (m0 : ratO.le ratR.zero m) (hm : ratO.le m (ratR.add m' m')) (h : Bn ν d (ratR.add (lv a b) m)) : Bn ν d (ratR.add (lv a b) m') := fun k => by
  have i : ratR.mul b (invQ b) = ratR.one := mul_invQ b hb.2
  have i0 := (SphPos.inv_pos b hb).1
  have l0 := lv_nn a b a0 hb
  have q := ab_c (invQ b) _ _ i0 (H _ (nn_add ratR ratO _ _ l0 m0) h k)
  have e : ratR.mul (invQ b) (ratR.mul b (d k)) = d k := by
    have e1 : ratR.mul (invQ b) (ratR.mul b (d k)) = ratR.mul (ratR.mul b (invQ b)) (d k) := by lib_ring
    rw [e1, i]
    exact ratR.one_mul _
  rw [e] at q
  refine ab_le _ _ _ q ?_
  apply UVRec.of_sub ratR ratO
  apply hf
  have c1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul (invQ b) (ratR.add c c)))) := by
    have z := ratO.mul_nonneg _ _ i0 (UVRec.to_sub ratR ratO _ _ hc)
    have z1 : ratR.mul (invQ b) (ratR.add b (ratR.neg (ratR.add c c))) = ratR.add (ratR.mul b (invQ b)) (ratR.neg (ratR.mul (invQ b) (ratR.add c c))) := by lib_ring
    rw [z1, i] at z
    exact z
  have c2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (n0 k) c1) (nn_add ratR ratO _ _ l0 m0)
  have c3 := ratO.mul_nonneg _ _ (n0 k) (UVRec.to_sub ratR ratO _ _ hm)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ c2 c3) ?_
  unfold lv
  generalize invQ b = j
  lib_ring

include n0 a0 hb hc in
theorem down (H : Cl ν d a b c) (δ : Q) (d0 : ratO.le ratR.zero δ) : ∀ n, Bn ν d (ratR.add (lv a b) (ratR.mul (cN ratR (n + 1)) δ)) → Bn ν d (ratR.add (lv a b) (ratR.mul (cN ratR 1) δ))
  | 0, h => h
  | n + 1, h => down H δ d0 n (half ν d a b c n0 a0 hb hc H (ratR.mul (cN ratR (n + 2)) δ) (ratR.mul (cN ratR (n + 1)) δ) (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO LimLe.one_pos.1 (n + 2)) d0) (by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO LimLe.one_pos.1 n) d0) ?_
    show ratR.add (ratR.add (ratR.mul (ratR.add ratR.one (cN ratR n)) δ) (ratR.mul (ratR.add ratR.one (cN ratR n)) δ)) (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (cN ratR n))) δ)) = _
    generalize cN ratR n = t
    lib_ring) h)

include n0 a0 hb hc in
/-- **every bound improves to 2 a/b** -/
theorem small (H : Cl ν d a b c) (M : Q) (h : Bn ν d M) (δ : Q) (hδ : Pos ratR ratO δ) : Bn ν d (ratR.add (lv a b) δ) := by
  obtain ⟨n, _, hn⟩ := GridAll.ar M δ hδ
  have l0 := lv_nn a b a0 hb
  have k : ratO.le M (ratR.add (lv a b) (ratR.mul (cN ratR (n + 1)) δ)) := by
    refine ratO.le_trans _ _ _ hn ?_
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ l0 hδ.1) ?_
    show ratR.add (ratR.add (lv a b) (ratR.mul (ratR.add ratR.one (cN ratR n)) δ)) (ratR.neg (ratR.mul (cN ratR n) δ)) = _
    generalize cN ratR n = t
    generalize lv a b = s
    lib_ring
  have q := down ν d a b c n0 a0 hb hc H δ hδ.1 n (bn_mono ν d n0 _ _ k h)
  refine bn_mono ν d n0 _ _ (R2aAbs.leq ratR ratO _ _ ?_) q
  show ratR.add (lv a b) (ratR.mul (ratR.add ratR.one ratR.zero) δ) = _
  generalize lv a b = s
  lib_ring

include n0 a0 hb hc in
/-- **the bound of the differences** -/
theorem fin (H : Cl ν d a b c) (M : Q) (h : Bn ν d M) (k : K) : Ab (ratR.mul b (d k)) (ratR.mul (ν k) (ratR.add a a)) := by
  have lim : ∀ x y : Q, (∀ δ, Pos ratR ratO δ → ratO.le ratR.zero (ratR.add x (ratR.mul y δ))) → ratO.le ratR.zero y → ratO.le ratR.zero x := fun x y f y0 => by
    cases ratO.le_total ratR.zero x with
    | inl p => exact p
    | inr p =>
      cases HaarGenS.q_dec x with
      | inl z =>
        rw [z]
        exact ratO.le_refl _
      | inr z =>
        exfalso
        have o : Pos ratR ratO (ratR.neg x) := ⟨by
          refine of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ p) ?_
          lib_ring, fun e => z (by
          have e2 : x = ratR.neg (ratR.neg x) := by lib_ring
          rw [e2, e]
          lib_ring)⟩
        obtain ⟨t, ht, e⟩ := LimLe.part (ratR.add ratR.one y) (ratR.neg x) (LimLe.pos_add _ _ LimLe.one_pos y0) o
        have g := f t ht
        have s : ratR.add x (ratR.mul y t) = ratR.neg t := by
          have s1 : ratR.add x (ratR.mul y t) = ratR.add (ratR.add (ratR.mul (ratR.add ratR.one y) t) (ratR.neg (ratR.neg x))) (ratR.neg t) := by lib_ring
          rw [s1, e, ratR.add_neg, ratR.zero_add]
        rw [s] at g
        exact ht.2 (ratO.le_antisymm _ _ (by
          refine of_cert ratR ratO _ _ _ g ?_
          lib_ring) ht.1)
  have b0 := hb.1
  have vb : ∀ δ, Pos ratR ratO δ → Ab (ratR.mul b (d k)) (ratR.add (ratR.mul (ν k) (ratR.add a a)) (ratR.mul (ratR.mul b (ν k)) δ)) := fun δ hδ => by
    have q := ab_c b _ _ b0 (small ν d a b c n0 a0 hb hc H M h δ hδ k)
    have e : ratR.mul b (ratR.mul (ν k) (ratR.add (lv a b) δ)) = ratR.add (ratR.mul (ratR.mul b (invQ b)) (ratR.mul (ν k) (ratR.add a a))) (ratR.mul (ratR.mul b (ν k)) δ) := by
      unfold lv
      generalize invQ b = j
      lib_ring
    have i : ratR.mul b (invQ b) = ratR.one := mul_invQ b hb.2
    rw [e, i, ratR.one_mul] at q
    exact q
  have y0 := ratO.mul_nonneg _ _ b0 (n0 k)
  exact ⟨lim _ _ (fun δ hδ => of_cert ratR ratO _ _ _ (vb δ hδ).1 (by lib_ring)) y0, lim _ _ (fun δ hδ => of_cert ratR ratO _ _ _ (vb δ hδ).2 (by lib_ring)) y0⟩
end

end LocClose
#print axioms LocClose.ab_le
#print axioms LocClose.ab_c
#print axioms LocClose.lv_nn
#print axioms LocClose.bn_mono
#print axioms LocClose.half
#print axioms LocClose.down
#print axioms LocClose.small
#print axioms LocClose.fin
