/-
  lang/Sw4Final — T51 / G4 (b1) at all n, (sw4) **the mass formula: for odd n with 11 ∤ n,
    12 σ(n) = 2 r(n) + r(2n),   r(m) = #{(w₁, w₂) ∈ O² : N w₁ + N w₂ = m},  O = ℤ[(1 + √−11)/2]**.
  σ(n) = Σ_{g primary, N g | n} C(n / N g) (lang/SigBox), C(m) = #{c mod m : m | N c + 1} (lang/CLift.c_rg);
  each j-stable lattice (g, c, m) carries the unimodular form Q = (t, −c, m) with 2 #Q⁻¹(1) + #Q⁻¹(2) = 12
  (lang/LatBij.twelve, the count of v with val = [Q v = k] by ind_val), and the double count lang/Sw4Swap turns
  Σ_{(g, c)} #Q⁻¹(k) into r(k n).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Sw4Swap
import lang.LatBij
import lang.SigBox
import lang.CLift
import lib.RingTac
import lib.IntRing

namespace Sw4Final

open FTAChain DetChain YMChain FiniteRecChain BijCount RangeSplit Sw4Defs Sw4Point Sw4Swap ZMod
open Euc11 (en nrm)

local notation "Z" => LibInt.intR

/-- r(m) on the box of radius Bw N. -/
def r (N kk : Nat) : Int :=
  sumK Z (ListCount.ind (fun w : P4 => en w.1 + en w.2) (Int.ofNat kk * Int.ofNat (N + 1))) (box4 (Bw N))

theorem rg_ext (f g : Nat → Int) : ∀ m, (∀ a, a < m → f a = g a) → sumK Z f (rg m) = sumK Z g (rg m)
  | 0, _ => rfl
  | m + 1, h => by
    show sumK Z f (rg m ++ [m]) = sumK Z g (rg m ++ [m])
    rw [CMInert.sumK_app', CMInert.sumK_app', rg_ext f g m (fun a ha => h a (Nat.lt_trans ha (Nat.lt_succ_self m)))]
    show (Z).add (sumK Z g (rg m)) ((Z).add (f m) (Z).zero) = (Z).add (sumK Z g (rg m)) ((Z).add (g m) (Z).zero)
    rw [h m (Nat.lt_succ_self m)]

/-- **C(m) = Σ_{a, b ∈ rg m} cind m a b.** -/
theorem cn_sum (m : Nat) : SigRC.Cn m = sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) => cind m a b) (rg m)) (rg m) := by
  cases m with
  | zero => rfl
  | succ M =>
    show CMult.C M = _
    rw [CLift.c_rg M]
    apply rg_ext _ _ (M + 1)
    intro a ha
    apply rg_ext _ _ (M + 1)
    intro b hb
    show CMult.ind M (CMult.nf a b) = (if a < M + 1 ∧ b < M + 1 then CMult.ind M (CMult.nf a b) else 0)
    rw [ite_pos' _ _ (And.intro ha hb)]

theorem val_of_q (M : Nat) (t : Int) (a b : Nat) (ht : en (PointUniq.cOf a b) + 1 = Int.ofNat (M + 1) * t)
    (j : Int) (v : P4) (hq : LatBij.Qf t (PointUniq.cOf a b) M v = j) :
    en v.1 + en (QSplit.u v.1 v.2 (PointUniq.cOf a b) (Int.ofNat (M + 1))) = Int.ofNat (M + 1) * j := by
  have s := QSplit.split v.1 v.2 (PointUniq.cOf a b) (Int.ofNat (M + 1)) t
  have hq' : HermChange.Hi t (HnfUnimod.neg (PointUniq.cOf a b)) (Int.ofNat (M + 1)) v.1 v.2 = j := hq
  have h2 : Int.ofNat (M + 1) * t - en (PointUniq.cOf a b) = 1 := by rw [← ht]; lib_int
  rw [hq', h2] at s
  generalize en v.1 = E1 at s ⊢
  generalize en (QSplit.u v.1 v.2 (PointUniq.cOf a b) (Int.ofNat (M + 1))) = E2 at s ⊢
  calc E1 + E2 = E2 + E1 * 1 := by lib_int
    _ = Int.ofNat (M + 1) * j := s.symm

/-- **[Q v = j] = val.** -/
theorem ind_val (M : Nat) (t : Int) (a b : Nat) (ht : en (PointUniq.cOf a b) + 1 = Int.ofNat (M + 1) * t)
    (j : Int) (v : P4) : ListCount.ind (LatBij.Qf t (PointUniq.cOf a b) M) j v = val j (M + 1) a b v := by
  unfold ListCount.ind val
  by_cases hq : LatBij.Qf t (PointUniq.cOf a b) M v = j
  · rw [ite_pos' _ _ hq, ite_pos' _ _ (val_of_q M t a b ht j v hq)]
    rfl
  · rw [ite_neg' _ _ hq, ite_neg' _ _ (fun e => hq (PointUniq.hi_val (PointUniq.cOf a b) v.1 v.2 M t j ht e))]
    rfl

/-- **tt · 12 = 2 tt #{v : val₁} + tt #{v : val₂}.** -/
theorem cell (N : Nat) (g : Int × Int) (x : Nat × Nat) (a b : Nat) :
    (Z).add ((Z).mul 2 ((Z).mul (tt (N + 1) g x a b) (sumK Z (fun (v : P4) => val (Int.ofNat 1) x.2 a b v) (box4 (Sw4Bound.Bv N)))))
      ((Z).mul (tt (N + 1) g x a b) (sumK Z (fun (v : P4) => val (Int.ofNat 2) x.2 a b v) (box4 (Sw4Bound.Bv N))))
      = (Z).mul (tt (N + 1) g x a b) 12 := by
  by_cases htt : tt (N + 1) g x a b = (Z).zero
  · rw [htt]; lib_ring
  · have h1 := UniqSum.left_ne _ _ htt
    have h2 := UniqSum.right_ne _ _ htt
    have c1 := of_delta _ _ h1
    have c2 := of_ite (UniqSum.left_ne _ _ h2)
    obtain ⟨M, hM, ha, hb, t, ht⟩ := cind_ne _ _ _ (UniqSum.right_ne _ _ h2)
    have hB : ∀ jj : Nat, (jj = 1 ∨ jj = 2) → ∀ v : P4, LatBij.Qf t (PointUniq.cOf a b) M v = Int.ofNat jj →
        inB (Sw4Bound.Bv N) v := fun jj hj v hq => by
      have hv := val_of_q M t a b ht _ v hq
      refine Sw4Bound.v_box N jj hj (phi g x.2 a b v) g x a b v ⟨c1, c2, ⟨M, hM, ha, hb, t, ht⟩, ?_, rfl⟩
      rw [hM]; exact hv
    have tw := LatBij.twelve M t (PointUniq.cOf a b) ht (Sw4Bound.Bv N) (hB 1 (Or.inl rfl)) (hB 2 (Or.inr rfl))
    have tw' : (Z).add ((Z).mul 2
        (sumK Z (fun (v : P4) => ListCount.ind (LatBij.Qf t (PointUniq.cOf a b) M) (Int.ofNat 1) v) (box4 (Sw4Bound.Bv N))))
        (sumK Z (fun (v : P4) => ListCount.ind (LatBij.Qf t (PointUniq.cOf a b) M) (Int.ofNat 2) v) (box4 (Sw4Bound.Bv N)))
        = 12 := tw
    rw [hM]
    rw [← sumK_ext Z _ _ (fun (v : P4) => ind_val M t a b ht (Int.ofNat 1) v) (box4 (Sw4Bound.Bv N)),
      ← sumK_ext Z _ _ (fun (v : P4) => ind_val M t a b ht (Int.ofNat 2) v) (box4 (Sw4Bound.Bv N))]
    calc (Z).add ((Z).mul 2 ((Z).mul (tt (N + 1) g x a b)
            (sumK Z (fun (v : P4) => ListCount.ind (LatBij.Qf t (PointUniq.cOf a b) M) (Int.ofNat 1) v) (box4 (Sw4Bound.Bv N)))))
          ((Z).mul (tt (N + 1) g x a b)
            (sumK Z (fun (v : P4) => ListCount.ind (LatBij.Qf t (PointUniq.cOf a b) M) (Int.ofNat 2) v) (box4 (Sw4Bound.Bv N))))
        = (Z).mul (tt (N + 1) g x a b) ((Z).add ((Z).mul 2
            (sumK Z (fun (v : P4) => ListCount.ind (LatBij.Qf t (PointUniq.cOf a b) M) (Int.ofNat 1) v) (box4 (Sw4Bound.Bv N))))
            (sumK Z (fun (v : P4) => ListCount.ind (LatBij.Qf t (PointUniq.cOf a b) M) (Int.ofNat 2) v) (box4 (Sw4Bound.Bv N)))) := by lib_ring
      _ = (Z).mul (tt (N + 1) g x a b) 12 := by rw [tw']

/-- 2 Σ f₁ + Σ f₂ = Σ (2 f₁ + f₂). -/
theorem lin {A : Type} (f1 f2 : A → Int) (l : List A) :
    (Z).add ((Z).mul 2 (sumK Z f1 l)) (sumK Z f2 l) = sumK Z (fun i => (Z).add ((Z).mul 2 (f1 i)) (f2 i)) l := by
  rw [sumK_add Z, mul_sumK Z]

/-- **12 V(n, g) = Σ_{x, a, b} tt · 12.** -/
theorem v12 (N : Nat) (g : Int × Int) :
    (Z).mul 12 (SigBox.V (N + 1) g) = sumK Z (fun (x : Nat × Nat) => sumK Z (fun (a : Nat) => sumK Z (fun (b : Nat) =>
      (Z).mul (tt (N + 1) g x a b) 12) (rg x.2)) (rg x.2)) (ConvMult.dp (N + 1)) := by
  unfold SigBox.V
  rw [mul_sumK Z]
  apply sumK_ext Z
  intro x
  rw [cn_sum x.2, mul_sumK Z, mul_sumK Z, mul_sumK Z]
  apply sumK_ext Z
  intro a
  rw [mul_sumK Z, mul_sumK Z, mul_sumK Z]
  apply sumK_ext Z
  intro b
  unfold tt
  lib_ring

/-- **12 σ(n) = 2 Lsum₁ + Lsum₂.** -/
theorem sig_lsum (N : Nat) (h11 : ¬ md 10 (N + 1) = 0) :
    (Z).mul 12 (SigmaMult.sig (N + 1)) = (Z).add ((Z).mul 2 (Lsum N (Int.ofNat 1))) (Lsum N (Int.ofNat 2)) := by
  rw [SigBox.sig_box (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) h11, mul_sumK Z]
  unfold Lsum
  rw [lin]
  apply sumK_ext Z
  intro g
  rw [v12, lin]
  apply sumK_ext Z
  intro x
  rw [lin]
  apply sumK_ext Z
  intro a
  rw [lin]
  apply sumK_ext Z
  intro b
  exact (cell N g x a b).symm

theorem h11_int (N : Nat) (h11 : ¬ md 10 (N + 1) = 0) : ∀ j : Int, Int.ofNat (N + 1) ≠ 11 * j := fun j hj => by
  obtain ⟨J, hJ⟩ := PointExist.pos_factor 11 j N hj.symm
  rw [hJ] at hj
  have e : N + 1 = (J + 1) * 11 := (Int.ofNat.inj hj).trans (nmul_comm 11 (J + 1))
  exact h11 (dv_md_zero 10 (N + 1) ⟨J + 1, e⟩)

/-- **12 σ(n) = 2 r(n) + r(2n) for odd n = N + 1 with 11 ∤ n.** -/
theorem sw4 (N : Nat) (hodd : ∃ j : Int, Int.ofNat (N + 1) = 2 * j + 1) (h11 : ¬ md 10 (N + 1) = 0) :
    (Z).mul 12 (SigmaMult.sig (N + 1)) = (Z).add ((Z).mul 2 (r N 1)) (r N 2) := by
  rw [sig_lsum N h11]
  unfold r
  rw [swap_all N 1 (Or.inl rfl) (h11_int N h11), swap_all N 2 (Or.inr ⟨rfl, hodd⟩) (h11_int N h11)]

end Sw4Final

#print axioms Sw4Final.r
#print axioms Sw4Final.rg_ext
#print axioms Sw4Final.cn_sum
#print axioms Sw4Final.val_of_q
#print axioms Sw4Final.ind_val
#print axioms Sw4Final.cell
#print axioms Sw4Final.lin
#print axioms Sw4Final.v12
#print axioms Sw4Final.sig_lsum
#print axioms Sw4Final.h11_int
#print axioms Sw4Final.sw4
