/-
  ym/LimLe — T45, CL1-b3, step 4b, route 3, step 3-4d: inequalities between sequences of rationals up to vanishing errors.
    Le a b     for every δ > 0 eventually a ≤ b + δ
    Eq2 a b    for every δ > 0 eventually |a − b| ≤ δ
    Bd a       |a| has one bound for all indices
    mul_cl     products of close sequences are close when the limits stay bounded
    le_tr      an exact inequality between two sequences passes to sequences close to them
    le_mul, le_cancel   multiplication by a bounded nonnegative sequence, division by one that stays above a positive number
  No limit is formed, so no choice of moduli is needed.  Lean 4 core only, no axioms.
-/
import ym.TrunProd

namespace LimLe

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open RadMom (ab ab_add ab_nn)
open TrunProd (ab_mul2 ab_self)
open YMChain (Pos)

abbrev Sq := Nat → Q

def Le (a b : Sq) : Prop := ∀ δ, Pos ratR ratO δ → ∃ m, ∀ i, ratO.le (a (m + i)) (ratR.add (b (m + i)) δ)

def Eq2 (a b : Sq) : Prop := ∀ δ, Pos ratR ratO δ → ∃ m, ∀ i, ab ratR ratO (ratR.add (a (m + i)) (ratR.neg (b (m + i)))) δ

def Bd (a : Sq) : Prop := ∃ B, ratO.le ratR.zero B ∧ ∀ m, ab ratR ratO (a m) B

/-! ## small numbers -/

section
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot LibExpCauchy LibGeomCauchy

theorem to_nn (b : Q) (h : ratO.le ratR.zero b) : ratPos.nn b := nn_of_eq (by unfold sub; lib_ring) h

theorem inv_nn (C : Q) (hC : Pos ratR ratO C) : ratO.le ratR.zero (invQ C) := by
  have h : ratPos.nn (ratOF.inv C) := LibOF.nn_inv ratR ratPos ratOF _ (to_nn C hC.1) hC.2
  have e : ratOF.inv C = invQ C := rfl
  rw [e] at h
  show ratPos.nn (sub ratR (invQ C) ratR.zero)
  exact nn_of_eq (by unfold sub; lib_ring) h
end

/-- δ is C times a positive number -/
theorem part (C δ : Q) (hC : Pos ratR ratO C) (hδ : Pos ratR ratO δ) : ∃ e, Pos ratR ratO e ∧ ratR.mul C e = δ := by
  have h : ratR.mul C (ratR.mul δ (invQ C)) = δ := by
    have q : ratR.mul C (invQ C) = ratR.one := mul_invQ C hC.2
    refine Eq.trans (b := ratR.mul (ratR.mul C (invQ C)) δ) ?_ ?_
    · generalize invQ C = i
      lib_ring
    · rw [q]
      exact ratR.one_mul δ
  refine ⟨ratR.mul δ (invQ C), ⟨ratO.mul_nonneg _ _ hδ.1 (inv_nn C hC), fun e => hδ.2 ?_⟩, h⟩
  rw [← h, e]
  lib_ring

theorem add_nn (a b : Q) (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) := ExpProdTail.nn_add ratR ratO ha hb

theorem pos_add (a b : Q) (ha : Pos ratR ratO a) (hb : ratO.le ratR.zero b) : Pos ratR ratO (ratR.add a b) := ⟨add_nn a b ha.1 hb, fun e => ha.2 (by
  refine ratO.le_antisymm _ _ ?_ ha.1
  rw [← e]
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ hb (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring)⟩

theorem one_pos : Pos ratR ratO ratR.one := ⟨one_nn, ExpRat.one_ne⟩

theorem two_pos : Pos ratR ratO (ratR.add ratR.one ratR.one) := pos_add _ _ one_pos one_nn

theorem half (δ : Q) (hδ : Pos ratR ratO δ) : ∃ e, Pos ratR ratO e ∧ ratR.add e e = δ := by
  obtain ⟨e, he, h⟩ := part _ δ two_pos hδ
  refine ⟨e, he, Eq.trans ?_ h⟩
  lib_ring

/-- the index after two starting indices -/
theorem two_ix (m m' i : Nat) : m + m' + i = m + (m' + i) ∧ m + m' + i = m' + (m + i) := ⟨by lib_nat, by lib_nat⟩

theorem le_mulr (a b c : Q) (hc : ratO.le ratR.zero c) (h : ratO.le a b) : ratO.le (ratR.mul c a) (ratR.mul c b) := by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ hc (UVRec.to_sub ratR ratO _ _ h)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-! ## the order -/

theorem le_ref (a : Sq) : Le a a := fun δ hδ => ⟨0, fun i => by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ hδ.1 (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring⟩

theorem le_of (a b : Sq) (h : ∀ m, ratO.le (a m) (b m)) : Le a b := fun δ hδ =>
  let ⟨m, k⟩ := le_ref b δ hδ
  ⟨m, fun i => ratO.le_trans _ _ _ (h _) (k i)⟩

theorem le_tran (a b c : Sq) (h : Le a b) (k : Le b c) : Le a c := fun δ hδ => by
  obtain ⟨e, he, e2⟩ := half δ hδ
  obtain ⟨m, hm⟩ := h e he
  obtain ⟨m', hm'⟩ := k e he
  refine ⟨m + m', fun i => ?_⟩
  have p := hm (m' + i)
  have q := hm' (m + i)
  rw [← (two_ix m m' i).1] at p
  rw [← (two_ix m m' i).2] at q
  refine ratO.le_trans _ _ _ p (ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ q (ratO.le_refl e)) (R2aAbs.leq ratR ratO _ _ ?_))
  rw [← e2]
  lib_ring

theorem le_add (a b c d : Sq) (h : Le a b) (k : Le c d) : Le (fun m => ratR.add (a m) (c m)) (fun m => ratR.add (b m) (d m)) := fun δ hδ => by
  obtain ⟨e, he, e2⟩ := half δ hδ
  obtain ⟨m, hm⟩ := h e he
  obtain ⟨m', hm'⟩ := k e he
  refine ⟨m + m', fun i => ?_⟩
  have p := hm (m' + i)
  have q := hm' (m + i)
  rw [← (two_ix m m' i).1] at p
  rw [← (two_ix m m' i).2] at q
  refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ p q) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.add (b (m + m' + i)) (d (m + m' + i))) δ
  rw [← e2]
  lib_ring

theorem le_mul (a b c : Sq) (hc : Bd c) (c0 : ∀ m, ratO.le ratR.zero (c m)) (h : Le a b) : Le (fun m => ratR.mul (c m) (a m)) (fun m => ratR.mul (c m) (b m)) := fun δ hδ => by
  obtain ⟨B, hB, hb⟩ := hc
  obtain ⟨e, he, e2⟩ := part (ratR.add ratR.one B) δ (pos_add _ _ one_pos hB) hδ
  obtain ⟨m, hm⟩ := h e he
  refine ⟨m, fun i => ?_⟩
  show ratO.le (ratR.mul (c (m + i)) (a (m + i))) (ratR.add (ratR.mul (c (m + i)) (b (m + i))) δ)
  refine ratO.le_trans _ _ _ (le_mulr _ _ _ (c0 (m + i)) (hm i)) ?_
  have k := UVRec.to_sub ratR ratO _ _ (hb (m + i)).1
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (add_nn _ _ he.1 (ratO.mul_nonneg _ _ he.1 k)) (R2aAbs.leq ratR ratO _ _ ?_)
  rw [← e2]
  lib_ring

theorem le_cancel (a b c : Sq) (ℓ : Q) (hℓ : Pos ratR ratO ℓ) (cl : ∀ m, ratO.le ℓ (c m)) (h : Le (fun m => ratR.mul (c m) (a m)) (fun m => ratR.mul (c m) (b m))) : Le a b := fun δ hδ => by
  obtain ⟨m, hm⟩ := h (ratR.mul ℓ δ) ⟨ratO.mul_nonneg _ _ hℓ.1 hδ.1, fun e => hδ.2 (by
    refine ratO.le_antisymm _ _ ?_ hδ.1
    have q : ratO.le ratR.zero (ratR.neg δ) := B2Box.nn_cancel ratR ratO ℓ _ hℓ (R2aAbs.leq ratR ratO _ _ (by
      rw [show ratR.mul ℓ (ratR.neg δ) = ratR.neg (ratR.mul ℓ δ) by lib_ring, e]
      lib_ring))
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring)⟩
  refine ⟨m, fun i => ?_⟩
  have p : ratO.le ratR.zero (ratR.add (ratR.add (ratR.mul (c (m + i)) (b (m + i))) (ratR.mul ℓ δ)) (ratR.neg (ratR.mul (c (m + i)) (a (m + i))))) := UVRec.to_sub ratR ratO _ _ (hm i)
  have q := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ (cl (m + i))) hδ.1
  have cp : Pos ratR ratO (c (m + i)) := by
    have r := pos_add ℓ _ hℓ (UVRec.to_sub ratR ratO _ _ (cl (m + i)))
    rw [show ratR.add ℓ (ratR.add (c (m + i)) (ratR.neg ℓ)) = c (m + i) by lib_ring] at r
    exact r
  apply UVRec.of_sub ratR ratO
  refine B2Box.nn_cancel ratR ratO _ _ cp (ratO.le_trans _ _ _ (add_nn _ _ p q) (R2aAbs.leq ratR ratO _ _ ?_))
  lib_ring

/-! ## closeness -/

theorem eq_le (a b : Sq) (h : Eq2 a b) : Le a b := fun δ hδ => by
  obtain ⟨m, hm⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  have p := UVRec.to_sub ratR ratO _ _ (hm i).1
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem eq_ge (a b : Sq) (h : Eq2 a b) : Le b a := fun δ hδ => by
  obtain ⟨m, hm⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  have p := UVRec.to_sub ratR ratO _ _ (hm i).2
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-- **an exact inequality passes to close sequences** -/
theorem le_tr (a b z w : Sq) (h : ∀ m, ratO.le (a m) (b m)) (ha : Eq2 a z) (hb : Eq2 b w) : Le z w :=
  le_tran z a w (eq_ge a z ha) (le_tran a b w (le_of a b h) (eq_le b w hb))

theorem add_cl (a b z w : Sq) (ha : Eq2 a z) (hb : Eq2 b w) : Eq2 (fun m => ratR.add (a m) (b m)) (fun m => ratR.add (z m) (w m)) := fun δ hδ => by
  obtain ⟨e, he, e2⟩ := half δ hδ
  obtain ⟨m, hm⟩ := ha e he
  obtain ⟨m', hm'⟩ := hb e he
  refine ⟨m + m', fun i => ?_⟩
  have p := hm (m' + i)
  have q := hm' (m + i)
  rw [← (two_ix m m' i).1] at p
  rw [← (two_ix m m' i).2] at q
  have r := ab_add ratR ratO _ _ _ _ p q
  rw [e2] at r
  have k : ratR.add (ratR.add (a (m + m' + i)) (b (m + m' + i))) (ratR.neg (ratR.add (z (m + m' + i)) (w (m + m' + i)))) =
      ratR.add (ratR.add (a (m + m' + i)) (ratR.neg (z (m + m' + i)))) (ratR.add (b (m + m' + i)) (ratR.neg (w (m + m' + i)))) := by lib_ring
  show ab ratR ratO (ratR.add (ratR.add (a (m + m' + i)) (b (m + m' + i))) (ratR.neg (ratR.add (z (m + m' + i)) (w (m + m' + i))))) δ
  rw [k]
  exact r

/-- **products** -/
theorem mul_cl (a b z w : Sq) (ha : Eq2 a z) (hb : Eq2 b w) (bz : Bd z) (bw : Bd w) : Eq2 (fun m => ratR.mul (a m) (b m)) (fun m => ratR.mul (z m) (w m)) := fun δ hδ => by
  obtain ⟨B, B0, hB⟩ := bz
  obtain ⟨C, C0, hC⟩ := bw
  have k0 := add_nn _ _ (add_nn _ _ B0 C0) hδ.1
  obtain ⟨e, he, e2⟩ := part (ratR.add ratR.one (ratR.add (ratR.add B C) δ)) δ (pos_add _ _ one_pos k0) hδ
  have e1 : ratO.le e ratR.one := by
    have p : ratO.le ratR.zero (ratR.mul δ (ratR.add ratR.one (ratR.neg e))) := by
      refine ratO.le_trans _ _ _ (add_nn _ _ he.1 (ratO.mul_nonneg _ _ (add_nn _ _ B0 C0) he.1)) (R2aAbs.leq ratR ratO _ _ ?_)
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one (ratR.add (ratR.add B C) δ)) e) (ratR.neg (ratR.mul δ e))) (by lib_ring) ?_
      rw [e2]
      lib_ring
    exact UVRec.of_sub ratR ratO _ _ (B2Box.nn_cancel ratR ratO _ _ hδ p)
  obtain ⟨m, hm⟩ := ha e he
  obtain ⟨m', hm'⟩ := hb e he
  refine ⟨m + m', fun i => ?_⟩
  have p := hm (m' + i)
  have q := hm' (m + i)
  rw [← (two_ix m m' i).1] at p
  rw [← (two_ix m m' i).2] at q
  have r := ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ (ab_mul2 _ _ _ _ p q) (ab_mul2 _ _ _ _ p (hC (m + m' + i)))) (ab_mul2 _ _ _ _ (hB (m + m' + i)) q)
  have k : ratR.add (ratR.mul (a (m + m' + i)) (b (m + m' + i))) (ratR.neg (ratR.mul (z (m + m' + i)) (w (m + m' + i)))) =
      ratR.add (ratR.add (ratR.mul (ratR.add (a (m + m' + i)) (ratR.neg (z (m + m' + i)))) (ratR.add (b (m + m' + i)) (ratR.neg (w (m + m' + i)))))
        (ratR.mul (ratR.add (a (m + m' + i)) (ratR.neg (z (m + m' + i)))) (w (m + m' + i)))) (ratR.mul (z (m + m' + i)) (ratR.add (b (m + m' + i)) (ratR.neg (w (m + m' + i))))) := by lib_ring
  show ab ratR ratO (ratR.add (ratR.mul (a (m + m' + i)) (b (m + m' + i))) (ratR.neg (ratR.mul (z (m + m' + i)) (w (m + m' + i))))) δ
  rw [k]
  refine RadMom.ab_le ratR ratO _ _ _ r ?_
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (add_nn _ _ (ratO.mul_nonneg _ _ he.1 (UVRec.to_sub ratR ratO _ _ e1)) (ratO.mul_nonneg _ _ he.1 hδ.1)) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans ?_ (congrArg (fun t => ratR.add t (ratR.neg (ratR.add (ratR.add (ratR.mul e e) (ratR.mul e C)) (ratR.mul B e)))) e2)
  lib_ring

/-! ## bounded sequences -/

theorem bd_add (a b : Sq) (ha : Bd a) (hb : Bd b) : Bd (fun m => ratR.add (a m) (b m)) := by
  obtain ⟨B, B0, hB⟩ := ha
  obtain ⟨C, C0, hC⟩ := hb
  exact ⟨_, add_nn _ _ B0 C0, fun m => ab_add ratR ratO _ _ _ _ (hB m) (hC m)⟩

theorem bd_mul (a b : Sq) (ha : Bd a) (hb : Bd b) : Bd (fun m => ratR.mul (a m) (b m)) := by
  obtain ⟨B, B0, hB⟩ := ha
  obtain ⟨C, C0, hC⟩ := hb
  exact ⟨_, ratO.mul_nonneg _ _ B0 C0, fun m => ab_mul2 _ _ _ _ (hB m) (hC m)⟩

end LimLe

#print axioms LimLe.part
#print axioms LimLe.le_tran
#print axioms LimLe.le_mul
#print axioms LimLe.le_cancel
#print axioms LimLe.le_tr
#print axioms LimLe.mul_cl
#print axioms LimLe.bd_mul
