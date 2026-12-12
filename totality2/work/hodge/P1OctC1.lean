/-
  hodge/P1OctC1.lean — HODGE goal HC-T1c-d3 (first part): an h²-remainder is within e·|h| of 0 once |h| ≤ δ and
  δ²·256 ≤ e², in the sense of DistC (every approximation, every η > 0):
      |h| ≤ δ,  δ²·256 ≤ e²,  |c|² ≤ 256   ⇒   DistC (h²·c) 0 (e·|h|)          (distc_rem)
  and the entries of the remainder vector vsubC (σ(t + h e_b), σ(t), h, σ'_b(t)) of the octahedral maps are the
  exact remainders of hodge/P1OctRem (ent_vsub, len_sig, len_der).
    gsub_zero, distc_rem, len_sig, len_der, ent_vsub
  Lean 4 core plus hodge/P1OctRem, hodge/P1OctBox, hodge/QAbs, hodge/TriangPt0. Proofs by hand.
-/
import hodge.P1OctRem
import hodge.P1OctBox
import hodge.QAbs

namespace P1OctC1
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt P1OctFace P1OctBump P1OctRem P1OctBox QAbs QLe TriangPt0

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem gsub_zero (a : GQ) : gnorm2 (gsub a gzero) = gnorm2 a := by
  show A (M (A a.1 (N ratR.zero)) (A a.1 (N ratR.zero))) (M (A a.2 (N ratR.zero)) (A a.2 (N ratR.zero)))
    = A (M a.1 a.1) (M a.2 a.2)
  generalize a.1 = u
  generalize a.2 = v
  lib_ring

/-- (e a + η)² − (aa)(aa)G = (2 e a η + η²) + ((aa)(ee) − (aa)(aa)G). -/
theorem dist_split (e a η G : Q) :
    A (M (A (M e a) η) (A (M e a) η)) (N (M (M (M a a) (M a a)) G))
    = A (A (M (A (M e a) (M e a)) η) (M η η)) (A (M (M a a) (M e e)) (N (M (M (M a a) (M a a)) G))) := by
  lib_ring

/-- **An h²-remainder is within e·|h| of zero.** -/
theorem distc_rem (c : GQ) (h e δ : Q) (he : ratPos.nn e) (hh : leQ (absQ h) δ)
    (hde : ratPos.nn (subQ (mulQ e e) (mulQ (mulQ δ δ) big))) (hc : ratPos.nn (subQ big (gnorm2 c))) :
    DistC (fun _ => gscale (mulQ h h) c) zeroC (mulQ e (absQ h)) := fun η hη => ⟨0, fun n _ => by
  show leQ (gnorm2 (gsub (gscale (mulQ h h) c) gzero))
    (mulQ (addQ (mulQ e (absQ h)) η) (addQ (mulQ e (absQ h)) η))
  rw [gsub_zero, gn_scale, ← abs_sq h]
  apply le_of_nn_sub
  show ratPos.nn (A (M (A (M e (absQ h)) η) (A (M e (absQ h)) η))
    (N (M (M (M (absQ h) (absQ h)) (M (absQ h) (absQ h))) (gnorm2 c))))
  rw [dist_split]
  have ha := abs_nn h
  have hη := nn_of_pos η hη
  have hx : ratPos.nn (subQ (mulQ δ δ) (mulQ (absQ h) (absQ h))) := by
    rw [abs_sq h]
    exact sq_le h δ hh
  have hr := rem_le (mulQ (absQ h) (absQ h)) (gnorm2 c) big (mulQ δ δ) (mulQ e e)
    (ratPos.nn_sq _) big_nn hc hx hde
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ he ha)
    (ratPos.nn_mul _ _ he ha)) hη) (ratPos.nn_sq _)) hr⟩

/-- The octahedral maps have two coordinates. -/
theorem len_sig (s : Simp) (t : List Q) : (sigMap s t).length = 2 := by
  unfold sigMap
  cases south s <;> rfl

/-- The entry i < 2 of the remainder vector. -/
theorem ent_vsub (s : Simp) (t t' : List Q) (h : Q) (b i : Nat) (hi : i < 2) :
    nthD (vsubC (sigMap s t') (sigMap s t) h (sigDer s b t)) i zeroC
    = fun n => gsub (gsub (nthD (sigMap s t') i zeroC n) (nthD (sigMap s t) i zeroC n))
        (gmul (h, zeroQ) (nthD (sigDer s b t) i zeroC n)) := by
  unfold vsubC
  rw [len_sig s t']
  exact nthD_range _ zeroC 2 i hi

/-! ## The C¹ clause of IsSmooth for every octahedral simplex -/

theorem distc_congr (f g w : CR) (e : Q) (hfg : ∀ n, f n = g n) (h : DistC g w e) : DistC f w e := fun η hη =>
  match h η hη with
  | ⟨K0, hN⟩ => ⟨K0, fun n hn =>
      (congrArg (fun z => leQ (gnorm2 (gsub z (w n))) (mulQ (addQ e η) (addQ e η))) (hfg n)).mpr (hN n hn)⟩

theorem len_drop1 : ∀ s : Simp, (dropN 1 s).length = s.length - 1
  | [] => rfl
  | _ :: _ => rfl

/-- 1/16. -/
def c16 : Q := normQ 1 16 (Nat.succ_le_succ (Nat.zero_le 15))

theorem c16_nn : ratPos.nn c16 := ⟨1, rfl⟩
theorem c16_ne : c16 ≠ zeroQ := fun h => by
  have e1 : c16.num = 1 := rfl
  have e0 : zeroQ.num = 0 := rfl
  have h' := congrArg Q.num h
  rw [e1, e0] at h'
  exact Int.noConfusion h' (fun h'' => Nat.noConfusion h'')
/-- 4, 8, 256 as reduced fractions. -/
def q4 : Q := normQ 4 1 (Nat.succ_le_succ (Nat.zero_le 0))
def q8 : Q := normQ 8 1 (Nat.succ_le_succ (Nat.zero_le 0))
def q256 : Q := normQ 256 1 (Nat.succ_le_succ (Nat.zero_le 0))

set_option maxRecDepth 20000 in
theorem f4v : A (A ratR.one ratR.one) (A ratR.one ratR.one) = q4 := rfl

set_option maxRecDepth 20000 in
theorem f8v : A q4 q4 = q8 := rfl

set_option maxRecDepth 20000 in
theorem f256v : M q4 (M q8 q8) = q256 := rfl

theorem bigv : big = q256 := by
  show M (A (A ratR.one ratR.one) (A ratR.one ratR.one))
    (M (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))
      (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) = q256
  rw [f4v, f8v, f256v]

set_option maxRecDepth 20000 in
theorem c16_q : M (M c16 c16) q256 = ratR.one := rfl

theorem c16_big : M (M c16 c16) big = ratR.one := by
  rw [bigv]
  exact c16_q

theorem de_split (e c : Q) :
    A (M e e) (N (M (M (M e c) (M e c)) big)) = M (M e e) (A ratR.one (N (M (M c c) big))) := by
  lib_ring

/-- δ = e/16 gives δ²·256 ≤ e². -/
theorem de_le (e : Q) : ratPos.nn (subQ (mulQ e e) (mulQ (mulQ (mulQ e c16) (mulQ e c16)) big)) := by
  show ratPos.nn (A (M e e) (N (M (M (M e c16) (M e c16)) big)))
  rw [de_split, c16_big]
  exact ratPos.nn_mul _ _ (ratPos.nn_sq _) ⟨0, rfl⟩

theorem de_pos (e : Q) (he : PosQ e) : PosQ (mulQ e c16) := by
  apply pos_of _ (ratPos.nn_mul _ _ (nn_of_pos e he) c16_nn)
  intro h0
  cases rat_noZD _ _ h0 with
  | inl h => exact ne_of_pos e he h
  | inr h => exact c16_ne h

theorem lt2_cases (i : Nat) (hi : i ≤ 1) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ j =>
    cases j with
    | zero => exact Or.inr rfl
    | succ k => exact (Nat.not_succ_le_zero k (Nat.le_of_succ_le_succ hi)).elim

/-- **The C¹ clause of IsSmooth for every octahedral simplex** (δ = e/16). -/
theorem oct_c1 (s : Simp) :
    ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ t b h, b < s.length - 1 → InSimplex (s.length - 1) t →
      InSimplex (s.length - 1) (bump t b h) → leQ (absQ h) δ → ∀ i, i ≤ 1 →
      DistC (nthD (vsubC (sigMap s (bump t b h)) (sigMap s t) h (sigDer s b t)) i zeroC) zeroC (mulQ e (absQ h)) := by
  intro e he
  refine ⟨mulQ e c16, de_pos e he, fun t b h hb ht _ hh i hi => ?_⟩
  have hl : (dropN 1 s).length = t.length := (len_drop1 s).trans ht.1.symm
  have hbt : b < t.length := by rw [ht.1]; exact hb
  have hen := nn_of_pos e he
  have hde := de_le e
  cases lt2_cases i hi with
  | inl i0 =>
    rw [i0, ent_vsub s t (bump t b h) h b 0 (Nat.zero_lt_succ 1)]
    cases hS : south s with
    | true =>
      apply distc_congr _ (fun _ => gscale (mulQ h h) (gscale (addQ (dm s b) (dm s b)) (gconj (dq s b)))) zeroC
      · intro n
        unfold sigMap sigDer
        rw [hS, q_bump s t b h hbt hl, m_bump s t b h hbt hl]
        exact rem_lo1 (qOf s t) (dq s b) (mOf s t) (dm s b) h
      · exact distc_rem _ h e (mulQ e c16) hen hh hde (box_lo1 s b)
    | false =>
      apply distc_congr _ zeroC zeroC
      · intro n
        unfold sigMap sigDer
        rw [hS]
        exact rem_up1 h
      · exact distc_self zeroC _
  | inr i1 =>
    rw [i1, ent_vsub s t (bump t b h) h b 1 (Nat.lt_succ_self 1)]
    cases hS : south s with
    | true =>
      apply distc_congr _ (fun _ => gscale (mulQ h h) (addQ (gnorm2 (dq s b)) (gnorm2 (dq s b)), zeroQ)) zeroC
      · intro n
        unfold sigMap sigDer
        rw [hS, q_bump s t b h hbt hl, m_bump s t b h hbt hl]
        exact rem_lo2 (qOf s t) (dq s b) (mOf s t) (dm s b) h
      · exact distc_rem _ h e (mulQ e c16) hen hh hde (box_lo2 s b)
    | false =>
      apply distc_congr _ zeroC zeroC
      · intro n
        unfold sigMap sigDer
        rw [hS, q_bump s t b h hbt hl]
        exact rem_up2 (qOf s t) (dq s b) h
      · exact distc_self zeroC _

end P1OctC1

#print axioms P1OctC1.gsub_zero
#print axioms P1OctC1.dist_split
#print axioms P1OctC1.distc_rem
#print axioms P1OctC1.len_sig
#print axioms P1OctC1.ent_vsub
#print axioms P1OctC1.distc_congr
#print axioms P1OctC1.len_drop1
#print axioms P1OctC1.c16_nn
#print axioms P1OctC1.c16_ne
#print axioms P1OctC1.f4v
#print axioms P1OctC1.f8v
#print axioms P1OctC1.f256v
#print axioms P1OctC1.bigv
#print axioms P1OctC1.c16_q
#print axioms P1OctC1.c16_big
#print axioms P1OctC1.de_split
#print axioms P1OctC1.de_le
#print axioms P1OctC1.de_pos
#print axioms P1OctC1.lt2_cases
#print axioms P1OctC1.oct_c1
