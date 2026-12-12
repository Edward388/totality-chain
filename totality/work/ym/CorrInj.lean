/-
  ym/CorrInj — T27, cycle 87 (correlation decay, step 8): the injection S ↦ (component from p, rest) into the pairs.
    avB / avB_ok       Boolean avoid
    phiS               S ↦ (C, S \ C), C swept from p
    sp_eq              the swept support of C equals that of S
    phi_mem            φ(S) ∈ pairs P p  (C connected, S \ C ≤ allow C)
    phi_inj            φ is injective on masks
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GBounds

namespace CorrInj

open YMChain GKS S2cMask S2cComp S2cIter S2cCov S2cSplit S2cDec S2cIdem S2cFinal AnimalSum MaskRestr CompUnion RevInj

def avB : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => true
  | a :: s, b :: x => ((a == 0) || (b == 0)) && avB s x

theorem avB_ok : ∀ (s x : List Nat), avB s x = true → avoid s x
  | _, [] , _ => by cases ‹List Nat› <;> trivial
  | [], _ :: _, _ => trivial
  | a :: s, b :: x, h => ⟨fun ha => by
      have h1 := AnimalTouch.and_l _ _ h
      cases ha' : (a == 0)
      · rw [ha'] at h1; exact Box3Area.beq_nat _ _ h1
      · exact absurd (Box3Area.beq_nat _ _ ha') ha, avB_ok s x (AnimalTouch.and_r _ _ h)⟩

def phiS (P : List (List Nat)) (p : List Nat) (S : List Bool) : List Bool × List Bool :=
  ((iter P S p P.length).1, diffB S (iter P S p P.length).1)

theorem sp_eq (P : List (List Nat)) (p : List Nat) (S : List Bool) (hm : P.length = S.length) :
    spf P p (phiS P p S).1 = (iter P S p P.length).2 := by
  show (iter P (iter P S p P.length).1 p P.length).2 = _
  rw [iter_agree P S p hm P.length (Nat.le_refl _)]

theorem diff_allow : ∀ (P : List (List Nat)) (S C : List Bool) (sp : List Nat), P.length = S.length → S.length = C.length →
    closedM P S C sp → leBb (diffB S C) (allow P C sp) = true
  | [], [], [], _, _, _, _ => rfl
  | q :: P, s :: S, c :: C, sp, h1, h2, hc => by
    show ((!(s && !c) || (!c && !touch q sp)) && leBb (diffB S C) (allow P C sp)) = true
    rw [diff_allow P S C sp (Nat.succ.inj h1) (Nat.succ.inj h2) hc.2]
    cases hs : (s && !c)
    · rfl
    · rw [hc.1 hs]
      have : c = false := by cases c <;> first | rfl | (rw [show (s && !true) = false by cases s <;> rfl] at hs; exact absurd hs (fun x => Bool.noConfusion x))
      rw [this]; rfl

theorem phi_mem (P : List (List Nat)) (p : List Nat) (S : List Bool) (hS : memL S (masks P.length)) :
    memL (phiS P p S) (pairs P p) := by
  have hm : P.length = S.length := (len_masks _ S hS).symm
  have hC : (iter P S p P.length).1.length = P.length := iter_len P S p hm _
  refine AnimalSum.mem_bindL _ (phiS P p S) (phiS P p S).1 ?_ _ ?_
  · apply mem_map (fun R => ((phiS P p S).1, R)) (phiS P p S).2
    apply mem_filt
    · rw [sp_eq P p S hm]
      exact diff_allow P S _ _ hm (by rw [hC, hm]) (comp_closed P S p hm)
    · have := mem_masks (phiS P p S).2
      rw [show (phiS P p S).2.length = P.length from (len_diffB S _ (by rw [hC, hm])).trans hm.symm] at this
      exact this
  · apply mem_filt
    · exact decide_eq_true (comp_idem P S p hm)
    · have := mem_masks (phiS P p S).1
      rw [show (phiS P p S).1.length = P.length from hC] at this
      exact this

theorem phi_inj (P : List (List Nat)) (p : List Nat) (S S' : List Bool) (hS : memL S (masks P.length)) (hS' : memL S' (masks P.length))
    (e : phiS P p S = phiS P p S') : S = S' := by
  have hm := (len_masks _ S hS).symm
  have hm' := (len_masks _ S' hS').symm
  have hc : (iter P S p P.length).1 = (iter P S' p P.length).1 := congrArg (fun y : List Bool × List Bool => y.1) e
  have hr : diffB S (iter P S p P.length).1 = diffB S' (iter P S' p P.length).1 := congrArg (fun y : List Bool × List Bool => y.2) e
  calc S = orB (iter P S p P.length).1 (diffB S (iter P S p P.length).1) :=
        (recomp S _ (by rw [iter_len P S p hm, hm]) (iter_le P S p hm _)).symm
    _ = orB (iter P S' p P.length).1 (diffB S' (iter P S' p P.length).1) := by rw [hr, hc]
    _ = S' := recomp S' _ (by rw [iter_len P S' p hm', hm']) (iter_le P S' p hm' _)

end CorrInj

#print axioms CorrInj.avB
#print axioms CorrInj.avB_ok
#print axioms CorrInj.phiS
#print axioms CorrInj.sp_eq
#print axioms CorrInj.diff_allow
#print axioms CorrInj.phi_mem
#print axioms CorrInj.phi_inj
