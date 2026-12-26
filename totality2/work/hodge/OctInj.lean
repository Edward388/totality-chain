/-
  hodge/OctInj.lean — HODGE goal HC-T1c-f2c (xix) (uniform injectivity on the whole octahedron): every simplex of
  hodge/P1Oct.octK is upper (through the north pole 4) or lower (through the south pole 5); the four cases are
  hodge/UpUpL.up_up_lim, hodge/LoLoL.lo_lo_lim, hodge/UpLoL.up_lo_lim and hodge/LoUpL.lo_up_lim, and one δ for
  all four is their minimum, since a smaller angle bound gives a larger one (AngleLe is monotone in δ).
    minQ, min_le_l, min_le_r, min_pos     the minimum of two rationals (by bleQ, no choice)
    gn_nn, sl_nn, le_mono, angN_mono, angle_mono     monotonicity of the angle bound
    oct_split     a simplex of octK is upper or lower
    oct_inj       the statement
    oct_inj_T     the same as the injectivity clause of IsTriang for octT
  Lean 4 core plus hodge/LoUpL. Proofs by hand.
-/
import hodge.LoUpL

namespace OctInj
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing QAbs KPtUp P1OctC1

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The minimum of two rationals. -/
def minQ (a b : Q) : Q := cond (bleQ a b) a b

theorem min_le_l (a b : Q) : ratPos.nn (A a (N (minQ a b))) := by
  cases BleOf.ble_cases a b with
  | inl h =>
    show ratPos.nn (A a (N (cond (bleQ a b) a b)))
    rw [h.1]
    show ratPos.nn (A a (N a))
    exact PpLip.nn_eq (by lib_ring) (⟨0, rfl⟩ : ratPos.nn ratR.zero)
  | inr h =>
    show ratPos.nn (A a (N (cond (bleQ a b) a b)))
    rw [h.1]
    exact h.2

theorem min_le_r (a b : Q) : ratPos.nn (A b (N (minQ a b))) := by
  cases BleOf.ble_cases a b with
  | inl h =>
    show ratPos.nn (A b (N (cond (bleQ a b) a b)))
    rw [h.1]
    exact h.2
  | inr h =>
    show ratPos.nn (A b (N (cond (bleQ a b) a b)))
    rw [h.1]
    show ratPos.nn (A b (N b))
    exact PpLip.nn_eq (by lib_ring) (⟨0, rfl⟩ : ratPos.nn ratR.zero)

theorem min_pos (a b : Q) (ha : PosQ a) (hb : PosQ b) : PosQ (minQ a b) := by
  show PosQ (cond (bleQ a b) a b)
  cases bleQ a b with
  | true => exact ha
  | false => exact hb

theorem gn_nn (a : GQ) : ratPos.nn (gnorm2 a) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

theorem sl_nn : ∀ (z : List GQ) (acc : Q), ratPos.nn acc → ratPos.nn ((z.map gnorm2).foldl addQ acc)
  | [], _, h => h
  | a :: z, acc, h => sl_nn z (addQ acc (gnorm2 a)) (ratPos.nn_add _ _ h (gn_nn a))

theorem le_mono (X S e e' : Q) (hS : ratPos.nn S) (he : ratPos.nn e) (hee : ratPos.nn (A e' (N e)))
    (h : leQ X (M (M e e) S)) : leQ X (M (M e' e') S) := by
  have h1 := QLe.nn_sub_of_le h
  apply QLe.le_of_nn_sub
  have h1' : ratPos.nn (A (M (M e e) S) (N X)) := h1
  show ratPos.nn (A (M (M e' e') S) (N X))
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ h1'
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hee (ratPos.nn_add _ _ (ratPos.nn_add _ _ hee he) he)) hS))

theorem angN_mono (z w : List GQ) (e e' : Q) (he : ratPos.nn e) (hee : ratPos.nn (A e' (N e)))
    (h : AngleLeN z w e) : AngleLeN z w e' :=
  le_mono _ _ e e' (ratPos.nn_mul _ _ (sl_nn z zeroQ ratPos.nn_zero) (sl_nn w zeroQ ratPos.nn_zero)) he hee h

/-- **A smaller angle bound gives a larger one.** -/
theorem angle_mono (z w : CVec) (d d' : Q) (hd : ratPos.nn d) (hdd : ratPos.nn (A d' (N d)))
    (h : AngleLe z w d) : AngleLe z w d' := by
  intro η hη
  obtain ⟨N0, hN⟩ := h η hη
  refine ⟨N0, fun n hn => angN_mono _ _ _ _ (ratPos.nn_add _ _ hd (TriangPt0.nn_of_pos _ hη)) ?_ (hN n hn)⟩
  exact PpLip.nn_eq (by show A (A d' η) (N (A d η)) = A d' (N d); lib_ring) hdd

theorem oct_all : octK.all (fun s => memL s UpUpA.upS || memL s LoLoA.loS) = true := rfl

/-- **Every simplex of the octahedron is upper or lower.** -/
theorem oct_split (s : Simp) (hs : s ∈ octK) : s ∈ UpUpA.upS ∨ s ∈ LoLoA.loS := by
  have b := mem_of_all _ oct_all hs
  cases h1 : memL s UpUpA.upS with
  | true => exact Or.inl (memL_sound s _ h1)
  | false =>
    rw [h1] at b
    exact Or.inr (memL_sound s _ b)

theorem trans_nn (a b c : Q) (h1 : ratPos.nn (A a (N b))) (h2 : ratPos.nn (A b (N c))) : ratPos.nn (A a (N c)) :=
  PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ h1 h2)

/-- **Uniform injectivity on the octahedron.** -/
theorem oct_inj (e : Q) (he : PosQ e) : ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ octK → s' ∈ octK →
    InSimplex (s.length - 1) t → InSimplex (s'.length - 1) t' →
    AngleLe (sigMap s t) (sigMap s' t') δ → CloseL (kPoint 6 s t) (kPoint 6 s' t') e := by
  obtain ⟨d1, p1, H1⟩ := UpUpL.up_up_lim e he
  obtain ⟨d2, p2, H2⟩ := LoLoL.lo_lo_lim e he
  obtain ⟨d3, p3, H3⟩ := UpLoL.up_lo_lim e he
  obtain ⟨d4, p4, H4⟩ := LoUpL.lo_up_lim e he
  have pm := min_pos _ _ (min_pos _ _ p1 p2) (min_pos _ _ p3 p4)
  refine ⟨minQ (minQ d1 d2) (minQ d3 d4), pm, ?_⟩
  intro s s' t t' hs hs' ht ht' hA
  have hm := TriangPt0.nn_of_pos _ pm
  have l1 := trans_nn _ _ _ (min_le_l d1 d2) (min_le_l (minQ d1 d2) (minQ d3 d4))
  have l2 := trans_nn _ _ _ (min_le_r d1 d2) (min_le_l (minQ d1 d2) (minQ d3 d4))
  have l3 := trans_nn _ _ _ (min_le_l d3 d4) (min_le_r (minQ d1 d2) (minQ d3 d4))
  have l4 := trans_nn _ _ _ (min_le_r d3 d4) (min_le_r (minQ d1 d2) (minQ d3 d4))
  cases oct_split s hs with
  | inl u =>
    cases oct_split s' hs' with
    | inl u' => exact H1 s s' t t' u u' ht ht' (angle_mono _ _ _ _ hm l1 hA)
    | inr o' => exact H3 s s' t t' u o' ht ht' (angle_mono _ _ _ _ hm l3 hA)
  | inr o =>
    cases oct_split s' hs' with
    | inl u' => exact H4 s s' t t' o u' ht ht' (angle_mono _ _ _ _ hm l4 hA)
    | inr o' => exact H2 s s' t t' o o' ht ht' (angle_mono _ _ _ _ hm l2 hA)

/-- **The injectivity clause of IsTriang for the octahedral datum octT.** -/
theorem oct_inj_T : ∀ e, PosQ e → ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ octT.K → s' ∈ octT.K →
    InSimplex (octT.sig s).d t → InSimplex (octT.sig s').d t' →
    AngleLe ((octT.sig s).map t) ((octT.sig s').map t') δ → CloseL (kPoint octT.V s t) (kPoint octT.V s' t') e :=
  fun e he => oct_inj e he

end OctInj

#print axioms OctInj.minQ
#print axioms OctInj.min_le_l
#print axioms OctInj.min_le_r
#print axioms OctInj.min_pos
#print axioms OctInj.gn_nn
#print axioms OctInj.sl_nn
#print axioms OctInj.le_mono
#print axioms OctInj.angN_mono
#print axioms OctInj.angle_mono
#print axioms OctInj.oct_all
#print axioms OctInj.oct_split
#print axioms OctInj.trans_nn
#print axioms OctInj.oct_inj
#print axioms OctInj.oct_inj_T
