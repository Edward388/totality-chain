/-
  lib/acc/AccIrrFactor.lean — T46 shared library (window-5 request IrrExists, step P4): when the finite irreducibility
  test irrB fails on h ++ [1] it exhibits a monic divisor of smaller positive degree, so every monic polynomial of
  positive degree has a monic divisor of positive degree that passes the test.
    ext_of_allZ, noDiv_false, upTo_false    reading a failed test
    dv_of_rem                               zero remainder modulo mb ++ [1]  =>  mb ++ [1] divides
    irrB_false                              irrB h = false  =>  a monic divisor of degree in [1, |h| - 1]
    has_factor                              every monic G of positive degree has a divisor f ++ [1], 1 <= |f| <= |G|,
                                            with irrB f = true
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIrrB
import lib.acc.AccIrrQ

namespace LibAccIrrFactor
open DetChain LibRing
open Found.Mot57 (coef Ext)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open ResEuclid (FieldT)
open PolQuot (Gm red qred qRing)
open LibAccIrrB (allZ noDiv upTo irrB trim_app)
open LibAccIrrQ (Dv dv_refl dv_trans dv_of_qred)

section
variable {R : Type} (K : CRing R) (F : FieldT K)

theorem ext_of_allZ : ∀ l : List R, allZ K F l = true → Ext K l []
  | [], _ => fun _ => rfl
  | a :: l, h => by
    have h' : cond (F.Z.isZ a) (allZ K F l) false = true := h
    cases e : F.Z.isZ a with
    | false => rw [e] at h'; exact nomatch h'
    | true =>
      rw [e] at h'
      have ha := F.Z.sound a e
      exact fun i => match i with
        | 0 => ha
        | j + 1 => ext_of_allZ l h' j

theorem noDiv_false (g : List R) : ∀ M : List (List R), noDiv K F g M = false →
    Exists fun mb : List R => mb ∈ M ∧ allZ K F (MonicDiv.divM K mb g).2 = true
  | [], h => by
    have h' : true = false := h
    exact nomatch h'
  | mb :: M, h => by
    have h' : cond (allZ K F (MonicDiv.divM K mb g).2) false (noDiv K F g M) = false := h
    cases e : allZ K F (MonicDiv.divM K mb g).2 with
    | true => exact ⟨mb, List.Mem.head M, e⟩
    | false =>
      rw [e] at h'
      obtain ⟨m, hm, hz⟩ := noDiv_false g M h'
      exact ⟨m, List.Mem.tail mb hm, hz⟩

theorem upTo_false (E g : List R) : ∀ n, upTo K F E g n = false →
    Exists fun d : Nat => 1 ≤ d ∧ d ≤ n ∧ noDiv K F g (LibAccQElems.vecs E d) = false
  | 0, h => by
    have h' : true = false := h
    exact nomatch h'
  | n + 1, h => by
    have h' : cond (noDiv K F g (LibAccQElems.vecs E (n + 1))) (upTo K F E g n) false = false := h
    cases e : noDiv K F g (LibAccQElems.vecs E (n + 1)) with
    | false => exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl _, e⟩
    | true =>
      rw [e] at h'
      obtain ⟨d, h1, h2, h3⟩ := upTo_false E g n h'
      exact ⟨d, h1, Nat.le_succ_of_le h2, h3⟩

/-- **a zero remainder gives a divisor.** -/
theorem dv_of_rem (h10 : F.Z.isZ K.one = false) (mb h : List R)
    (hz : allZ K F (MonicDiv.divM K mb (h ++ [K.one])).2 = true) : Dv K F (Gm K F mb) (Gm K F h) := by
  have hG : (Gm K F h).1 = h ++ [K.one] := trim_app K F K.one h10 h
  have hr : red K F mb (Gm K F h) = (polRing K F.Z).zero := by
    show mk K F.Z (MonicDiv.divM K mb (Gm K F h).1).2 = (polRing K F.Z).zero
    rw [hG]
    exact (mk_eq K F.Z _ _ (ext_of_allZ K F _ hz)).trans (Subtype.ext rfl)
  exact dv_of_qred K F mb (Gm K F h) (Subtype.ext (hr.trans (LibAccIrrQ.red_zero K F mb).symm))

/-- **a failed test exhibits a monic divisor of smaller positive degree.** -/
theorem irrB_false (E : List R) (h10 : F.Z.isZ K.one = false) (a : R) (h' : List R)
    (hb : irrB K F E (a :: h') = false) :
    Exists fun mb : List R => 1 ≤ mb.length ∧ mb.length + 1 ≤ (a :: h').length ∧ Dv K F (Gm K F mb) (Gm K F (a :: h')) := by
  have hb' : upTo K F E ((a :: h') ++ [K.one]) h'.length = false := hb
  obtain ⟨d, h1, h2, h3⟩ := upTo_false K F E _ h'.length hb'
  obtain ⟨mb, hm, hz⟩ := noDiv_false K F _ _ h3
  have hl := LibAccQElems.mem_len E d mb hm
  refine ⟨mb, ?_, ?_, dv_of_rem K F h10 mb (a :: h') hz⟩
  · rw [hl]; exact h1
  · rw [hl]; exact Nat.succ_le_succ h2

/-- **every monic polynomial of positive degree has a monic divisor of positive degree passing the test.** -/
theorem has_factor (E : List R) (h10 : F.Z.isZ K.one = false) : ∀ (n : Nat) (h : List R), h.length ≤ n → 1 ≤ h.length →
    Exists fun f : List R => 1 ≤ f.length ∧ f.length ≤ h.length ∧ irrB K F E f = true ∧ Dv K F (Gm K F f) (Gm K F h)
  | 0, _, hn, h1 => absurd (Nat.le_trans h1 hn) (Nat.not_succ_le_zero 0)
  | n + 1, h, hn, h1 => by
    cases hb : irrB K F E h with
    | true => exact ⟨h, h1, Nat.le_refl _, hb, dv_refl K F _⟩
    | false =>
      cases h with
      | nil => exact absurd h1 (Nat.not_succ_le_zero 0)
      | cons a h' =>
        obtain ⟨mb, m1, m2, md⟩ := irrB_false K F E h10 a h' hb
        obtain ⟨f, f1, f2, f3, f4⟩ := has_factor E h10 n mb (Nat.le_of_succ_le_succ (Nat.le_trans m2 hn)) m1
        exact ⟨f, f1, Nat.le_trans f2 (Nat.le_trans (Nat.le_succ _) m2), f3, dv_trans K F _ _ _ f4 md⟩

end

end LibAccIrrFactor

#print axioms LibAccIrrFactor.ext_of_allZ
#print axioms LibAccIrrFactor.noDiv_false
#print axioms LibAccIrrFactor.upTo_false
#print axioms LibAccIrrFactor.dv_of_rem
#print axioms LibAccIrrFactor.irrB_false
#print axioms LibAccIrrFactor.has_factor
