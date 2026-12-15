/-
  hodge/UpUpL.lean — HODGE goal HC-T1c-f1h (uniform injectivity, upper/upper, the limit): for e > 0 put
  δ = e/16. If the lines of the simplex maps sigMap s t, sigMap s' t' of two upper simplices make an angle <= δ in
  the limit (Open.HodgeF.AngleLe, sequences constant here), then at one index the angle is <= 2δ, and
  hodge/UpUpA.up_up gives points of |K| within 16 δ = e.
    mem_all, south_up      upper simplices have south = false (a Boolean check over the list)
    sig_up                 the value of sigMap at an index on an upper simplex
    s16_c16, bound_e       16 · (1/16) = 1 and the bound 8 (2δ) = e
    up_up_lim              the statement
  Lean 4 core plus hodge/UpUpA, hodge/P1OctC1. Proofs by hand.
-/
import hodge.UpUpA
import hodge.P1OctC1

namespace UpUpL
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox QBle LibRing KPtUp UpUpA P1OctC1

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem mem_all {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), l.all p = true → x ∈ l → p x = true
  | [], _, _, hx => nomatch hx
  | a :: l, x, h, hx => by
    cases ha : p a with
    | false =>
      have h' : (p a && l.all p) = true := h
      rw [ha] at h'
      exact Bool.noConfusion h'
    | true =>
      have h' : (p a && l.all p) = true := h
      rw [ha] at h'
      cases hx with
      | head => exact ha
      | tail _ hx' => exact mem_all p l x h' hx'

theorem all_up : upS.all (fun s => !south s) = true := rfl

theorem south_up (s : Simp) (hs : s ∈ upS) : south s = false := by
  have h := mem_all (fun s => !south s) upS s all_up hs
  cases hb : south s with
  | false => rfl
  | true =>
    have h' : (!south s) = true := h
    rw [hb] at h'
    exact Bool.noConfusion h'

theorem sig_up (s : Simp) (hs : s ∈ upS) (t : List Q) (n : Nat) :
    (sigMap s t).map (fun c => c n) = [(oneQ, zeroQ), qOf s t] := by
  show ((cond (south s) (loL (qOf s t) (mOf s t)) (P1OctMap.upL (qOf s t) (mOf s t))).map cst).map (fun c => c n) = _
  rw [south_up s hs]
  all_goals rfl

set_option maxRecDepth 20000 in
theorem s16_c16 : M (A q8 q8) c16 = ratR.one := rfl

theorem bound_e (e : Q) :
    A (A (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))) (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))))
      (A (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))) (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))))
      = e := by
  have e1 : A (A (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))) (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))))
      (A (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))) (A (A (M e c16) (M e c16)) (A (M e c16) (M e c16))))
      = M e (M (A (A (A T2 T2) (A T2 T2)) (A (A T2 T2) (A T2 T2))) c16) := by lib_ring
  rw [e1, f4v, f8v, s16_c16]
  lib_ring

/-- **Upper/upper uniform injectivity.** -/
theorem up_up_lim (e : Q) (he : PosQ e) : ∃ δ, PosQ δ ∧ ∀ s s' t t', s ∈ upS → s' ∈ upS →
    InSimplex (s.length - 1) t → InSimplex (s'.length - 1) t' →
    AngleLe (sigMap s t) (sigMap s' t') δ → CloseL (kPoint 6 s t) (kPoint 6 s' t') e := by
  refine ⟨mulQ e c16, de_pos e he, ?_⟩
  intro s s' t t' hs hs' ht ht' hA
  obtain ⟨N0, hN⟩ := hA (mulQ e c16) (de_pos e he)
  have h1 := hN N0 (Nat.le_refl N0)
  rw [sig_up s hs t N0, sig_up s' hs' t' N0] at h1
  have hd : ratPos.nn (mulQ e c16) := TriangPt0.nn_of_pos _ (de_pos e he)
  have c := up_up s s' hs hs' t t' ht ht' (A (M e c16) (M e c16)) (ratPos.nn_add _ _ hd hd) h1
  rw [bound_e] at c
  exact c

end UpUpL

#print axioms UpUpL.mem_all
#print axioms UpUpL.all_up
#print axioms UpUpL.south_up
#print axioms UpUpL.sig_up
#print axioms UpUpL.s16_c16
#print axioms UpUpL.bound_e
#print axioms UpUpL.up_up_lim
