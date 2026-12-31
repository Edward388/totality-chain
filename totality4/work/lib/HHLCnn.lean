/-
  lib/HHLCnn.lean — T46 shared library: complete homogeneous sums of nonnegative numbers are log-concave.

    hh_zero_cons   h(0 :: l) = h(l)
    hh_allzero     all entries 0 ⇒ h = δ
    hh_pos_of      nonnegative entries, one positive ⇒ every h_k > 0
    hh_lc_nn       x_i ≥ 0 ⇒ h_k h_{k+2} ≤ h_{k+1}²          (zeros allowed; decidable zero test)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHIneq

namespace LibHHLCnn
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHBridge LibHHIneq LibEsymTP2 LibLCGeom

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hstep_zero (g : Nat → R) : ∀ k, hstep K K.zero g k = g k
  | 0 => rfl
  | k + 1 => by show K.add (g (k + 1)) (K.mul K.zero (hstep K K.zero g k)) = g (k + 1); lib_ring

theorem hh_allzero : ∀ l : List R, (∀ x, List.Mem x l → x = K.zero) → ∀ k, hh K l k = delta0 K k
  | [], _, _ => rfl
  | c :: l, h, k => by
    show hstep K c (hh K l) k = _
    rw [h c (List.Mem.head l), hstep_zero]
    exact hh_allzero l (fun x hm => h x (List.Mem.tail c hm)) k

theorem hstep_pos (h10 : K.one ≠ K.zero) (c : R) (hc : Pos K O c) (g : Nat → R) (hg : ∀ k, O.le K.zero (g k)) (hg0 : g 0 = K.one) :
    ∀ k, Pos K O (hstep K c g k)
  | 0 => by show Pos K O (g 0); rw [hg0]; exact ⟨LibLCHeat.zero_le_one K O, h10⟩
  | k + 1 => by
    have ih := hstep_pos h10 c hc g hg hg0 k
    have hp : O.le K.zero (K.mul c (hstep K c g k)) := O.mul_nonneg _ _ hc.1 ih.1
    have hne : K.mul c (hstep K c g k) ≠ K.zero := fun e => ih.2 (O.pos_mul_eq_zero _ _ hc.1 hc.2 e)
    refine ⟨nn_add K O (hg _) hp, fun e => add_ne_zero_nn K O _ _ hp (hg (k + 1)) hne ?_⟩
    show K.add (K.mul c (hstep K c g k)) (g (k + 1)) = K.zero
    rw [← e]; show _ = K.add (g (k + 1)) (K.mul c (hstep K c g k)); lib_ring

theorem hh_pos_of (h10 : K.one ≠ K.zero) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    (∃ y, List.Mem y l ∧ y ≠ K.zero) → ∀ k, Pos K O (hh K l k)
  | [], _, ⟨_, hy, _⟩, _ => nomatch hy
  | c :: l, hx, ⟨y, hy, hy0⟩, k => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail c hm)
    cases hy with
    | head => exact hstep_pos K O h10 c ⟨hc, hy0⟩ (hh K l) (hh_nn K O l hl) (hh_zero K l) k
    | tail _ hy' =>
      have ih := hh_pos_of h10 l hl ⟨y, hy', hy0⟩
      cases k with
      | zero => rw [hh_zero]; exact ⟨LibLCHeat.zero_le_one K O, h10⟩
      | succ k =>
        show Pos K O (K.add (hh K l (k + 1)) (K.mul c (hstep K c (hh K l) k)))
        have hrest : O.le K.zero (K.mul c (hstep K c (hh K l) k)) := O.mul_nonneg _ _ hc (hstep_nn K O c hc (hh K l) (hh_nn K O l hl) k)
        exact ⟨nn_add K O (ih (k + 1)).1 hrest, add_ne_zero_nn K O _ _ (ih (k + 1)).1 hrest (ih (k + 1)).2⟩

theorem zero_or_exists (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) :
    ∀ l : List R, (∀ x, List.Mem x l → x = K.zero) ∨ (∃ y, List.Mem y l ∧ y ≠ K.zero)
  | [] => Or.inl (fun _ h => nomatch h)
  | c :: l => by
    rcases hdec c with hc | hc
    · rcases zero_or_exists hdec l with h | ⟨y, hy, hy0⟩
      · exact Or.inl (fun x hm => by cases hm with | head => exact hc | tail _ h' => exact h x h')
      · exact Or.inr ⟨y, List.Mem.tail c hy, hy0⟩
    · exact Or.inr ⟨c, List.Mem.head l, hc⟩

/-- **Log-concavity of h_k for nonnegative entries** (zeros allowed). -/
theorem hh_lc_nn (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    ∀ k, O.le (K.mul (hh K l k) (hh K l (k + 2))) (K.mul (hh K l (k + 1)) (hh K l (k + 1)))
  | [], _, k => congr_le K O (show K.zero = K.mul (hh K [] k) K.zero by lib_ring) rfl (LibNewtonK2.sq_nn K O _)
  | c :: l, hx, k => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail c hm)
    rcases hdec c with h0 | h0
    · have e : ∀ m, hh K (c :: l) m = hh K l m := fun m => by
        show hstep K c (hh K l) m = _; rw [h0]; exact hstep_zero K _ m
      rw [e, e, e]; exact hh_lc_nn hdec h10 l hl k
    · have hcp : Pos K O c := ⟨hc, h0⟩
      rw [hh_cv, hh_cv, hh_cv]
      rcases zero_or_exists K hdec l with hz | hy
      · have e : ∀ m, cv K (pw K c) (hh K l) m = pw K c m := fun m => by
          rw [cv_ext K m (pw K c) (pw K c) (hh K l) (delta0 K) (fun _ => rfl) (hh_allzero K l hz)]
          exact LibHNewton.cv_delta_r K _ m
        rw [e, e, e]; exact (geom_lc K O c hcp).2 k
      · have g := geom_lc K O c hcp
        exact LibLCConv.conv_logconcave K O (hh K l) (pw K c) (hh_pos_of K O h10 l hl hy) (hh_lc_nn hdec h10 l hl) g.1 g.2 k

end LibHHLCnn

#print axioms LibHHLCnn.hh_allzero
#print axioms LibHHLCnn.hh_pos_of
#print axioms LibHHLCnn.hh_lc_nn

#print axioms LibHHLCnn.hstep_zero
#print axioms LibHHLCnn.hstep_pos
#print axioms LibHHLCnn.zero_or_exists
