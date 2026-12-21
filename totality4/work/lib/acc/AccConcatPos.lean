/-
  lib/acc/AccConcatPos.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha1): the sets of the
  binary concatenated design (outer Reed–Solomon over Z/(n+1) with coefficient lists p, inner Hadamard over t-bit
  words). Seed position posC t x w b = 2·(x·2^t + code w) + [b] for the outer point x, mask w ∈ {0,1}^t and bit b;
  the set of p takes, for every (x, w), the bit dotB w (binT t (p(x))). Positions determine (x, w, b), the masks of
  cube t are distinct, so each set has (n+1)·2^t distinct positions below r = 2·(n+1)·2^t.
    bitv, code, code_lt, code_inj, mem_len_cube, nd_cube       masks as numbers
    posC, posC_inj, posC_lt                                    positions
    setC, len_setC, nd_setC, lt_setC, mem_setC                 the sets
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccHadAgree

namespace LibAccConcatPos
open LibMod LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwParity LibAccNWGen LibAccNWPolys LibAccHadAgree

def bitv : Bool → Nat
  | false => 0
  | true => 1

theorem bitv_lt (b : Bool) : bitv b < 2 := by cases b <;> decide

theorem bitv_inj (b b' : Bool) (h : bitv b = bitv b') : b = b' := by
  cases b <;> cases b' <;> first | rfl | exact Nat.noConfusion h

def code : List Bool → Nat
  | [] => 0
  | b :: w => bitv b + 2 * code w

theorem code_lt : ∀ w : List Bool, code w < 2 ^ w.length
  | [] => Nat.succ_pos 0
  | b :: w => by
    show bitv b + 2 * code w < 2 ^ w.length * 2
    have h1 : code w + 1 ≤ 2 ^ w.length := code_lt w
    have h2 : bitv b + 2 * code w < 2 * (code w + 1) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right (bitv_lt b) _) (Nat.le_of_eq (by lib_nat))
    exact Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_of_eq (Nat.mul_comm _ _)))

theorem md_dv2 (b : Bool) (c : Nat) : md 2 (bitv b + 2 * c) = bitv b ∧ dv 2 (bitv b + 2 * c) = c :=
  md_unique (bitv_lt b) (Nat.add_comm _ _)

theorem code_inj : ∀ (w w' : List Bool), w.length = w'.length → code w = code w' → w = w'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | b :: w, b' :: w', h, e => by
    have e' : bitv b + 2 * code w = bitv b' + 2 * code w' := e
    have h1 := md_dv2 b (code w)
    have h2 := md_dv2 b' (code w')
    have eb : b = b' := bitv_inj b b' (h1.1.symm.trans ((congrArg (md 2) e').trans h2.1))
    have ec : code w = code w' := h1.2.symm.trans ((congrArg (dv 2) e').trans h2.2)
    rw [eb, code_inj w w' (Nat.succ.inj h) ec]

theorem mem_len_cube : ∀ (t : Nat) (ws : List (List Bool)), AllLen t ws → ∀ w, w ∈ ws → w.length = t
  | _, [], _, _, h => nomatch h
  | t, x :: ws, ⟨hx, hs⟩, w, h => by
    cases h with
    | head => exact hx
    | tail _ h2 => exact mem_len_cube t ws hs w h2

theorem mem_consL (b : Bool) (x : List Bool) : ∀ L : List (List Bool), x ∈ consL b L → ∃ y, y ∈ L ∧ x = b :: y
  | [], h => nomatch h
  | a :: L, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h2 =>
      match mem_consL b x L h2 with
      | ⟨y, hy, e⟩ => exact ⟨y, List.Mem.tail _ hy, e⟩

theorem nd_consL (b : Bool) : ∀ L : List (List Bool), Nd L → Nd (consL b L)
  | [], _ => trivial
  | a :: L, h => by
    refine ⟨fun x hx he => ?_, nd_consL b L h.2⟩
    match mem_consL b x L hx with
    | ⟨y, hy, e⟩ => exact h.1 y hy (List.cons.inj (e.symm.trans he)).2

theorem nd_cube : ∀ t, Nd (cube t)
  | 0 => ⟨(fun _ hb => nomatch hb), trivial⟩
  | t + 1 => nd_app _ _ (nd_consL false _ (nd_cube t)) (nd_consL true _ (nd_cube t)) (fun x h1 h2 =>
      match mem_consL false x _ h1, mem_consL true x _ h2 with
      | ⟨_, _, e1⟩, ⟨_, _, e2⟩ => Bool.noConfusion (List.cons.inj (e1.symm.trans e2)).1)

def posC (t x : Nat) (w : List Bool) (b : Bool) : Nat := 2 * (x * 2 ^ t + code w) + bitv b

theorem posC_inj (t x x' : Nat) (w w' : List Bool) (b b' : Bool) (hw : w.length = t) (hw' : w'.length = t)
    (h : posC t x w b = posC t x' w' b') : x = x' ∧ w = w' ∧ b = b' := by
  have g : ∀ (y : Nat) (v : List Bool) (c : Bool), md 2 (posC t y v c) = bitv c ∧ dv 2 (posC t y v c) = y * 2 ^ t + code v :=
    fun y v c => md_unique (bitv_lt c) rfl
  have gb := g x w b
  have gb' := g x' w' b'
  have eb : b = b' := bitv_inj b b' (gb.1.symm.trans ((congrArg (md 2) h).trans gb'.1))
  have ec : x * 2 ^ t + code w = x' * 2 ^ t + code w' := gb.2.symm.trans ((congrArg (dv 2) h).trans gb'.2)
  have k : ∀ (y : Nat) (v : List Bool), v.length = t → md (2 ^ t) (y * 2 ^ t + code v) = code v ∧ dv (2 ^ t) (y * 2 ^ t + code v) = y :=
    fun y v hv => md_unique (hv ▸ code_lt v) (Nat.mul_comm y (2 ^ t) ▸ rfl)
  have k1 := k x w hw
  have k2 := k x' w' hw'
  have ex : x = x' := k1.2.symm.trans ((congrArg (dv (2 ^ t)) ec).trans k2.2)
  have ew : code w = code w' := k1.1.symm.trans ((congrArg (md (2 ^ t)) ec).trans k2.1)
  exact ⟨ex, code_inj w w' (hw.trans hw'.symm) ew, eb⟩

theorem posC_lt (t x N : Nat) (w : List Bool) (b : Bool) (hw : w.length = t) (hx : x < N) :
    posC t x w b < 2 * (N * 2 ^ t) := by
  have h1 : x * 2 ^ t + code w < (x + 1) * 2 ^ t := by
    have h2 : x * 2 ^ t + code w < x * 2 ^ t + 2 ^ t := Nat.add_lt_add_left (hw ▸ code_lt w) _
    exact Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (Nat.succ_mul x (2 ^ t)).symm)
  have h3 : x * 2 ^ t + code w + 1 ≤ N * 2 ^ t := Nat.le_trans h1 (Nat.mul_le_mul_right _ hx)
  have h4 : 2 * (x * 2 ^ t + code w) + bitv b < 2 * (x * 2 ^ t + code w) + 2 := Nat.add_lt_add_left (bitv_lt b) _
  exact Nat.lt_of_lt_of_le h4 (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.mul_le_mul_left 2 h3))

variable (n t : Nat)

/-- the bit of coefficient list p at outer point x and mask w. -/
def bitC (p : List Nat) (x : Nat) (w : List Bool) : Bool := dotB w (binT t (evq (n + 1) p x))

/-- the set of coefficient list p. -/
def setC (p : List Nat) : List Nat :=
  bindN (fun x => mpN (fun w => posC t x w (bitC n t p x w)) (cube t)) (rng (n + 1))

theorem len_setC (p : List Nat) : (setC n t p).length = (n + 1) * 2 ^ t := by
  unfold setC
  rw [len_bindN _ (2 ^ t) (fun x => by rw [len_mpN, LibAccEwAvg.len_cube]), len_rng]

theorem mem_setC (p : List Nat) (s : Nat) (h : s ∈ setC n t p) :
    ∃ x w, x ∈ rng (n + 1) ∧ w ∈ cube t ∧ s = posC t x w (bitC n t p x w) :=
  match mem_bindN _ s _ h with
  | ⟨x, hx, hs⟩ =>
    match mem_mpN _ s _ hs with
    | ⟨w, hw, e⟩ => ⟨x, w, hx, hw, e.symm⟩

theorem lt_setC (p : List Nat) (s : Nat) (h : s ∈ setC n t p) : s < 2 * ((n + 1) * 2 ^ t) :=
  match mem_setC n t p s h with
  | ⟨x, w, hx, hw, e⟩ => e ▸ posC_lt t x (n + 1) w _ (mem_len_cube t _ (LibAccEwAvg.all_cube t) w hw)
      (LibAccNWView.rng_lt _ x hx)

theorem nd_mpN_inj {A : Type} (g : A → Nat) : ∀ L : List A, Nd L → (∀ a b, a ∈ L → b ∈ L → g a = g b → a = b) →
    Nd (mpN g L)
  | [], _, _ => trivial
  | a :: L, hL, hg => by
    refine ⟨fun y hy he => ?_, nd_mpN_inj g L hL.2 (fun a' b' ha hb => hg a' b' (List.Mem.tail _ ha) (List.Mem.tail _ hb))⟩
    match mem_mpN g y L hy with
    | ⟨a', ha', e⟩ =>
      exact hL.1 a' ha' (hg a' a (List.Mem.tail _ ha') (List.Mem.head _) (e.trans he))

theorem nd_bindN_sep (h : Nat → List Nat) : ∀ L : List Nat, Nd L → (∀ x, Nd (h x)) →
    (∀ x y s, s ∈ h x → s ∈ h y → x = y) → Nd (bindN h L)
  | [], _, _, _ => trivial
  | x :: L, hL, hx, hs => by
    show Nd (h x ++ bindN h L)
    refine nd_app _ _ (hx x) (nd_bindN_sep h L hL.2 hx hs) (fun s h1 h2 => ?_)
    match mem_bindN h s L h2 with
    | ⟨y, hy, hs2⟩ => exact hL.1 y hy (hs x y s h1 hs2).symm

theorem nd_setC (p : List Nat) : Nd (setC n t p) := by
  unfold setC
  refine nd_bindN_sep _ _ (nd_polys.nd_of_dist _ (LibAccNWDesignQ.dist_rng _)) (fun x => ?_) (fun x y s h1 h2 => ?_)
  · refine nd_mpN_inj _ _ (nd_cube t) (fun a b ha hb e => ?_)
    exact (posC_inj t x x a b _ _ (mem_len_cube t _ (LibAccEwAvg.all_cube t) a ha)
      (mem_len_cube t _ (LibAccEwAvg.all_cube t) b hb) e).2.1
  · match mem_mpN _ s _ h1, mem_mpN _ s _ h2 with
    | ⟨a, ha, e1⟩, ⟨b, hb, e2⟩ =>
      exact (posC_inj t x y a b _ _ (mem_len_cube t _ (LibAccEwAvg.all_cube t) a ha)
        (mem_len_cube t _ (LibAccEwAvg.all_cube t) b hb) (e1.trans e2.symm)).1

end LibAccConcatPos

#print axioms LibAccConcatPos.bitv_lt
#print axioms LibAccConcatPos.bitv_inj
#print axioms LibAccConcatPos.code_lt
#print axioms LibAccConcatPos.md_dv2
#print axioms LibAccConcatPos.code_inj
#print axioms LibAccConcatPos.mem_len_cube
#print axioms LibAccConcatPos.mem_consL
#print axioms LibAccConcatPos.nd_consL
#print axioms LibAccConcatPos.nd_cube
#print axioms LibAccConcatPos.posC_inj
#print axioms LibAccConcatPos.posC_lt
#print axioms LibAccConcatPos.len_setC
#print axioms LibAccConcatPos.mem_setC
#print axioms LibAccConcatPos.lt_setC
#print axioms LibAccConcatPos.nd_mpN_inj
#print axioms LibAccConcatPos.nd_bindN_sep
#print axioms LibAccConcatPos.nd_setC
