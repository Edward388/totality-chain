/-
  Line two-counter machines → Turing machines, part 3, and μ → Turing.
  found/TwoTM3 — every step of a two-counter program is simulated by its
  Turing machine on the unary tape (step_sim), so every run is (run_sim), and
  a halted program is a halted machine (two_to_tm).  The compiled register
  program of a μ-recursive term (found/RegComp2) uses only registers below
  k + 1 + sz h (u_comp), so with Minsky (found/Minsky3): for every μ-recursive
  evaluation Ev h args n there is a Turing machine run from the tape of the
  code E s K to a halted tape of the code E s' K with s' k = n (mu_to_tm).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.TwoTM2
import found.TMMu

namespace Found

namespace TT

open TMR RM RC Mk CT3 Rec

/-! ## the run -/

theorem step_sim (prog : List Ins) (pc x y : Nat) (hn : fetch prog pc ≠ .halt) :
    TMR.Reach (tmOf prog) (enc ⟨pc, x, y⟩) (enc (step prog ⟨pc, x, y⟩)) := by
  show TMR.Reach _ _ (enc (exec (fetch prog pc) ⟨pc, x, y⟩))
  match hi : fetch prog pc with
  | .inc0 g => exact g_inc0 prog pc g hi x y
  | .inc1 g => exact g_inc1 prog pc g hi x y
  | .dec0 a b =>
    cases x with
    | zero => exact (g_dec0 prog pc a b hi y).1
    | succ x' => exact (g_dec0 prog pc a b hi y).2 x'
  | .dec1 a b =>
    cases y with
    | zero => exact (g_dec1 prog pc a b hi x).1
    | succ y' => exact (g_dec1 prog pc a b hi x).2 y'
  | .halt => exact absurd hi hn

theorem run_sim (prog : List Ins) (c : Cf) : (t : Nat) → TMR.Reach (tmOf prog) (enc c) (enc (run prog c t))
  | 0 => .refl _
  | t + 1 => by
    show TMR.Reach _ _ (enc (step prog (run prog c t)))
    match hr : run prog c t with
    | ⟨pc, x, y⟩ =>
      have ih := run_sim prog c t
      rw [hr] at ih
      have go : ∀ i, fetch prog pc = i → TMR.Reach (tmOf prog) (enc c) (enc (exec (fetch prog pc) ⟨pc, x, y⟩)) := by
        intro i hi
        match i, hi with
        | .halt, hi => rw [hi]; exact ih
        | .inc0 _, hi => exact rtrans ih (step_sim prog pc x y (fun e => nomatch hi.symm.trans e))
        | .inc1 _, hi => exact rtrans ih (step_sim prog pc x y (fun e => nomatch hi.symm.trans e))
        | .dec0 _ _, hi => exact rtrans ih (step_sim prog pc x y (fun e => nomatch hi.symm.trans e))
        | .dec1 _ _, hi => exact rtrans ih (step_sim prog pc x y (fun e => nomatch hi.symm.trans e))
      exact go _ rfl

theorem halted_of (prog : List Ins) (c : Cf) (hh : fetch prog c.pc = .halt) : Halted (tmOf prog) (enc c) :=
  (dl prog c.pc 0 false (ltlit8 0 rfl)).trans (by rw [hh]; rfl)

/-- two-counter machines → Turing machines -/
theorem two_to_tm (prog : List Ins) (x y : Nat) (c' : Cf) (h : Mk.Reach prog ⟨0, x, y⟩ c')
    (hh : fetch prog c'.pc = .halt) :
    TMR.Reach (tmOf prog) ⟨0, ones x, false, ones y⟩ (enc c') ∧ Halted (tmOf prog) (enc c') :=
  match h with
  | ⟨t, ht⟩ => ⟨ht ▸ run_sim prog ⟨0, x, y⟩ t, halted_of prog c' hh⟩

/-! ## registers used by compiled μ-recursive terms -/

mutual
def sz : MR → Nat
  | .zero => 1
  | .succ => 1
  | .proj _ => 1
  | .comp f gs => gs.length + szL gs + sz f
  | .prec f g => 5 + sz f + sz g
  | .mu f => 3 + sz f
def szL : List MR → Nat
  | [] => 1
  | g :: gs => sz g + szL gs
end

theorem le_split {a b K : Nat} (h : a + b ≤ K) : a ≤ K := Nat.le_trans (Nat.le_add_right a b) h
theorem lt_split {a b K : Nat} (h : a + (b + 1) ≤ K) : a < K :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos b)) h
theorem le_re {a b c K : Nat} (e : a + b = c) (h : c ≤ K) : a ≤ K := le_split (e ▸ h)

theorem nthR_low {K : Nat} : (ins : List Nat) → (i x : Nat) → Low ins K → nthR ins i = some x → x < K
  | [], _, _, _, h => nomatch h
  | y :: _, 0, x, hl, h => by
    have e : y = x := Option.some.inj h
    rw [← e]
    exact hl y (List.Mem.head _)
  | _ :: l, k + 1, x, hl, h => nthR_low l k x (fun z m => hl z (List.Mem.tail _ m)) h

theorem u_cp {K : Nat} (ins : List Nat) (i o t : Nat) (hl : Low ins K) (ho : o < K) (ht : t < K) :
    Uses K (cp ins i o t) := by
  unfold cp
  match hn : nthR ins i with
  | some x => exact TMMu.u_copy (nthR_low ins i x hl hn) ho ht
  | none => exact TMMu.u_clear ho

theorem low_tail {K x : Nat} {l : List Nat} (h : Low (x :: l) K) : Low l K := fun z m => h z (List.Mem.tail _ m)

mutual
theorem u_comp {K : Nat} : (h : MR) → (ins : List Nat) → (o fr : Nat) → Low ins K → o < K → fr + sz h ≤ K →
    Uses K (comp h ins o fr)
  | .zero, _, _, _, _, ho, _ => TMMu.u_clear ho
  | .succ, ins, o, fr, hl, ho, hf =>
    (⟨u_cp ins 0 o fr hl ho (lt_split (b := 0) hf), ho⟩ : Uses K (cp ins 0 o fr) ∧ o < K)
  | .proj i, ins, o, fr, hl, ho, hf => u_cp ins i o fr hl ho (lt_split (b := 0) hf)
  | .comp f gs, ins, o, fr, hl, ho, hf =>
    (⟨u_compL gs ins fr (fr + gs.length) hl (le_re (b := szL gs + sz f) (by show fr + gs.length + (szL gs + sz f) = fr + (gs.length + szL gs + sz f); lib_nat) hf)
        (le_re (b := sz f) (by show fr + gs.length + szL gs + sz f = fr + (gs.length + szL gs + sz f); lib_nat) hf),
      u_comp f (outsFrom fr gs.length) o (fr + gs.length) (low_mono (low_outs fr gs.length)
        (le_re (b := szL gs + sz f) (by show fr + gs.length + (szL gs + sz f) = fr + (gs.length + szL gs + sz f); lib_nat) hf)) ho
        (le_re (b := szL gs) (by show fr + gs.length + sz f + szL gs = fr + (gs.length + szL gs + sz f); lib_nat) hf)⟩ :
      Uses K (compL gs ins fr (fr + gs.length)) ∧ Uses K (comp f (outsFrom fr gs.length) o (fr + gs.length)))
  | .prec f g, [], o, fr, hl, ho, hf =>
    u_comp f [] o fr hl ho (le_re (b := 5 + sz g) (by show fr + sz f + (5 + sz g) = fr + (5 + sz f + sz g); lib_nat) hf)
  | .prec f g, x :: rest, o, fr, hl, ho, hf => by
    have l4 : fr + 4 < K := lt_split (b := sz f + sz g) (by rw [show fr + 4 + (sz f + sz g + 1) = fr + (5 + sz f + sz g) by lib_nat]; exact hf)
    have l3 : fr + 3 < K := Nat.lt_trans (Nat.lt_succ_self _) l4
    have l2 : fr + 2 < K := Nat.lt_trans (Nat.lt_succ_self _) l3
    have l1 : fr + 1 < K := Nat.lt_trans (Nat.lt_succ_self _) l2
    have l0 : fr < K := Nat.lt_trans (Nat.lt_succ_self _) l1
    have uf := u_comp f rest fr (fr + 4) (low_tail hl) l0
      (le_re (b := 1 + sz g) (by show fr + 4 + sz f + (1 + sz g) = fr + (5 + sz f + sz g); lib_nat) hf)
    have ug := u_comp g ((fr + 1) :: fr :: rest) (fr + 3) (fr + 4) (low_cons l1 (low_cons l0 (low_tail hl))) l3
      (le_re (b := 1 + sz f) (by show fr + 4 + sz g + (1 + sz f) = fr + (5 + sz f + sz g); lib_nat) hf)
    have hx : x < K := hl x (List.Mem.head _)
    exact (⟨uf, TMMu.u_clear l1, TMMu.u_copy hx l2 l3, ⟨l2,
      (⟨ug, TMMu.u_copy l3 l0 l4, l1, l2⟩ :
        Uses K (comp g ((fr + 1) :: fr :: rest) (fr + 3) (fr + 4)) ∧ Uses K (copy (fr + 3) fr (fr + 4)) ∧ fr + 1 < K ∧ fr + 2 < K)⟩,
      TMMu.u_copy l0 ho l4⟩ :
      Uses K (comp f rest fr (fr + 4)) ∧ Uses K (clear (fr + 1)) ∧ Uses K (copy x (fr + 2) (fr + 3)) ∧ (fr + 2 < K ∧
        Uses K (precBody (comp g ((fr + 1) :: fr :: rest) (fr + 3) (fr + 4)) fr)) ∧ Uses K (copy fr o (fr + 4)))
  | .mu f, ins, o, fr, hl, ho, hf => by
    have l2 : fr + 2 < K := lt_split (b := sz f) (by rw [show fr + 2 + (sz f + 1) = fr + (3 + sz f) by lib_nat]; exact hf)
    have l1 : fr + 1 < K := Nat.lt_trans (Nat.lt_succ_self _) l2
    have l0 : fr < K := Nat.lt_trans (Nat.lt_succ_self _) l1
    have uf := u_comp f (fr :: ins) (fr + 1) (fr + 2) (low_cons l0 hl) l1
      (le_re (b := 1) (by show fr + 2 + sz f + 1 = fr + (3 + sz f); lib_nat) hf)
    exact (⟨TMMu.u_clear l0, uf, ⟨l1, l0, uf⟩, TMMu.u_copy l0 ho l2⟩ :
      Uses K (clear fr) ∧ Uses K (comp f (fr :: ins) (fr + 1) (fr + 2)) ∧ (fr + 1 < K ∧ fr < K ∧
        Uses K (comp f (fr :: ins) (fr + 1) (fr + 2))) ∧ Uses K (copy fr o (fr + 2)))
theorem u_compL {K : Nat} : (gs : List MR) → (ins : List Nat) → (k b : Nat) → Low ins K → k + gs.length ≤ K →
    b + szL gs ≤ K → Uses K (compL gs ins k b)
  | [], _, _, _, _, _, hb => TMMu.u_clear (lt_split (b := 0) hb)
  | g :: gs, ins, k, b, hl, hk, hb =>
    (⟨u_comp g ins k b hl (lt_split (b := gs.length) hk) (le_re (b := szL gs) (by show b + sz g + szL gs = b + (sz g + szL gs); lib_nat) hb),
      u_compL gs ins (k + 1) b hl (le_re (b := 0) (by show k + 1 + gs.length + 0 = k + (gs.length + 1); lib_nat) hk)
        (le_re (b := sz g) (by show b + szL gs + sz g = b + (sz g + szL gs); lib_nat) hb)⟩ :
      Uses K (comp g ins k b) ∧ Uses K (compL gs ins (k + 1) b))
end

/-- μ-recursive functions → Turing machines: an evaluation of h on the registers 0..k-1 of s is
  carried out by a Turing machine, from the unary tape of the code of s to a halted tape of the code
  of a store holding the value in register k -/
theorem mu_to_tm (h : MR) (k : Nat) (s : Store) (n : Nat) (d : Ev h (rd s (outsFrom 0 k)) n) :
    ∃ s', s' k = n ∧
      TMR.Reach (tmOf (Mk.prog (comp h (outsFrom 0 k) k (k + 1))))
        ⟨0, ones (E s (k + 1 + sz h)), false, 0⟩
        (enc ⟨clen (comp h (outsFrom 0 k) k (k + 1)), E s' (k + 1 + sz h), 0⟩) ∧
      Halted (tmOf (Mk.prog (comp h (outsFrom 0 k) k (k + 1))))
        (enc ⟨clen (comp h (outsFrom 0 k) k (k + 1)), E s' (k + 1 + sz h), 0⟩) :=
  match mu_to_register h k s n d with
  | ⟨s', r, hk, _⟩ =>
    have hu : Uses (k + 1 + sz h) (comp h (outsFrom 0 k) k (k + 1)) :=
      u_comp h _ k (k + 1)
        (low_mono (by have := low_outs 0 k; rw [Nat.zero_add] at this; exact this) (Nat.le_trans (Nat.le_succ k) (Nat.le_add_right (k + 1) (sz h))))
        (lt_split (b := sz h) (Nat.le_of_eq (by lib_nat))) (Nat.le_refl _)
    match minsky _ _ hu r with
    | ⟨hr, hh⟩ => ⟨s', hk, two_to_tm _ _ 0 _ hr hh⟩

end TT

end Found

#print axioms Found.TT.step_sim
#print axioms Found.TT.run_sim
#print axioms Found.TT.two_to_tm
#print axioms Found.TT.u_comp
#print axioms Found.TT.mu_to_tm
#print axioms Found.TT.halted_of
#print axioms Found.TT.le_split
#print axioms Found.TT.lt_split
#print axioms Found.TT.le_re
#print axioms Found.TT.nthR_low
#print axioms Found.TT.u_cp
#print axioms Found.TT.low_tail
#print axioms Found.TT.u_compL
