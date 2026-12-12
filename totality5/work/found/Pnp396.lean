/-
  T330 piece 396. found/Pnp396 -- the input copy of rmTM (direction RM -> TM of P_RM = P_TM).

  rmTM starts in phase a1 with the input x on tape 0 and every other tape blank. Phase a1 runs
  right over the input (|x| steps) and turns left at the first blank (one step, phase a2). Phase a2
  erases the last input cell and pushes its bit on tape 14 (register 13), |x| times, and at the
  blank cell 0 goes to bq 0 (one step). After |x| + 1 + |x| + 1 Turing steps the configuration
  simulates the register machine at pc 0 with registers inpR x (Pnp59: x in register 13, all
  else empty).
    * sym_i, nb0, bt0, keep_tape, keep_head, mvH_lt, len_snoc, snoc_of, app_assoc'', app_nil', m7, c_a1, c_a2, inp_low, blank_keep;
    * Blank, A1, A2, a1_step, a1_turn, a2_step, a2_end, a1_run, a2_run, init_A1, copy_sim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp394
import found.Pnp59

namespace Found.Pnp396

open Found.Pnp1 (read)
open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins nthI selR)
open Found.Pnp52 (rv)
open Found.Pnp386 (Mv MTM MC symsL sel stepM runM mvH inpBit initM run_add)
open Found.Pnp388 (oh Ph code inp_high inp_snoc inp_rv_cons beq_self' fixL_oh)
open Found.Pnp390 (Out symN keepW stayM upW upM stepP mOf rmTM symN_symsL nbS btS)
open Found.Pnp392 (LayS Sim tape_step head_step q_step nthd_cell beq_succ)
open Found.Pnp394 (keep_cells)
open Found.Pnp329 (beq_eq)
open Found.Pnp59 (inpR)

/-- The symbol under head i (i <= R). -/
theorem sym_i (D : List Ins) (R : Nat) (c : MC) (i : Nat) (hi : i <= R) :
    symN (symsL (rmTM D R) c 0 (R + 1)) i = read (c.tapes i (c.heads i)) 0 2 := by
  rw [symN_symsL (rmTM D R) c (R + 1) 0 i (Nat.lt_succ_of_le hi), Nat.zero_add]
  rfl

theorem nb0 (D : List Ins) (R : Nat) (c : MC) :
    nbS (symsL (rmTM D R) c 0 (R + 1)) 0 = c.tapes 0 (c.heads 0) 0 := by
  show nthd (symN (symsL (rmTM D R) c 0 (R + 1)) 0) 0 = _
  rw [sym_i D R c 0 (Nat.zero_le R)]
  rfl

theorem bt0 (D : List Ins) (R : Nat) (c : MC) :
    btS (symsL (rmTM D R) c 0 (R + 1)) 0 = c.tapes 0 (c.heads 0) 1 := by
  show nthd (symN (symsL (rmTM D R) c 0 (R + 1)) 0) 1 = _
  rw [sym_i D R c 0 (Nat.zero_le R)]
  rfl

/-- A tape that is written back keeps its layout. -/
theorem keep_tape (D : List Ins) (R : Nat) (c : MC) (p : Ph) (hp : code p < mOf D)
    (hq : c.q = oh (mOf D) (code p)) (hh : Found.Pnp390.isHn p = false) (i : Nat) (hi : i <= R)
    (L : List Bool) (ht : forall j b, c.tapes i j b = inpBit L j b)
    (hw : (stepP D (symsL (rmTM D R) c 0 (R + 1)) p).w i = symN (symsL (rmTM D R) c 0 (R + 1)) i) :
    forall j b, (stepM (rmTM D R) c).tapes i j b = inpBit L j b := by
  intro j b
  rw [tape_step D R c p hp hq hh i hi j b, hw, sym_i D R c i hi,
    keep_cells (c.tapes i) L ht (c.heads i) j b, ht j b]

/-- A head that stays. -/
theorem keep_head (D : List Ins) (R : Nat) (c : MC) (p : Ph) (hp : code p < mOf D)
    (hq : c.q = oh (mOf D) (code p)) (hh : Found.Pnp390.isHn p = false) (i : Nat) (hi : i <= R)
    (hm : (stepP D (symsL (rmTM D R) c 0 (R + 1)) p).mv i = Mv.st) :
    (stepM (rmTM D R) c).heads i = c.heads i := by
  rw [head_step D R c p hp hq hh i hi, hm]
  rfl

theorem mvH_lt : forall n : Nat, mvH Mv.lt n = Nat.pred n
  | 0 => rfl
  | _ + 1 => rfl

theorem len_snoc (a : Bool) : forall p : List Bool, (p ++ [a]).length = p.length + 1
  | [] => rfl
  | _ :: p => congrArg Nat.succ (len_snoc a p)

theorem snoc_of (b : Bool) : forall l : List Bool,
    Exists fun p : List Bool => Exists fun a : Bool => b :: l = p ++ [a]
  | [] => ⟨[], b, rfl⟩
  | c :: l => by
    have ⟨p, a, e⟩ := snoc_of c l
    exact ⟨b :: p, a, by rw [e]; rfl⟩

theorem app_assoc'' : forall (x y z : List Bool), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | b :: x, y, z => congrArg (List.cons b) (app_assoc'' x y z)

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil' l)

theorem m7 (D : List Ins) : 7 <= mOf D := Nat.le_add_left 7 _

theorem c_a1 (D : List Ins) : code Ph.a1 < mOf D :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 6) (m7 D)

theorem c_a2 (D : List Ins) : code Ph.a2 < mOf D :=
  Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 5)) (m7 D)

/-- Registers r < R: register 13 holds s, all others are empty. -/
def Blank (R : Nat) (c : MC) (s : List Bool) : Prop :=
  forall r, r < R -> LayS (c.tapes (r + 1)) (c.heads (r + 1)) (selR (Nat.beq r 13) s [])

def A1 (D : List Ins) (R : Nat) (x : List Bool) (c : MC) (k : Nat) : Prop :=
  c.q = oh (mOf D) (code Ph.a1) /\ (forall j b, c.tapes 0 j b = inpBit x j b) /\ c.heads 0 = k /\
    Blank R c []

def A2 (D : List Ins) (R : Nat) (c : MC) (p s : List Bool) : Prop :=
  c.q = oh (mOf D) (code Ph.a2) /\ (forall j b, c.tapes 0 j b = inpBit p j b) /\
    c.heads 0 = Nat.pred p.length /\ Blank R c s

theorem inp_low : forall (l : List Bool) (k : Nat), k < l.length -> inpBit l k 0 = true
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _ => rfl
  | _ :: l, k + 1, h => inp_low l k (Nat.lt_of_succ_lt_succ h)

/-- Registers whose tape is written back and whose head stays keep Blank. -/
theorem blank_keep (D : List Ins) (R : Nat) (c : MC) (p : Ph) (hp : code p < mOf D)
    (hq : c.q = oh (mOf D) (code p)) (hh : Found.Pnp390.isHn p = false) (s : List Bool)
    (hb : Blank R c s)
    (hw : forall r, r < R -> (stepP D (symsL (rmTM D R) c 0 (R + 1)) p).w (r + 1) =
      symN (symsL (rmTM D R) c 0 (R + 1)) (r + 1))
    (hm : forall r, r < R -> (stepP D (symsL (rmTM D R) c 0 (R + 1)) p).mv (r + 1) = Mv.st) :
    Blank R (stepM (rmTM D R) c) s := by
  intro r hr
  have ⟨ht, hhd⟩ := hb r hr
  refine And.intro ?_ ?_
  · exact keep_tape D R c p hp hq hh (r + 1) hr _ ht (hw r hr)
  · rw [keep_head D R c p hp hq hh (r + 1) hr (hm r hr)]
    exact hhd

/-- Phase a1 over an input cell. -/
theorem a1_step (D : List Ins) (R : Nat) (x : List Bool) (c : MC) (k : Nat) (hk : k < x.length)
    (hs : A1 D R x c k) : A1 D R x (stepM (rmTM D R) c) (k + 1) := by
  have ⟨hq, ht0, hh0, hb⟩ := hs
  have hn : nbS (symsL (rmTM D R) c 0 (R + 1)) 0 = true := by
    rw [nb0, hh0, ht0 k 0, inp_low x k hk]
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) Ph.a1 =
      Out.mk Ph.a1 (keepW (symsL (rmTM D R) c 0 (R + 1))) (upM stayM 0 Mv.rt) := by
    show Found.Pnp390.selO (nbS (symsL (rmTM D R) c 0 (R + 1)) 0) _ _ = _
    rw [hn]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q_step D R c Ph.a1 (c_a1 D) hq rfl, hO]
  · exact keep_tape D R c Ph.a1 (c_a1 D) hq rfl 0 (Nat.zero_le R) x ht0 (by rw [hO]; rfl)
  · rw [head_step D R c Ph.a1 (c_a1 D) hq rfl 0 (Nat.zero_le R), hO, hh0]
    rfl
  · exact blank_keep D R c Ph.a1 (c_a1 D) hq rfl [] hb (fun r _ => by rw [hO]; rfl)
      (fun r _ => by rw [hO]; rfl)

/-- Phase a1 at the first blank: turn left, phase a2. -/
theorem a1_turn (D : List Ins) (R : Nat) (x : List Bool) (c : MC)
    (hs : A1 D R x c x.length) : A2 D R (stepM (rmTM D R) c) x [] := by
  have ⟨hq, ht0, hh0, hb⟩ := hs
  have hn : nbS (symsL (rmTM D R) c 0 (R + 1)) 0 = false := by
    rw [nb0, hh0, ht0 x.length 0, inp_high x x.length 0 (Nat.le_refl _)]
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) Ph.a1 =
      Out.mk Ph.a2 (keepW (symsL (rmTM D R) c 0 (R + 1))) (upM stayM 0 Mv.lt) := by
    show Found.Pnp390.selO (nbS (symsL (rmTM D R) c 0 (R + 1)) 0) _ _ = _
    rw [hn]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q_step D R c Ph.a1 (c_a1 D) hq rfl, hO]
  · exact keep_tape D R c Ph.a1 (c_a1 D) hq rfl 0 (Nat.zero_le R) x ht0 (by rw [hO]; rfl)
  · rw [head_step D R c Ph.a1 (c_a1 D) hq rfl 0 (Nat.zero_le R), hO, hh0]
    exact mvH_lt x.length
  · exact blank_keep D R c Ph.a1 (c_a1 D) hq rfl [] hb (fun r _ => by rw [hO]; rfl)
      (fun r _ => by rw [hO]; rfl)

/-- Phase a2 over the last input cell a: erase it, push a on register 13. -/
theorem a2_step (D : List Ins) (R : Nat) (hR : 14 <= R) (c : MC) (p s : List Bool) (a : Bool)
    (hs : A2 D R c (p ++ [a]) s) : A2 D R (stepM (rmTM D R) c) p (a :: s) := by
  have ⟨hq, ht0, hh0', hb⟩ := hs
  have hh0 : c.heads 0 = p.length := by rw [hh0', len_snoc]; rfl
  have hn : nbS (symsL (rmTM D R) c 0 (R + 1)) 0 = true := by
    rw [nb0, hh0, ht0 p.length 0, inp_snoc a p p.length 0, beq_self' p.length]
    rfl
  have hbt : btS (symsL (rmTM D R) c 0 (R + 1)) 0 = a := by
    rw [bt0, hh0, ht0 p.length 1, inp_snoc a p p.length 1, beq_self' p.length]
    rfl
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) Ph.a2 =
      Out.mk Ph.a2 (upW (upW (keepW (symsL (rmTM D R) c 0 (R + 1))) 0 []) 14 [true, a])
        (upM (upM stayM 0 Mv.lt) 14 Mv.rt) := by
    show Found.Pnp390.selO (nbS (symsL (rmTM D R) c 0 (R + 1)) 0)
      (Out.mk Ph.a2 (upW (upW (keepW (symsL (rmTM D R) c 0 (R + 1))) 0 []) 14
        [true, btS (symsL (rmTM D R) c 0 (R + 1)) 0]) (upM (upM stayM 0 Mv.lt) 14 Mv.rt)) _ = _
    rw [hn, hbt]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q_step D R c Ph.a2 (c_a2 D) hq rfl, hO]
  · intro j b
    rw [tape_step D R c Ph.a2 (c_a2 D) hq rfl 0 (Nat.zero_le R) j b, hO]
    show sel (Nat.beq j (c.heads 0)) (nthd [] b) (c.tapes 0 j b) = inpBit p j b
    rw [hh0, ht0 j b, inp_snoc a p j b]
    cases e : Nat.beq j p.length with
    | false => rfl
    | true =>
      rw [beq_eq j p.length e, inp_high p p.length b (Nat.le_refl _)]
      rfl
  · rw [head_step D R c Ph.a2 (c_a2 D) hq rfl 0 (Nat.zero_le R), hO, hh0]
    exact mvH_lt p.length
  · intro r hr
    have hi : r + 1 <= R := hr
    cases e : Nat.beq r 13 with
    | true =>
      have er : r = 13 := beq_eq r 13 e
      subst er
      have ⟨ht, hh⟩ := hb 13 hr
      have ht' : forall j b, c.tapes 14 j b = inpBit (rv s) j b := ht
      refine And.intro ?_ ?_
      · intro j b
        rw [tape_step D R c Ph.a2 (c_a2 D) hq rfl 14 hR j b, hO]
        show sel (Nat.beq j (c.heads 14)) (nthd [true, a] b) (c.tapes 14 j b) = inpBit (rv (a :: s)) j b
        rw [ht' j b, hh, inp_rv_cons, nthd_cell]
        rfl
      · rw [head_step D R c Ph.a2 (c_a2 D) hq rfl 14 hR, hO, hh]
        rfl
    | false =>
      have ⟨ht, hh⟩ := hb r hr
      rw [e] at ht hh
      refine And.intro ?_ ?_
      · exact keep_tape D R c Ph.a2 (c_a2 D) hq rfl (r + 1) hi _ ht (by
          rw [hO]
          show Found.Pnp390.selL (Nat.beq (r + 1) 14) [true, a] _ = _
          rw [beq_succ, e]
          rfl)
      · rw [keep_head D R c Ph.a2 (c_a2 D) hq rfl (r + 1) hi (by
          rw [hO]
          show Found.Pnp390.selM (Nat.beq (r + 1) 14) Mv.rt _ = _
          rw [beq_succ, e]
          rfl)]
        exact hh

/-- Phase a2 at the blank cell 0: go to bq 0; the configuration simulates pc 0. -/
theorem a2_end (D : List Ins) (R : Nat) (c : MC) (s : List Bool)
    (hs : A2 D R c [] s) : Sim D R (stepM (rmTM D R) c) 0 (inpR s) := by
  have ⟨hq, ht0, hh0, hb⟩ := hs
  have hn : nbS (symsL (rmTM D R) c 0 (R + 1)) 0 = false := by
    rw [nb0, hh0, ht0]
    rfl
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) Ph.a2 =
      Out.mk (Ph.bq 0) (keepW (symsL (rmTM D R) c 0 (R + 1))) stayM := by
    show Found.Pnp390.selO (nbS (symsL (rmTM D R) c 0 (R + 1)) 0) _ _ = _
    rw [hn]
    rfl
  refine And.intro ?_ ?_
  · rw [q_step D R c Ph.a2 (c_a2 D) hq rfl, hO]
  · exact blank_keep D R c Ph.a2 (c_a2 D) hq rfl s hb (fun r _ => by rw [hO]; rfl)
      (fun r _ => by rw [hO]; rfl)

theorem a1_run (D : List Ins) (R : Nat) (x : List Bool) (c : MC) (k : Nat) (hs : A1 D R x c k) :
    forall n, k + n <= x.length -> A1 D R x (runM (rmTM D R) n c) (k + n)
  | 0, _ => hs
  | n + 1, h => a1_step D R x (runM (rmTM D R) n c) (k + n) h (a1_run D R x c k hs n
      (Nat.le_trans (Nat.le_succ (k + n)) h))

theorem a2_run (D : List Ins) (R : Nat) (hR : 14 <= R) :
    forall (n : Nat) (p s : List Bool) (c : MC), p.length = n -> A2 D R c p s ->
      A2 D R (runM (rmTM D R) n c) [] (p ++ s)
  | 0, [], s, c, _, hs => hs
  | 0, _ :: _, _, _, h, _ => nomatch h
  | n + 1, [], _, _, h, _ => nomatch h
  | n + 1, b :: l, s, c, h, hs => by
    have ⟨p, a, e⟩ := snoc_of b l
    rw [e] at h hs
    rw [e]
    have hl : p.length = n := Nat.succ.inj (Eq.trans (len_snoc a p).symm h)
    have h1 := a2_run D R hR n p (a :: s) (stepM (rmTM D R) c) hl (a2_step D R hR c p s a hs)
    have hr : runM (rmTM D R) (n + 1) c = runM (rmTM D R) n (stepM (rmTM D R) c) := by
      have h2 := run_add (rmTM D R) c 1 n
      rw [Nat.add_comm 1 n] at h2
      exact h2
    rw [hr, app_assoc'']
    exact h1

theorem init_A1 (D : List Ins) (R : Nat) (x : List Bool) : A1 D R x (initM (rmTM D R) x) 0 := by
  refine ⟨?_, fun _ _ => rfl, rfl, ?_⟩
  · show Found.Pnp386.fixL (mOf D) (oh (mOf D) 0) = oh (mOf D) 0
    exact fixL_oh (mOf D) 0
  · intro r _
    cases Nat.beq r 13 with
    | true => exact And.intro (fun _ _ => rfl) rfl
    | false => exact And.intro (fun _ _ => rfl) rfl

/-- The input copy: after |x| + 1 + |x| + 1 steps rmTM simulates pc 0 with registers inpR x. -/
theorem copy_sim (D : List Ins) (R : Nat) (hR : 14 <= R) (x : List Bool) :
    Sim D R (runM (rmTM D R) (x.length + 1 + x.length + 1) (initM (rmTM D R) x)) 0 (inpR x) := by
  have h1 := a1_run D R x _ 0 (init_A1 D R x) x.length (by rw [Nat.zero_add]; exact Nat.le_refl _)
  rw [Nat.zero_add] at h1
  have h2 := a1_turn D R x _ h1
  have h3 := a2_run D R hR x.length x [] _ rfl h2
  rw [app_nil'] at h3
  have h4 := a2_end D R _ x h3
  have e := run_add (rmTM D R) (initM (rmTM D R) x) (x.length + 1) x.length
  show Sim D R (stepM (rmTM D R) (runM (rmTM D R) (x.length + 1 + x.length) (initM (rmTM D R) x))) 0 (inpR x)
  rw [e]
  exact h4

end Found.Pnp396

#print axioms Found.Pnp396.sym_i
#print axioms Found.Pnp396.nb0
#print axioms Found.Pnp396.bt0
#print axioms Found.Pnp396.keep_tape
#print axioms Found.Pnp396.keep_head
#print axioms Found.Pnp396.mvH_lt
#print axioms Found.Pnp396.len_snoc
#print axioms Found.Pnp396.snoc_of
#print axioms Found.Pnp396.app_assoc''
#print axioms Found.Pnp396.app_nil'
#print axioms Found.Pnp396.m7
#print axioms Found.Pnp396.c_a1
#print axioms Found.Pnp396.c_a2
#print axioms Found.Pnp396.inp_low
#print axioms Found.Pnp396.blank_keep
#print axioms Found.Pnp396.a1_step
#print axioms Found.Pnp396.a1_turn
#print axioms Found.Pnp396.a2_step
#print axioms Found.Pnp396.a2_end
#print axioms Found.Pnp396.a1_run
#print axioms Found.Pnp396.a2_run
#print axioms Found.Pnp396.init_A1
#print axioms Found.Pnp396.copy_sim
