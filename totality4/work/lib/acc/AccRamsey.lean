/-
  lib/acc/AccRamsey.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 155: a constructive
  multicolour Ramsey sequence. For an edge colouring col with colours < C and an increasing list L of length at least
  B C s (B C 0 = 0, B C (s+1) = C·B C s + 1), there is a sequence of s pairs (v, c) with increasing vertices from L
  such that every later vertex w satisfies col v w = c (ramsey_seq). The step is the class pigeonhole (cls_ph: if
  C·t ≤ |R| some colour class of R has at least t members, found by finite search). A final pigeonhole on the
  colour labels then gives a monochromatic clique; used to reduce an asymmetric degree-2 MOD_6 gate to a symmetric
  one (wall W34).
    filt, B, Asc, Good, cnt, cntS, cnt_split, cntS_one, sum_split, cntS_congr, cntS_zero, sum_filt, find_ge, sumS_le, cls_ph, mem_filt, asc_filt,
    ramsey_seq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod6Kummer

namespace LibAccRamsey

def filt (key : Nat → Nat) (c : Nat) : List Nat → List Nat
  | [] => []
  | w :: l => match Nat.beq (key w) c with
    | true => w :: filt key c l
    | false => filt key c l

def B (C : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => C * B C s + 1

def Asc : List Nat → Prop
  | [] => True
  | v :: l => (∀ w, w ∈ l → v < w) ∧ Asc l

def Good (col : Nat → Nat → Nat) : List (Nat × Nat) → Prop
  | [] => True
  | q :: l => (∀ r, r ∈ l → col q.1 r.1 = q.2 ∧ q.1 < r.1) ∧ Good col l

/-- 1 if key w = c. -/
def cnt (key : Nat → Nat) (w c : Nat) : Nat := match Nat.beq (key w) c with | true => 1 | false => 0

/-- Σ_{c < C} f c. -/
def cntS (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | C + 1 => cntS f C + f C

theorem cnt_split (key : Nat → Nat) (w : Nat) (l : List Nat) (c : Nat) :
    (filt key c (w :: l)).length = cnt key w c + (filt key c l).length := by
  show (match Nat.beq (key w) c with | true => w :: filt key c l | false => filt key c l).length =
    (match Nat.beq (key w) c with | true => 1 | false => 0) + (filt key c l).length
  match Nat.beq (key w) c with
  | true => exact Nat.add_comm _ 1
  | false => exact (Nat.zero_add _).symm

theorem cntS_one (key : Nat → Nat) (w : Nat) : ∀ C, (key w < C → cntS (cnt key w) C = 1) ∧
    (C ≤ key w → cntS (cnt key w) C = 0)
  | 0 => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | C + 1 => by
    have ih := cntS_one key w C
    constructor
    · intro h
      show cntS (cnt key w) C + (match Nat.beq (key w) C with | true => 1 | false => 0) = 1
      match Nat.lt_or_ge (key w) C with
      | Or.inl hl =>
        rw [ih.1 hl, LibAccModFlip.beq_lt (key w) C hl]
        rfl
      | Or.inr hg =>
        have e : key w = C := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
        rw [ih.2 hg, e, LibAccModFlip.beq_self]
        rfl
    · intro h
      show cntS (cnt key w) C + (match Nat.beq (key w) C with | true => 1 | false => 0) = 0
      rw [ih.2 (Nat.le_of_succ_le h), LibAccModFlip.beq_gt (key w) C h]
      rfl

theorem sum_split (f g : Nat → Nat) : ∀ C, cntS (fun c => f c + g c) C = cntS f C + cntS g C
  | 0 => rfl
  | C + 1 => by
    show cntS (fun c => f c + g c) C + (f C + g C) = cntS f C + f C + (cntS g C + g C)
    rw [sum_split f g C]
    generalize cntS f C = a
    generalize cntS g C = b
    lib_nat

theorem cntS_congr (f g : Nat → Nat) (h : ∀ c, f c = g c) : ∀ C, cntS f C = cntS g C
  | 0 => rfl
  | C + 1 => by
    show cntS f C + f C = cntS g C + g C
    rw [cntS_congr f g h C, h C]

theorem cntS_zero : ∀ C, cntS (fun _ => 0) C = 0
  | 0 => rfl
  | C + 1 => cntS_zero C

theorem sum_filt (key : Nat → Nat) (C : Nat) : ∀ R : List Nat, (∀ w, w ∈ R → key w < C) →
    cntS (fun c => (filt key c R).length) C = R.length
  | [], _ => (cntS_congr _ (fun _ => 0) (fun _ => rfl) C).trans (cntS_zero C)
  | w :: R, h => by
    rw [cntS_congr _ (fun c => cnt key w c + (filt key c R).length) (cnt_split key w R) C, sum_split,
      (cntS_one key w C).1 (h w (List.Mem.head _)), sum_filt key C R (fun u hu => h u (List.Mem.tail _ hu))]
    exact Nat.add_comm 1 R.length

theorem find_ge (f : Nat → Nat) (t : Nat) : ∀ C, (∃ c, c < C ∧ t ≤ f c) ∨ (∀ c, c < C → f c + 1 ≤ t)
  | 0 => Or.inr (fun c h => absurd h (Nat.not_lt_zero c))
  | C + 1 => match find_ge f t C with
    | Or.inl ⟨c, hc, h⟩ => Or.inl ⟨c, Nat.lt_succ_of_lt hc, h⟩
    | Or.inr hn => match Nat.lt_or_ge (f C) t with
      | Or.inr hg => Or.inl ⟨C, Nat.lt_succ_self C, hg⟩
      | Or.inl hl => Or.inr (fun c hc => match Nat.lt_or_ge c C with
        | Or.inl h => hn c h
        | Or.inr h => (Nat.le_antisymm (Nat.le_of_lt_succ hc) h) ▸ hl)

theorem sumS_le (f : Nat → Nat) (t : Nat) : ∀ C, (∀ c, c < C → f c + 1 ≤ t) → cntS f C + C ≤ C * t
  | 0, _ => Nat.zero_le _
  | C + 1, h => by
    rw [Nat.succ_mul]
    have ih := sumS_le f t C (fun c hc => h c (Nat.lt_succ_of_lt hc))
    have h1 := h C (Nat.lt_succ_self C)
    show cntS f C + f C + (C + 1) ≤ C * t + t
    have e : cntS f C + f C + (C + 1) = (cntS f C + C) + (f C + 1) := by
      generalize cntS f C = a
      generalize f C = b
      lib_nat
    rw [e]
    exact Nat.add_le_add ih h1

/-- **Class pigeonhole.** -/
theorem cls_ph (key : Nat → Nat) (C t : Nat) (hC : 0 < C) (R : List Nat) (hk : ∀ w, w ∈ R → key w < C)
    (hR : C * t ≤ R.length) : ∃ c, c < C ∧ t ≤ (filt key c R).length :=
  match find_ge (fun c => (filt key c R).length) t C with
  | Or.inl h => h
  | Or.inr hn => by
    have h1 := sumS_le (fun c => (filt key c R).length) t C hn
    rw [sum_filt key C R hk] at h1
    exact absurd (Nat.le_trans (Nat.add_le_add_right hR C) h1)
      (Nat.not_le_of_gt (Nat.lt_add_of_pos_right hC))

theorem mem_filt (key : Nat → Nat) (c w : Nat) : ∀ R : List Nat, w ∈ filt key c R → w ∈ R ∧ key w = c
  | [], h => nomatch h
  | u :: R, h => by
    revert h
    show w ∈ (match Nat.beq (key u) c with | true => u :: filt key c R | false => filt key c R) → _
    match hb : Nat.beq (key u) c with
    | true =>
      intro h
      match h with
      | List.Mem.head _ => exact ⟨List.Mem.head _, LibMod.beq_true hb⟩
      | List.Mem.tail _ h' =>
        have r := mem_filt key c w R h'
        exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      intro h
      have r := mem_filt key c w R h
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem asc_filt (key : Nat → Nat) (c : Nat) : ∀ R : List Nat, Asc R → Asc (filt key c R)
  | [], _ => trivial
  | u :: R, h => by
    show Asc (match Nat.beq (key u) c with | true => u :: filt key c R | false => filt key c R)
    match Nat.beq (key u) c with
    | true => exact ⟨fun w hw => h.1 w (mem_filt key c w R hw).1, asc_filt key c R h.2⟩
    | false => exact asc_filt key c R h.2

/-- **Ramsey sequence.** -/
theorem ramsey_seq (col : Nat → Nat → Nat) (C : Nat) (hC : 0 < C) (hc : ∀ i j, col i j < C) :
    ∀ s (L : List Nat), Asc L → B C s ≤ L.length →
    ∃ seq : List (Nat × Nat), seq.length = s ∧ Good col seq ∧ ∀ q, q ∈ seq → q.1 ∈ L ∧ q.2 < C
  | 0, _, _, _ => ⟨[], rfl, trivial, fun _ h => nomatch h⟩
  | s + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | s + 1, v :: R, hA, h => by
    have hR : C * B C s ≤ R.length := Nat.le_of_succ_le_succ h
    obtain ⟨c, hcC, hcl⟩ := cls_ph (col v) C (B C s) hC R (fun w _ => hc v w) hR
    obtain ⟨seq, hlen, hG, hm⟩ := ramsey_seq col C hC hc s (filt (col v) c R) (asc_filt (col v) c R hA.2) hcl
    refine ⟨(v, c) :: seq, by rw [← hlen]; rfl, ⟨fun r hr => ?_, hG⟩, fun q hq => ?_⟩
    · have m := mem_filt (col v) c r.1 R (hm r hr).1
      exact ⟨m.2, hA.1 r.1 m.1⟩
    · match q, hq with
      | _, List.Mem.head _ => exact ⟨List.Mem.head _, hcC⟩
      | q, List.Mem.tail _ h' =>
        exact ⟨List.Mem.tail _ (mem_filt (col v) c q.1 R (hm q h').1).1, (hm q h').2⟩

end LibAccRamsey

#print axioms LibAccRamsey.cnt_split
#print axioms LibAccRamsey.cntS_one
#print axioms LibAccRamsey.sum_split
#print axioms LibAccRamsey.cntS_congr
#print axioms LibAccRamsey.cntS_zero
#print axioms LibAccRamsey.sum_filt
#print axioms LibAccRamsey.find_ge
#print axioms LibAccRamsey.sumS_le
#print axioms LibAccRamsey.cls_ph
#print axioms LibAccRamsey.mem_filt
#print axioms LibAccRamsey.asc_filt
#print axioms LibAccRamsey.ramsey_seq
