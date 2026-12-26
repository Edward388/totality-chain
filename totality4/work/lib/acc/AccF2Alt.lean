/-
  lib/acc/AccF2Alt.lean — T46 shared library, P vs NP cell 5' (round 1303, Fredholm alternative over F2).
  f2_alt: for vectors a p (p < S) in F2^K (coordinate functions Nat → Bool) and a target b, either some 0/1
  combination x has sum b on all K coordinates, or some c has c.a p = 0 for every p and c.b = 1. Constructive
  (Gaussian elimination by induction on K, finite search for a pivot); no excluded middle, no axioms.
  Used for the odd zero-sum blocks of the unit route: either a window has an odd block with zero mod-2 weight
  at every large gate, or a mod-2 combination of the large gates reads every window position with odd weight.
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccF2Alt

def bx (a b : Bool) : Bool := cond a (!b) b

/-- XOR of f 0, ..., f (n-1). -/
def xs (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => bx (xs f n) (f n)

def combo (x : Nat → Bool) (a : Nat → Nat → Bool) (S : Nat) (i : Nat) : Bool := xs (fun p => x p && a p i) S
def dot (c v : Nat → Bool) (K : Nat) : Bool := xs (fun i => c i && v i) K

theorem bx_comm (a b : Bool) : bx a b = bx b a := by cases a <;> cases b <;> rfl
theorem bx_assoc (a b c : Bool) : bx (bx a b) c = bx a (bx b c) := by cases a <;> cases b <;> cases c <;> rfl
theorem bx_self (a b : Bool) : bx (bx a b) b = a := by cases a <;> cases b <;> rfl
theorem bx_false (a : Bool) : bx a false = a := by cases a <;> rfl
theorem and_bx (a b c : Bool) : (a && bx b c) = bx (a && b) (a && c) := by cases a <;> cases b <;> cases c <;> rfl
theorem bx_and (a b c : Bool) : (bx a b && c) = bx (a && c) (b && c) := by cases a <;> cases b <;> cases c <;> rfl
theorem and_assoc' (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by cases a <;> cases b <;> cases c <;> rfl
theorem and_comm' (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl
theorem bx4 (a b c d : Bool) : bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xs_bx (f g : Nat → Bool) : ∀ n : Nat, xs (fun p => bx (f p) (g p)) n = bx (xs f n) (xs g n)
  | 0 => rfl
  | n + 1 => by
    show bx (xs (fun p => bx (f p) (g p)) n) (bx (f n) (g n)) = bx (bx (xs f n) (f n)) (bx (xs g n) (g n))
    rw [xs_bx f g n, bx4]

theorem xs_and (f : Nat → Bool) (c : Bool) : ∀ n : Nat, xs (fun p => f p && c) n = (xs f n && c)
  | 0 => by cases c <;> rfl
  | n + 1 => by
    show bx (xs (fun p => f p && c) n) (f n && c) = (bx (xs f n) (f n) && c)
    rw [xs_and f c n, bx_and]

theorem xs_congr (f g : Nat → Bool) : ∀ n : Nat, (∀ p, p < n → f p = g p) → xs f n = xs g n
  | 0, _ => rfl
  | n + 1, h => by
    show bx (xs f n) (f n) = bx (xs g n) (g n)
    rw [xs_congr f g n (fun p hp => h p (Nat.lt_succ_of_lt hp)), h n (Nat.lt_succ_self n)]

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

/-- Indicator of p0. -/
def ind (p0 : Nat) (p : Nat) : Bool := Nat.beq p p0

theorem xs_ind (p0 : Nat) (f : Nat → Bool) : ∀ n : Nat, p0 < n → xs (fun p => ind p0 p && f p) n = f p0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    show bx (xs (fun p => ind p0 p && f p) n) (ind p0 n && f n) = f p0
    cases Nat.lt_or_ge p0 n with
    | inl q =>
      rw [xs_ind p0 f n q]
      have : ind p0 n = false := by
        unfold ind; cases e : Nat.beq n p0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e ▸ q) (Nat.lt_irrefl _)
      rw [this]; exact bx_false _
    | inr q =>
      have e : p0 = n := Nat.le_antisymm (Nat.le_of_lt_succ h) q
      have z : xs (fun p => ind p0 p && f p) n = false := by
        rw [xs_congr _ (fun _ => false) n (fun p hp => by
          show (ind p0 p && f p) = false
          have : ind p0 p = false := by
            unfold ind; cases e2 : Nat.beq p p0
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true e2 ▸ (e ▸ hp)) (Nat.lt_irrefl _)
          rw [this]; rfl)]
        exact zero n
      rw [z, e]; show bx false (ind n n && f n) = f n; unfold ind; rw [beq_self]; cases f n <;> rfl
where
  zero : ∀ n : Nat, xs (fun _ => false) n = false
    | 0 => rfl
    | n + 1 => by show bx (xs (fun _ => false) n) false = false; rw [zero n]; rfl

theorem pivot (a : Nat → Nat → Bool) (K : Nat) : ∀ S : Nat, (∀ p, p < S → a p K = false) ∨ (∃ p0, p0 < S ∧ a p0 K = true)
  | 0 => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | S + 1 => by
    cases e : a S K
    · cases pivot a K S with
      | inl h => exact Or.inl (fun p hp => by
          cases Nat.lt_or_ge p S with
          | inl q => exact h p q
          | inr q => rw [Nat.le_antisymm (Nat.le_of_lt_succ hp) q]; exact e)
      | inr h => obtain ⟨p0, h1, h2⟩ := h; exact Or.inr ⟨p0, Nat.lt_succ_of_lt h1, h2⟩
    · exact Or.inr ⟨S, Nat.lt_succ_self S, e⟩

theorem dzero (K : Nat) (v : Nat → Bool) : dot (ind K) v K = false := by
  unfold dot
  rw [xs_congr _ (fun _ => false) K (fun i hi => by
    show (ind K i && v i) = false
    have : ind K i = false := by
      unfold ind; cases e : Nat.beq i K
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl _)
    rw [this]; rfl)]
  exact xs_ind.zero K
theorem dcongr (K : Nat) (c v : Nat → Bool) : dot (fun i => cond (Nat.beq i K) false (c i)) v K = dot c v K := by
  unfold dot
  exact xs_congr _ _ K (fun i hi => by
    have : Nat.beq i K = false := by
      cases e : Nat.beq i K
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl _)
    show (cond (Nat.beq i K) false (c i) && v i) = (c i && v i)
    rw [this]; rfl)
theorem dcongr2 (K : Nat) (c : Nat → Bool) (s : Bool) (v : Nat → Bool) : dot (fun i => cond (Nat.beq i K) s (c i)) v K = dot c v K := by
  unfold dot
  exact xs_congr _ _ K (fun i hi => by
    have : Nat.beq i K = false := by
      cases e : Nat.beq i K
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl _)
    show (cond (Nat.beq i K) s (c i) && v i) = (c i && v i)
    rw [this]; rfl)


/-- **f2_alt.** -/
theorem f2_alt : ∀ (K S : Nat) (a : Nat → Nat → Bool) (b : Nat → Bool),
    (∃ x : Nat → Bool, ∀ i, i < K → combo x a S i = b i) ∨
    (∃ c : Nat → Bool, (∀ p, p < S → dot c (a p) K = false) ∧ dot c b K = true)
  | 0, _, _, _ => Or.inl ⟨fun _ => false, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | K + 1, S, a, b => by
    cases pivot a K S with
    | inl hz =>
      have hcK : ∀ x, combo x a S K = false := fun x => by
        unfold combo
        rw [xs_congr _ (fun _ => false) S (fun p hp => by show (x p && a p K) = false; rw [hz p hp]; cases x p <;> rfl)]
        exact xs_ind.zero S
      cases f2_alt K S a b with
      | inl h =>
        obtain ⟨x, hx⟩ := h
        cases eb : b K
        · exact Or.inl ⟨x, fun i hi => by
            cases Nat.lt_or_ge i K with
            | inl q => exact hx i q
            | inr q => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) q, hcK x, eb]⟩
        · refine Or.inr ⟨ind K, fun p hp => ?_, ?_⟩
          · show bx (dot (ind K) (a p) K) (ind K K && a p K) = false
            rw [dzero K (a p), hz p hp]; cases ind K K <;> rfl
          · show bx (dot (ind K) b K) (ind K K && b K) = true
            rw [dzero K b, eb]; unfold ind; rw [beq_self]; rfl
      | inr h =>
        obtain ⟨c, hc1, hc2⟩ := h
        refine Or.inr ⟨fun i => cond (Nat.beq i K) false (c i), fun p hp => ?_, ?_⟩
        · show bx (dot _ (a p) K) (cond (Nat.beq K K) false (c K) && a p K) = false
          rw [dcongr K c (a p), beq_self, hc1 p hp]; rfl
        · show bx (dot _ b K) (cond (Nat.beq K K) false (c K) && b K) = true
          rw [dcongr K c b, beq_self, hc2]; rfl
    | inr hp =>
      obtain ⟨p0, hp0, hpk⟩ := hp
      let a' : Nat → Nat → Bool := fun p i => bx (a p i) (a p K && a p0 i)
      let b' : Nat → Bool := fun i => bx (b i) (b K && a p0 i)
      cases f2_alt K S a' b' with
      | inl h =>
        obtain ⟨x', hx⟩ := h
        let t := combo x' a S K
        let fl := bx (b K) t
        refine Or.inl ⟨fun p => bx (x' p) (ind p0 p && fl), fun i hi => ?_⟩
        have hlin : combo (fun p => bx (x' p) (ind p0 p && fl)) a S i = bx (combo x' a S i) (fl && a p0 i) := by
          unfold combo
          rw [xs_congr _ (fun p => bx (x' p && a p i) (ind p0 p && (fl && a p0 i))) S (fun p _ => by
            show (bx (x' p) (ind p0 p && fl) && a p i) = _
            rw [bx_and, and_assoc']
            cases e : ind p0 p
            · rfl
            · have : p = p0 := Nat.eq_of_beq_eq_true e
              rw [this])]
          rw [xs_bx, xs_ind p0 _ S hp0]
        have hlin2 : combo x' a' S i = bx (combo x' a S i) (t && a p0 i) := by
          unfold combo
          rw [xs_congr _ (fun p => bx (x' p && a p i) ((x' p && a p K) && a p0 i)) S (fun p _ => by
            show (x' p && bx (a p i) (a p K && a p0 i)) = _
            rw [and_bx, and_assoc'])]
          rw [xs_bx, xs_and]; rfl
        rw [hlin]
        cases Nat.lt_or_ge i K with
        | inl q =>
          have e := hx i q
          rw [hlin2] at e
          have e2 : combo x' a S i = bx (b' i) (t && a p0 i) := by rw [← e, bx_self]
          rw [e2]
          show bx (bx (bx (b i) (b K && a p0 i)) (t && a p0 i)) (bx (b K) t && a p0 i) = b i
          cases b i <;> cases b K <;> cases t <;> cases a p0 i <;> rfl
        | inr q =>
          rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) q, hpk]
          show bx t (bx (b K) t && true) = b K
          cases b K <;> cases t <;> rfl
      | inr h =>
        obtain ⟨c', hc1, hc2⟩ := h
        let s := dot c' (a p0) K
        have hlin : ∀ v : Nat → Bool, dot c' (fun i => bx (v i) (v K && a p0 i)) K = bx (dot c' v K) (v K && s) := fun v => by
          unfold dot
          rw [xs_congr _ (fun i => bx (c' i && v i) ((c' i && a p0 i) && v K)) K (fun i _ => by
            show (c' i && bx (v i) (v K && a p0 i)) = _
            rw [and_bx]; cases c' i <;> cases v K <;> cases a p0 i <;> rfl)]
          rw [xs_bx, xs_and, and_comm' _ (v K)]; rfl
        refine Or.inr ⟨fun i => cond (Nat.beq i K) s (c' i), fun p hpS => ?_, ?_⟩
        · show bx (dot _ (a p) K) (cond (Nat.beq K K) s (c' K) && a p K) = false
          rw [dcongr2 K c' s (a p), beq_self]
          have e := hc1 p hpS
          rw [hlin (a p)] at e
          show bx (dot c' (a p) K) (s && a p K) = false
          rw [and_comm' s]; exact e
        · show bx (dot _ b K) (cond (Nat.beq K K) s (c' K) && b K) = true
          rw [dcongr2 K c' s b, beq_self]
          have e := hc2
          rw [hlin b] at e
          show bx (dot c' b K) (s && b K) = true
          rw [and_comm' s]; exact e

end LibAccF2Alt

#print axioms LibAccF2Alt.bx_comm
#print axioms LibAccF2Alt.bx_assoc
#print axioms LibAccF2Alt.bx_self
#print axioms LibAccF2Alt.bx_false
#print axioms LibAccF2Alt.and_bx
#print axioms LibAccF2Alt.bx_and
#print axioms LibAccF2Alt.and_assoc'
#print axioms LibAccF2Alt.and_comm'
#print axioms LibAccF2Alt.bx4
#print axioms LibAccF2Alt.xs_bx
#print axioms LibAccF2Alt.xs_and
#print axioms LibAccF2Alt.xs_congr
#print axioms LibAccF2Alt.beq_self
#print axioms LibAccF2Alt.xs_ind
#print axioms LibAccF2Alt.pivot
#print axioms LibAccF2Alt.dzero
#print axioms LibAccF2Alt.dcongr
#print axioms LibAccF2Alt.dcongr2
#print axioms LibAccF2Alt.f2_alt
