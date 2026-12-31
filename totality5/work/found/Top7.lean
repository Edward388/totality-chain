/-
  T193 (topological), part 7. found/Top7 — the segments at the heights of
  two boxes P, Q that swap heights (P below Q at the start):
  * at P's height: the inputs of Q and the segments passing both heights;
    at Q's height: the outputs of P and the passing segments; after the
    swap symmetrically (the passing segments are the same);
  * the side of a passing segment with respect to P (or Q) is its side at
    the meeting time t*; the inputs of Q lie on the side of Q's position,
    the outputs of P on the side of P's position.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top6

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

def InN (G : Drw F S) (n : Nat) (e : Nat × Nat) : Prop := Seg G e ∧ hiN G e = n
def OutN (G : Drw F S) (n : Nat) (e : Nat × Nat) : Prop := Seg G e ∧ e.1 = n

/-- segments passing both heights -/
def Pass (G0 : Drw F S) (P Q : Nat) (e : Nat × Nat) : Prop :=
  Seg G0 e ∧ e.1 ≠ P ∧ e.1 ≠ Q ∧ hiN G0 e ≠ P ∧ hiN G0 e ≠ Q ∧ F.lt (G0.py e.1) (G0.py P) ∧ F.lt (G0.py Q) (G0.py (hiN G0 e))

section T

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q)
include sw

theorem g0P {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) : G0.py P ≠ G0.py k := by
  have := sw.gP F.R.zero in0 k hk h1 h2; rw [pyF0 sw.fam, pyF0 sw.fam] at this; exact this

theorem g0Q {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) : G0.py Q ≠ G0.py k := by
  have := sw.gQ F.R.zero in0 k hk h1 h2; rw [pyF0 sw.fam, pyF0 sw.fam] at this; exact this

theorem hi_lt (e : Nat × Nat) (he : Seg G0 e) : hiN G0 e < G0.nn := by
  have := (sw.fam.valid F.R.zero in0).tgtOk e ((segF sw.fam _ e).2 he)
  rw [sw.fam.nn, sw.fam.tgt] at this; exact this.1

theorem prog0 (e : Nat × Nat) (he : Seg G0 e) : F.lt (G0.py e.1) (G0.py (hiN G0 e)) := by
  have := (sw.fam.valid F.R.zero in0).prog e ((segF sw.fam _ e).2 he)
  unfold hiN at this ⊢; rw [sw.fam.tgt, pyF0 sw.fam, pyF0 sw.fam] at this; exact this

/-- the segments at P's height at the start -/
theorem atP0 (e : Nat × Nat) : (Seg G0 e ∧ Open G0 e (G0.py P)) ↔ (InN G0 Q e ∨ Pass G0 P Q e) := by
  refine ⟨fun ⟨hs, ho⟩ => ?_, fun h => ?_⟩
  · have hhi := hi_lt sw e hs
    match Nat.decEq (hiN G0 e) Q with
    | isTrue hq => exact .inl ⟨hs, hq⟩
    | isFalse hq =>
      have hp : hiN G0 e ≠ P := fun h' => F.irr _ (by have := ho.2; rw [h'] at this; exact this)
      have lp : e.1 ≠ P := fun h' => F.irr _ (by have := ho.1; rw [h'] at this; exact this)
      have lq : e.1 ≠ Q := fun h' => F.irr _ (by have := ho.1; rw [h'] at this; exact F.trans _ _ _ this sw.lo0)
      refine .inr ⟨hs, lp, lq, hp, hq, ho.1, ?_⟩
      match F.tri (G0.py Q) (G0.py (hiN G0 e)) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd h' (g0Q sw hhi hp hq)
      | .inr (.inr h') => exact (gap0 sw hhi hp hq ho.2 h').elim
  · match h with
    | .inl ⟨hs, hq⟩ =>
      have pr := prog0 sw e hs
      have lQ : e.1 ≠ Q := fun h' => F.irr _ (by rw [hq, h'] at pr; exact pr)
      have lP : e.1 ≠ P := fun h' => (no_PQ sw hs).1 ⟨h', hq⟩
      refine ⟨hs, ?_, by rw [hq]; exact sw.lo0⟩
      match F.tri (G0.py e.1) (G0.py P) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd h'.symm (g0P sw hs.1 lP lQ)
      | .inr (.inr h') => exact (gap0 sw hs.1 lP lQ h' (by rw [hq] at pr; exact pr)).elim
    | .inr ⟨hs, _, _, _, _, a, b⟩ => exact ⟨hs, a, F.trans _ _ _ sw.lo0 b⟩

/-- the segments at Q's height at the start -/
theorem atQ0 (e : Nat × Nat) : (Seg G0 e ∧ Open G0 e (G0.py Q)) ↔ (OutN G0 P e ∨ Pass G0 P Q e) := by
  refine ⟨fun ⟨hs, ho⟩ => ?_, fun h => ?_⟩
  · have hhi := hi_lt sw e hs
    match Nat.decEq e.1 P with
    | isTrue hp => exact .inl ⟨hs, hp⟩
    | isFalse hp =>
      have hq' : hiN G0 e ≠ Q := fun h' => F.irr _ (by have := ho.2; rw [h'] at this; exact this)
      have hp' : hiN G0 e ≠ P := fun h' => F.irr _ (by have := ho.2; rw [h'] at this; exact F.trans _ _ _ this sw.lo0)
      have lq : e.1 ≠ Q := fun h' => F.irr _ (by have := ho.1; rw [h'] at this; exact this)
      refine .inr ⟨hs, hp, lq, hp', hq', ?_, ho.2⟩
      match F.tri (G0.py e.1) (G0.py P) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd h'.symm (g0P sw hs.1 hp lq)
      | .inr (.inr h') => exact (gap0 sw hs.1 hp lq h' ho.1).elim
  · match h with
    | .inl ⟨hs, hp⟩ =>
      have pr := prog0 sw e hs
      have hhi := hi_lt sw e hs
      have hP' : hiN G0 e ≠ P := fun h' => F.irr _ (by rw [hp, h'] at pr; exact pr)
      have hQ' : hiN G0 e ≠ Q := fun h' => (no_PQ sw hs).1 ⟨hp, h'⟩
      refine ⟨hs, by rw [hp]; exact sw.lo0, ?_⟩
      match F.tri (G0.py Q) (G0.py (hiN G0 e)) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd h' (g0Q sw hhi hP' hQ')
      | .inr (.inr h') => exact (gap0 sw hhi hP' hQ' (by rw [hp] at pr; exact pr) h').elim
    | .inr ⟨hs, _, _, _, _, a, b⟩ => exact ⟨hs, F.trans _ _ _ a sw.lo0, b⟩

theorem hi_lt1 (e : Nat × Nat) (he : Seg G0 e) : hiN G1 e < G0.nn := by
  unfold hiN; rw [sw.fam.tgt1]; exact hi_lt sw e he

theorem prog1 (e : Nat × Nat) (he : Seg G0 e) : F.lt (G1.py e.1) (G1.py (hiN G1 e)) := by
  have := (sw.fam.valid F.R.one in1).prog e ((segF sw.fam _ e).2 he)
  unfold hiN at this ⊢; rw [sw.fam.tgt, pyF1 sw.fam, pyF1 sw.fam] at this; rw [sw.fam.tgt1]; exact this

theorem g1P {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) : G1.py P ≠ G1.py k := by
  have := sw.gP F.R.one in1 k hk h1 h2; rw [pyF1 sw.fam, pyF1 sw.fam] at this; exact this

theorem g1Q {k : Nat} (hk : k < G0.nn) (h1 : k ≠ P) (h2 : k ≠ Q) : G1.py Q ≠ G1.py k := by
  have := sw.gQ F.R.one in1 k hk h1 h2; rw [pyF1 sw.fam, pyF1 sw.fam] at this; exact this

theorem hiN1 (e : Nat × Nat) : hiN G1 e = hiN G0 e := by unfold hiN; rw [sw.fam.tgt1]

theorem seg1' (e : Nat × Nat) : Seg G1 e ↔ Seg G0 e := seg1 sw.fam e

/-- passing segments stay below P and above Q at the end -/
theorem pass1 {e : Nat × Nat} (hp : Pass G0 P Q e) : F.lt (G1.py e.1) (G1.py Q) ∧ F.lt (G1.py P) (G1.py (hiN G1 e)) := by
  match hp with
  | ⟨hs, lP, lQ, hP', hQ', a, b⟩ =>
  have hh := hi_lt sw e hs
  refine ⟨?_, ?_⟩
  · have := (keepQ sw hs.1 lP lQ).1 (F.trans _ _ _ a sw.lo0) F.R.one in1
    rw [pyF1 sw.fam, pyF1 sw.fam] at this; exact this
  · have := (keepP sw hh hP' hQ').2 (F.trans _ _ _ sw.lo0 b) F.R.one in1
    rw [pyF1 sw.fam, pyF1 sw.fam, ← hiN1 sw] at this; exact this

/-- the segments at Q's height at the end -/
theorem atQ1 (e : Nat × Nat) : (Seg G1 e ∧ Open G1 e (G1.py Q)) ↔ (InN G1 P e ∨ Pass G0 P Q e) := by
  refine ⟨fun ⟨hs1, ho⟩ => ?_, fun h => ?_⟩
  · have hs := (seg1' sw e).1 hs1
    have hhi := hi_lt1 sw e hs
    match Nat.decEq (hiN G1 e) P with
    | isTrue hp => exact .inl ⟨hs1, hp⟩
    | isFalse hp =>
      have hq : hiN G1 e ≠ Q := fun h' => F.irr _ (by have := ho.2; rw [h'] at this; exact this)
      have lQ : e.1 ≠ Q := fun h' => F.irr _ (by have := ho.1; rw [h'] at this; exact this)
      have lP : e.1 ≠ P := fun h' => F.irr _ (by have := ho.1; rw [h'] at this; exact F.trans _ _ _ this sw.hi1)
      have hiP : F.lt (G1.py P) (G1.py (hiN G1 e)) := by
        match F.tri (G1.py P) (G1.py (hiN G1 e)) with
        | .inl h' => exact h'
        | .inr (.inl h') => exact absurd h' (g1P sw hhi hp hq)
        | .inr (.inr h') => exact (gap1 sw hhi hp hq ho.2 h').elim
      rw [hiN1 sw] at hp hq hiP
      refine .inr ⟨hs, lP, lQ, hp, hq, (keepP1 sw hs.1 lP lQ).1 (F.trans _ _ _ ho.1 sw.hi1), ?_⟩
      exact (keepQ1 sw (hi_lt sw e hs) hp hq).2 (F.trans _ _ _ sw.hi1 hiP)
  · match h with
    | .inl ⟨hs1, hp⟩ =>
      have hs := (seg1' sw e).1 hs1
      have pr := prog1 sw e hs
      have lP : e.1 ≠ P := fun h' => F.irr _ (by rw [hp, h'] at pr; exact pr)
      have lQ : e.1 ≠ Q := fun h' => (no_PQ sw hs).2 ⟨h', by rw [← hiN1 sw]; exact hp⟩
      refine ⟨hs1, ?_, by rw [hp]; exact sw.hi1⟩
      match F.tri (G1.py e.1) (G1.py Q) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd h'.symm (g1Q sw hs.1 lP lQ)
      | .inr (.inr h') => exact (gap1 sw hs.1 lP lQ h' (by rw [hp] at pr; exact pr)).elim
    | .inr hp => exact ⟨(seg1' sw e).2 hp.1, (pass1 sw hp).1, F.trans _ _ _ sw.hi1 (pass1 sw hp).2⟩

/-- the segments at P's height at the end -/
theorem atP1 (e : Nat × Nat) : (Seg G1 e ∧ Open G1 e (G1.py P)) ↔ (OutN G1 Q e ∨ Pass G0 P Q e) := by
  refine ⟨fun ⟨hs1, ho⟩ => ?_, fun h => ?_⟩
  · have hs := (seg1' sw e).1 hs1
    have hhi := hi_lt1 sw e hs
    match Nat.decEq e.1 Q with
    | isTrue hq => exact .inl ⟨hs1, hq⟩
    | isFalse hq =>
      have hP' : hiN G1 e ≠ P := fun h' => F.irr _ (by have := ho.2; rw [h'] at this; exact this)
      have hQ' : hiN G1 e ≠ Q := fun h' => F.irr _ (by have := ho.2; rw [h'] at this; exact F.trans _ _ _ this sw.hi1)
      have lP : e.1 ≠ P := fun h' => F.irr _ (by have := ho.1; rw [h'] at this; exact this)
      have loQ : F.lt (G1.py e.1) (G1.py Q) := by
        match F.tri (G1.py e.1) (G1.py Q) with
        | .inl h' => exact h'
        | .inr (.inl h') => exact absurd h'.symm (g1Q sw hs.1 lP hq)
        | .inr (.inr h') => exact (gap1 sw hs.1 lP hq h' ho.1).elim
      rw [hiN1 sw] at hP' hQ'
      have ho2 := ho.2; rw [hiN1 sw] at ho2
      exact .inr ⟨hs, lP, hq, hP', hQ', (keepP1 sw hs.1 lP hq).1 (F.trans _ _ _ loQ sw.hi1),
        (keepQ1 sw (hi_lt sw e hs) hP' hQ').2 (F.trans _ _ _ sw.hi1 ho2)⟩
  · match h with
    | .inl ⟨hs1, hq⟩ =>
      have hs := (seg1' sw e).1 hs1
      have pr := prog1 sw e hs
      have hhi := hi_lt1 sw e hs
      have hQ' : hiN G1 e ≠ Q := fun h' => F.irr _ (by rw [hq, h'] at pr; exact pr)
      have hP' : hiN G1 e ≠ P := fun h' => (no_PQ sw hs).2 ⟨hq, by rw [← hiN1 sw]; exact h'⟩
      refine ⟨hs1, by rw [hq]; exact sw.hi1, ?_⟩
      match F.tri (G1.py P) (G1.py (hiN G1 e)) with
      | .inl h' => exact h'
      | .inr (.inl h') => exact absurd h' (g1P sw hhi hP' hQ')
      | .inr (.inr h') => exact (gap1 sw hhi hP' hQ' (by rw [hq] at pr; exact pr) h').elim
    | .inr hp => exact ⟨(seg1' sw e).2 hp.1, F.trans _ _ _ (pass1 sw hp).1 sw.hi1, (pass1 sw hp).2⟩

end T

end TP

end Found

#print axioms Found.TP.atP0
#print axioms Found.TP.atQ0
#print axioms Found.TP.atQ1
#print axioms Found.TP.atP1
#print axioms Found.TP.g0P
#print axioms Found.TP.g0Q
#print axioms Found.TP.hi_lt
#print axioms Found.TP.prog0
#print axioms Found.TP.hi_lt1
#print axioms Found.TP.prog1
#print axioms Found.TP.g1P
#print axioms Found.TP.g1Q
#print axioms Found.TP.hiN1
#print axioms Found.TP.seg1'
#print axioms Found.TP.pass1
