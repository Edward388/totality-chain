/-
  T193 (topological), part 10. found/Top10 — the layers of the swapping
  boxes P (below, its bar left of Q's bar at the meeting time) and Q, before and after:
  the passing segments split by their position at the meeting time into
  X (left of P), M (between), Y (right of Q); then
    before: P sees X | M, inputs of Q, Y;   Q sees X, outputs of P, M | Y;
    after:  Q sees X, inputs of P, M | Y;   P sees X | M, outputs of Q, Y.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top9

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- the x of a segment at the meeting -/
def vst (G0 G1 : Drw F S) (P : Nat) (ts : F.K) (e : Nat × Nat) : F.K := lin F (X G0 e (G0.py P)) (X G1 e (G1.py P)) ts

/-- the classes of passing segments by their position at the meeting -/
def CX (G0 G1 : Drw F S) (P Q : Nat) (ts : F.K) (e : Nat × Nat) : Prop :=
  Pass G0 P Q e ∧ F.lt (vst G0 G1 P ts e) (G0.px P)
def CM (G0 G1 : Drw F S) (P Q : Nat) (ts : F.K) (e : Nat × Nat) : Prop :=
  Pass G0 P Q e ∧ F.lt (xr G0 P) (vst G0 G1 P ts e) ∧ F.lt (vst G0 G1 P ts e) (G0.px Q)
def CY (G0 G1 : Drw F S) (P Q : Nat) (ts : F.K) (e : Nat × Nat) : Prop :=
  Pass G0 P Q e ∧ F.lt (xr G0 Q) (vst G0 G1 P ts e)

section W

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q) {ts : F.K}

include sw

theorem vst_Q (hmt : (Fm ts).py P = (Fm ts).py Q) {e : Nat × Nat} (he : Seg G0 e) : lin F (X G0 e (G0.py Q)) (X G1 e (G1.py Q)) ts = vst G0 G1 P ts e :=
  (meet_X sw e he hmt).symm

theorem sP0 (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) {e : Nat × Nat} (hp : Pass G0 P Q e) :
    (F.lt (X G0 e (G0.py P)) (G0.px P) ↔ F.lt (vst G0 G1 P ts e) (G0.px P)) ∧
    (F.lt (xr G0 P) (X G0 e (G0.py P)) ↔ F.lt (xr G0 P) (vst G0 G1 P ts e)) :=
  ⟨(same_side (pass_sides sw hp).1.1 ts (in_open t0 t1)).1, (same_side (pass_sides sw hp).1.2 ts (in_open t0 t1)).2⟩

theorem sQ0 (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q) {e : Nat × Nat} (hp : Pass G0 P Q e) :
    (F.lt (X G0 e (G0.py Q)) (G0.px Q) ↔ F.lt (vst G0 G1 P ts e) (G0.px Q)) ∧
    (F.lt (xr G0 Q) (X G0 e (G0.py Q)) ↔ F.lt (xr G0 Q) (vst G0 G1 P ts e)) := by
  have a := (same_side (pass_sides sw hp).2.1 ts (in_open t0 t1)).1
  have b := (same_side (pass_sides sw hp).2.2 ts (in_open t0 t1)).2
  rw [vst_Q sw hmt hp.1] at a b; exact ⟨a, b⟩

theorem sP1 (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) {e : Nat × Nat} (hp : Pass G0 P Q e) :
    (F.lt (X G1 e (G1.py P)) (G0.px P) ↔ F.lt (vst G0 G1 P ts e) (G0.px P)) ∧
    (F.lt (xr G0 P) (X G1 e (G1.py P)) ↔ F.lt (xr G0 P) (vst G0 G1 P ts e)) := by
  have a1 := (same_side (pass_sides sw hp).1.1 ts (in_open t0 t1)).1
  have b1 := (same_side (pass_sides sw hp).1.1 F.R.one in1).1
  have a2 := (same_side (pass_sides sw hp).1.2 ts (in_open t0 t1)).2
  have b2 := (same_side (pass_sides sw hp).1.2 F.R.one in1).2
  rw [lin1] at b1 b2
  exact ⟨b1.symm.trans a1, b2.symm.trans a2⟩

theorem sQ1 (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q) {e : Nat × Nat} (hp : Pass G0 P Q e) :
    (F.lt (X G1 e (G1.py Q)) (G0.px Q) ↔ F.lt (vst G0 G1 P ts e) (G0.px Q)) ∧
    (F.lt (xr G0 Q) (X G1 e (G1.py Q)) ↔ F.lt (xr G0 Q) (vst G0 G1 P ts e)) := by
  have a1 := (same_side (pass_sides sw hp).2.1 ts (in_open t0 t1)).1
  have b1 := (same_side (pass_sides sw hp).2.1 F.R.one in1).1
  have a2 := (same_side (pass_sides sw hp).2.2 ts (in_open t0 t1)).2
  have b2 := (same_side (pass_sides sw hp).2.2 F.R.one in1).2
  rw [lin1] at b1 b2
  rw [vst_Q sw hmt hp.1] at a1 a2
  exact ⟨b1.symm.trans a1, b2.symm.trans a2⟩

/-- passing segments are ordered alike at both heights, before and after -/
theorem pord (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q) {e e' : Nat × Nat} (hp : Pass G0 P Q e) (hp' : Pass G0 P Q e') (hne : e ≠ e') :
    (F.lt (X G0 e (G0.py P)) (X G0 e' (G0.py P)) ↔ F.lt (vst G0 G1 P ts e) (vst G0 G1 P ts e')) ∧
    (F.lt (X G0 e (G0.py Q)) (X G0 e' (G0.py Q)) ↔ F.lt (vst G0 G1 P ts e) (vst G0 G1 P ts e')) ∧
    (F.lt (X G1 e (G1.py P)) (X G1 e' (G1.py P)) ↔ F.lt (vst G0 G1 P ts e) (vst G0 G1 P ts e')) ∧
    (F.lt (X G1 e (G1.py Q)) (X G1 e' (G1.py Q)) ↔ F.lt (vst G0 G1 P ts e) (vst G0 G1 P ts e')) := by
  have o := pass_orders sw hp hp' hne
  have aP := same_order o.1 ts (in_open t0 t1)
  have bP := same_order o.1 F.R.one in1
  have aQ := same_order o.2 ts (in_open t0 t1)
  have bQ := same_order o.2 F.R.one in1
  rw [lin1, lin1] at bP bQ
  rw [vst_Q sw hmt hp.1, vst_Q sw hmt hp'.1] at aQ
  exact ⟨aP, aQ, bP.symm.trans aP, bQ.symm.trans aQ⟩

/-- at the meeting a passing segment is off both bars -/
theorem vst_out (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q) {e : Nat × Nat} (hp : Pass G0 P Q e) :
    (F.lt (vst G0 G1 P ts e) (G0.px P) ∨ F.lt (xr G0 P) (vst G0 G1 P ts e)) ∧
    (F.lt (vst G0 G1 P ts e) (G0.px Q) ∨ F.lt (xr G0 Q) (vst G0 G1 P ts e)) := by
  have ht := in_open t0 t1
  refine ⟨nodesF sw ht hp.1 sw.hP (pass_open sw hp ts ht).1, ?_⟩
  have := nodesF sw ht hp.1 sw.hQ (pass_open sw hp ts ht).2
  rw [vst_Q sw hmt hp.1] at this; exact this

omit sw in
theorem lt_le_lt {a b c d : F.K} (h1 : F.lt a b) (h2 : le F b c) (h3 : F.lt c d) : F.lt a d :=
  F.trans _ _ _ (lt_of_lt_of_le F h1 h2) h3

/-! ## the eight sides -/

section A

variable (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q) (hA : F.lt (xr G0 P) (G0.px Q))
include t0 t1 hmt hA

theorem L0P (e : Nat × Nat) : Lft G0 P e ↔ CX G0 G1 P Q ts e :=
  ⟨fun ⟨hs, ho, hl⟩ => ((atP0 sw e).1 ⟨hs, ho⟩).elim
      (fun hq => by
        have h := (inQ_side sw t0 t1 hmt hq).1.1 hl
        have vin := xt_in0 sw.fam hq.1; rw [hq.2] at vin
        exact absurd (lt_of_le_of_lt F vin.1 h) (lt_asymm F (lt_of_le_of_lt F (pxleP sw) hA)))
      (fun hp => ⟨hp, (sP0 sw t0 t1 hp).1.1 hl⟩),
   fun ⟨hp, hv⟩ => ⟨hp.1, ((atP0 sw e).2 (.inr hp)).2, (sP0 sw t0 t1 hp).1.2 hv⟩⟩

theorem R0P (e : Nat × Nat) : Rgt G0 P e ↔ (CM G0 G1 P Q ts e ∨ InN G0 Q e ∨ CY G0 G1 P Q ts e) :=
  ⟨fun ⟨hs, ho, hl⟩ => ((atP0 sw e).1 ⟨hs, ho⟩).elim (fun hq => .inr (.inl hq))
      (fun hp =>
        have hv := (sP0 sw t0 t1 hp).2.1 hl
        match F.tri (vst G0 G1 P ts e) (G0.px Q) with
        | .inl h => .inl ⟨hp, hv, h⟩
        | .inr h => ((vst_out sw t0 t1 hmt hp).2).elim (fun h' => (h.elim (fun e' => lt_ne F h' e')
              (fun h'' => lt_asymm F h' h'')).elim) (fun h' => .inr (.inr ⟨hp, h'⟩))),
   fun h => match h with
    | .inl ⟨hp, hv, _⟩ => ⟨hp.1, ((atP0 sw e).2 (.inr hp)).2, (sP0 sw t0 t1 hp).2.2 hv⟩
    | .inr (.inl hq) => ⟨hq.1, ((atP0 sw e).2 (.inl hq)).2, (inQ_side sw t0 t1 hmt hq).2.2 (by
        have vin := xt_in0 sw.fam hq.1; rw [hq.2] at vin
        exact lt_of_lt_of_le F hA vin.1)⟩
    | .inr (.inr ⟨hp, hv⟩) => ⟨hp.1, ((atP0 sw e).2 (.inr hp)).2, (sP0 sw t0 t1 hp).2.2 (lt_le_lt hA (pxleQ sw) hv)⟩⟩

theorem L0Q (e : Nat × Nat) : Lft G0 Q e ↔ (CX G0 G1 P Q ts e ∨ OutN G0 P e ∨ CM G0 G1 P Q ts e) :=
  ⟨fun ⟨hs, ho, hl⟩ => ((atQ0 sw e).1 ⟨hs, ho⟩).elim (fun ho' => .inr (.inl ho'))
      (fun hp =>
        have hv := (sQ0 sw t0 t1 hmt hp).1.1 hl
        match F.tri (vst G0 G1 P ts e) (G0.px P) with
        | .inl h => .inl ⟨hp, h⟩
        | .inr h => ((vst_out sw t0 t1 hmt hp).1).elim (fun h' => (h.elim (fun e' => lt_ne F h' e')
              (fun h'' => lt_asymm F h' h'')).elim) (fun h' => .inr (.inr ⟨hp, h', hv⟩))),
   fun h => match h with
    | .inl ⟨hp, hv⟩ => ⟨hp.1, ((atQ0 sw e).2 (.inr hp)).2, (sQ0 sw t0 t1 hmt hp).1.2 (lt_le_lt hv (pxleP sw) hA)⟩
    | .inr (.inl ho) => ⟨ho.1, ((atQ0 sw e).2 (.inl ho)).2, (outP_side sw t0 t1 hmt ho).1.2 (by
        have vin := xs_in0 sw.fam ho.1; rw [ho.2] at vin
        exact lt_of_le_of_lt F vin.2 hA)⟩
    | .inr (.inr ⟨hp, _, hv⟩) => ⟨hp.1, ((atQ0 sw e).2 (.inr hp)).2, (sQ0 sw t0 t1 hmt hp).1.2 hv⟩⟩

theorem R0Q (e : Nat × Nat) : Rgt G0 Q e ↔ CY G0 G1 P Q ts e :=
  ⟨fun ⟨hs, ho, hl⟩ => ((atQ0 sw e).1 ⟨hs, ho⟩).elim
      (fun ho' => by
        have h := (outP_side sw t0 t1 hmt ho').2.1 hl
        have vin := xs_in0 sw.fam ho'.1; rw [ho'.2] at vin
        exact absurd (lt_of_lt_of_le F h vin.2) (lt_asymm F (lt_of_lt_of_le F hA (pxleQ sw))))
      (fun hp => ⟨hp, (sQ0 sw t0 t1 hmt hp).2.1 hl⟩),
   fun ⟨hp, hv⟩ => ⟨hp.1, ((atQ0 sw e).2 (.inr hp)).2, (sQ0 sw t0 t1 hmt hp).2.2 hv⟩⟩

theorem L1Q (e : Nat × Nat) : Lft G1 Q e ↔ (CX G0 G1 P Q ts e ∨ InN G1 P e ∨ CM G0 G1 P Q ts e) :=
  ⟨fun ⟨hs, ho, hl⟩ => ((atQ1 sw e).1 ⟨hs, ho⟩).elim (fun hi => .inr (.inl hi))
      (fun hp =>
        have hl' : F.lt (X G1 e (G1.py Q)) (G0.px Q) := by rw [sw.fam.px1] at hl; exact hl
        have hv := (sQ1 sw t0 t1 hmt hp).1.1 hl'
        match F.tri (vst G0 G1 P ts e) (G0.px P) with
        | .inl h => .inl ⟨hp, h⟩
        | .inr h => ((vst_out sw t0 t1 hmt hp).1).elim (fun h' => (h.elim (fun e' => lt_ne F h' e')
              (fun h'' => lt_asymm F h' h'')).elim) (fun h' => .inr (.inr ⟨hp, h', hv⟩))),
   fun h => by
    rw [Lft, sw.fam.px1]
    exact match h with
    | .inl ⟨hp, hv⟩ => ⟨(seg1' sw e).2 hp.1, ((atQ1 sw e).2 (.inr hp)).2, (sQ1 sw t0 t1 hmt hp).1.2 (lt_le_lt hv (pxleP sw) hA)⟩
    | .inr (.inl hi) => ⟨hi.1, ((atQ1 sw e).2 (.inl hi)).2, (inP_side1 sw t0 t1 hmt hi).1.2 (by
        have hs := (seg1' sw e).1 hi.1
        have vin := xt_in0 sw.fam hs; rw [← hiN1 sw, hi.2] at vin
        exact lt_of_le_of_lt F vin.2 hA)⟩
    | .inr (.inr ⟨hp, _, hv⟩) => ⟨(seg1' sw e).2 hp.1, ((atQ1 sw e).2 (.inr hp)).2, (sQ1 sw t0 t1 hmt hp).1.2 hv⟩⟩

theorem R1Q (e : Nat × Nat) : Rgt G1 Q e ↔ CY G0 G1 P Q ts e :=
  ⟨fun ⟨hs, ho, hl⟩ =>
    have hl' : F.lt (xr G0 Q) (X G1 e (G1.py Q)) := by rw [xr1F sw.fam] at hl; exact hl
    ((atQ1 sw e).1 ⟨hs, ho⟩).elim
      (fun hi => by
        have h := (inP_side1 sw t0 t1 hmt hi).2.1 hl'
        have hs0 := (seg1' sw e).1 hi.1
        have vin := xt_in0 sw.fam hs0; rw [← hiN1 sw, hi.2] at vin
        exact absurd (lt_of_lt_of_le F h vin.2) (lt_asymm F (lt_of_lt_of_le F hA (pxleQ sw))))
      (fun hp => ⟨hp, (sQ1 sw t0 t1 hmt hp).2.1 hl'⟩),
   fun ⟨hp, hv⟩ => by
    rw [Rgt, xr1F sw.fam]
    exact ⟨(seg1' sw e).2 hp.1, ((atQ1 sw e).2 (.inr hp)).2, (sQ1 sw t0 t1 hmt hp).2.2 hv⟩⟩

theorem L1P (e : Nat × Nat) : Lft G1 P e ↔ CX G0 G1 P Q ts e :=
  ⟨fun ⟨hs, ho, hl⟩ =>
    have hl' : F.lt (X G1 e (G1.py P)) (G0.px P) := by rw [sw.fam.px1] at hl; exact hl
    ((atP1 sw e).1 ⟨hs, ho⟩).elim
      (fun ho' => by
        have h := (outQ_side1 sw t0 t1 hmt ho').1.1 hl'
        have vin := xs_in0 sw.fam ((seg1' sw e).1 ho'.1); rw [ho'.2] at vin
        exact absurd (lt_of_le_of_lt F vin.1 h) (lt_asymm F (lt_of_le_of_lt F (pxleP sw) hA)))
      (fun hp => ⟨hp, (sP1 sw t0 t1 hp).1.1 hl'⟩),
   fun ⟨hp, hv⟩ => by
    rw [Lft, sw.fam.px1]
    exact ⟨(seg1' sw e).2 hp.1, ((atP1 sw e).2 (.inr hp)).2, (sP1 sw t0 t1 hp).1.2 hv⟩⟩

theorem R1P (e : Nat × Nat) : Rgt G1 P e ↔ (CM G0 G1 P Q ts e ∨ OutN G1 Q e ∨ CY G0 G1 P Q ts e) :=
  ⟨fun ⟨hs, ho, hl⟩ =>
    have hl' : F.lt (xr G0 P) (X G1 e (G1.py P)) := by rw [xr1F sw.fam] at hl; exact hl
    ((atP1 sw e).1 ⟨hs, ho⟩).elim (fun ho' => .inr (.inl ho'))
      (fun hp =>
        have hv := (sP1 sw t0 t1 hp).2.1 hl'
        match F.tri (vst G0 G1 P ts e) (G0.px Q) with
        | .inl h => .inl ⟨hp, hv, h⟩
        | .inr h => ((vst_out sw t0 t1 hmt hp).2).elim (fun h' => (h.elim (fun e' => lt_ne F h' e')
              (fun h'' => lt_asymm F h' h'')).elim) (fun h' => .inr (.inr ⟨hp, h'⟩))),
   fun h => by
    rw [Rgt, xr1F sw.fam]
    exact match h with
    | .inl ⟨hp, hv, _⟩ => ⟨(seg1' sw e).2 hp.1, ((atP1 sw e).2 (.inr hp)).2, (sP1 sw t0 t1 hp).2.2 hv⟩
    | .inr (.inl ho) => ⟨ho.1, ((atP1 sw e).2 (.inl ho)).2, (outQ_side1 sw t0 t1 hmt ho).2.2 (by
        have vin := xs_in0 sw.fam ((seg1' sw e).1 ho.1); rw [ho.2] at vin
        exact lt_of_lt_of_le F hA vin.1)⟩
    | .inr (.inr ⟨hp, hv⟩) => ⟨(seg1' sw e).2 hp.1, ((atP1 sw e).2 (.inr hp)).2, (sP1 sw t0 t1 hp).2.2 (lt_le_lt hA (pxleQ sw) hv)⟩⟩

end A

end W

end TP

end Found

#print axioms Found.TP.pord
#print axioms Found.TP.vst_out
#print axioms Found.TP.L0P
#print axioms Found.TP.R0P
#print axioms Found.TP.L0Q
#print axioms Found.TP.R0Q
#print axioms Found.TP.L1Q
#print axioms Found.TP.R1Q
#print axioms Found.TP.L1P
#print axioms Found.TP.R1P
#print axioms Found.TP.vst_Q
#print axioms Found.TP.sP0
#print axioms Found.TP.sQ0
#print axioms Found.TP.sP1
#print axioms Found.TP.sQ1
#print axioms Found.TP.lt_le_lt
