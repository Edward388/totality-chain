/-
  T185 (Fagin: NP = ESO), part 20. found/Fg20 — reading machine rows off a
  model of the tableau sentence (natural order): at time k (the k-th
  d-tuple) the state is the unique q with St_q, the head is the value of
  the unique head cell, and the symbol at cell i is the unique a with Tb_a;
  row 0 is the initial configuration on the encoding.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg19

namespace Found

namespace Fg

open Gt

/-- Steps only depend on the state, head and tape values -/
def CfgEq (c c' : Cfg) : Prop := c.q = c'.q ∧ c.h = c'.h ∧ ∀ i, c.tape i = c'.tape i

theorem step_resp {M : NTM} {c c' d : Cfg} (e : CfgEq c c') (h : Step M c d) : Step M c' d :=
  match h with
  | ⟨q', w, dd, hm, h1, h2, h3⟩ => ⟨q', w, dd, by rw [← e.1, ← e.2.1, ← e.2.2]; exact hm, h1,
      fun i => by rw [h2 i]; unfold wrt; rw [e.2.1]; match Nat.decEq i c'.h with
        | isTrue _ => rfl
        | isFalse _ => exact e.2.2 i, by rw [h3, e.2.1]⟩

theorem steps_resp {M : NTM} {s : Nat} {c c' d : Cfg} (e : CfgEq c c') (h : Steps M s c d) :
    ∃ d', Steps M s c' d' ∧ d'.q = d.q := by
  cases h with
  | zero => exact ⟨c', .zero c', e.1.symm⟩
  | succ st rest => exact ⟨d, .succ (step_resp e st) rest, rfl⟩

/-- choose an x with Q x when p holds -/
def chooseIf (Kc : CP.Classical') {X : Type} (p : Prop) (Q : X → Prop) (h : p → ∃ x, Q x) (x0 : X) : X :=
  Kc.ch (fun x => p → Q x) (match Kc.lem p with
    | .inl hp => match h hp with | ⟨x, hx⟩ => ⟨x, fun _ => hx⟩
    | .inr hn => ⟨x0, fun hp => absurd hp hn⟩)

theorem chooseIf_spec (Kc : CP.Classical') {X : Type} {p : Prop} {Q : X → Prop} (h : p → ∃ x, Q x) (x0 : X)
    (hp : p) : Q (chooseIf Kc p Q h x0) :=
  Kc.ch_spec (fun x => p → Q x) _ hp

namespace TabP

variable (P : TabP) (Kc : CP.Classical') {B : FStr} (hn : 1 ≤ B.n) (hU : P.CUniq B)

/-- the k-th d-tuple -/
def tk (B : FStr) (k : Nat) : List Nat := iterL B.n P.d k

theorem tk_spec (hn : 1 ≤ B.n) {k : Nat} (hk : k < B.n ^ P.d) : TabP.Tu B P.d (P.tk B k) ∧ num B.n (P.tk B k) = k :=
  match iter_spec B.n hn P.d k hk with
  | ⟨h1, h2, h3⟩ => ⟨⟨h3, h1⟩, h2⟩

/-- the state at time k -/
def rowQ (k : Nat) : Nat :=
  chooseIf Kc (k < B.n ^ P.d) (fun q => q < P.Qn ∧ TabP.R1 B (P.iSt q) (P.tk B k))
    (fun hk => match (hU _ (P.tk_spec hn hk).1).1 with | ⟨q, hq, h⟩ => ⟨q, hq, h⟩) 0

/-- the head cell at time k -/
def rowHT (k : Nat) : List Nat :=
  chooseIf Kc (k < B.n ^ P.d) (fun h => TabP.Tu B P.d h ∧ TabP.R2 B P.iHd (P.tk B k) h)
    (fun hk => (hU _ (P.tk_spec hn hk).1).2.2.1) []

/-- the symbol at cell i, time k -/
def rowA (k i : Nat) : Nat :=
  if hi : i < B.n ^ P.d then
    chooseIf Kc (k < B.n ^ P.d) (fun a => a < P.G ∧ TabP.R2 B (P.iTb a) (P.tk B k) (P.tk B i))
      (fun hk => (hU _ (P.tk_spec hn hk).1).2.2.2.2 _ (P.tk_spec hn hi).1 |>.1) 0
  else 0

/-- the machine row at time k -/
def row (k : Nat) : Cfg := ⟨P.rowQ Kc hn hU k, P.rowA Kc hn hU k, num B.n (P.rowHT Kc hn hU k)⟩

theorem rowQ_spec {k : Nat} (hk : k < B.n ^ P.d) :
    P.rowQ Kc hn hU k < P.Qn ∧ TabP.R1 B (P.iSt (P.rowQ Kc hn hU k)) (P.tk B k) :=
  chooseIf_spec Kc (Q := fun q => q < P.Qn ∧ TabP.R1 B (P.iSt q) (P.tk B k)) _ 0 hk

theorem rowQ_uniq {k q : Nat} (hk : k < B.n ^ P.d) (hq : q < P.Qn) (h : TabP.R1 B (P.iSt q) (P.tk B k)) :
    q = P.rowQ Kc hn hU k :=
  (hU _ (P.tk_spec hn hk).1).2.1 q hq _ (P.rowQ_spec Kc hn hU hk).1 h (P.rowQ_spec Kc hn hU hk).2

theorem rowHT_spec {k : Nat} (hk : k < B.n ^ P.d) :
    TabP.Tu B P.d (P.rowHT Kc hn hU k) ∧ TabP.R2 B P.iHd (P.tk B k) (P.rowHT Kc hn hU k) :=
  chooseIf_spec Kc (Q := fun h => TabP.Tu B P.d h ∧ TabP.R2 B P.iHd (P.tk B k) h) _ [] hk

theorem rowHT_uniq {k : Nat} {h : List Nat} (hk : k < B.n ^ P.d) (hh : TabP.Tu B P.d h)
    (hr : TabP.R2 B P.iHd (P.tk B k) h) : h = P.rowHT Kc hn hU k :=
  (eqt_iff (B := B) (hh.1.trans (P.rowHT_spec Kc hn hU hk).1.1.symm)).1
    ((hU _ (P.tk_spec hn hk).1).2.2.2.1 h hh _ (P.rowHT_spec Kc hn hU hk).1 hr (P.rowHT_spec Kc hn hU hk).2)

theorem rowA_spec {k i : Nat} (hk : k < B.n ^ P.d) (hi : i < B.n ^ P.d) :
    P.rowA Kc hn hU k i < P.G ∧ TabP.R2 B (P.iTb (P.rowA Kc hn hU k i)) (P.tk B k) (P.tk B i) := by
  unfold rowA
  rw [dite_eq_left hi]
  exact chooseIf_spec Kc (Q := fun a => a < P.G ∧ TabP.R2 B (P.iTb a) (P.tk B k) (P.tk B i)) _ 0 hk

theorem rowA_beyond {k i : Nat} (hi : ¬ i < B.n ^ P.d) : P.rowA Kc hn hU k i = 0 := by
  unfold rowA
  rw [dite_eq_right hi]

theorem rowA_uniq {k i a : Nat} (hk : k < B.n ^ P.d) (hi : i < B.n ^ P.d) (ha : a < P.G)
    (h : TabP.R2 B (P.iTb a) (P.tk B k) (P.tk B i)) : a = P.rowA Kc hn hU k i :=
  (hU _ (P.tk_spec hn hk).1).2.2.2.2 _ (P.tk_spec hn hi).1 |>.2 a ha _ (P.rowA_spec Kc hn hU hk hi).1 h
    (P.rowA_spec Kc hn hU hk hi).2

end TabP

end Fg

end Found

#print axioms Found.Fg.steps_resp
#print axioms Found.Fg.TabP.row
#print axioms Found.Fg.TabP.rowA_uniq
#print axioms Found.Fg.TabP.rowHT_uniq
#print axioms Found.Fg.step_resp
#print axioms Found.Fg.chooseIf_spec
#print axioms Found.Fg.TabP.tk_spec
#print axioms Found.Fg.TabP.rowQ_spec
#print axioms Found.Fg.TabP.rowQ_uniq
#print axioms Found.Fg.TabP.rowHT_spec
#print axioms Found.Fg.TabP.rowA_spec
#print axioms Found.Fg.TabP.rowA_beyond
