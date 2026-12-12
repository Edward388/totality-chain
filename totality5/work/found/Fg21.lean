/-
  T185 (Fagin: NP = ESO), part 21. found/Fg21 — row 0 of the machine rows
  read off a model of the tableau sentence (natural order, numeric layout)
  is the initial configuration of the machine on the encoding.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg20

namespace Found

namespace Fg

open Gt

namespace TabP

variable (P : TabP) (A : FStr) (Kc : CP.Classical') {B : FStr}
  (hN : ∀ x y, x < B.n → y < B.n → (ltR P.iLT B x y ↔ x < y))
  (hn : 1 ≤ B.n) (hBn : B.n = A.n) (hbase : ∀ i, i < P.m → ∀ l, B.rel i l = A.rel i l)
  (hsp : ∀ i, i < P.m → P.SpOK B i) (hbp : ∀ i, i < P.m → P.BpOK B i) (hU : P.CUniq B)

/-- initial symbols are at most 4 -/
theorem initSym_le {a : Nat} {s : List Nat} (h : P.InitSym B a s) : a ≤ 4 :=
  match h with
  | .inl ⟨e, _⟩ => e ▸ Nat.le.step Nat.le.refl
  | .inr (.inl ⟨e, _⟩) => e ▸ Nat.le.refl
  | .inr (.inr (.inl ⟨_, _, _, _, _, hb⟩)) => hb.elim
      (fun ⟨e, _⟩ => e ▸ Nat.le.step (Nat.le.step Nat.le.refl))
      (fun ⟨e, _⟩ => e ▸ Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))
  | .inr (.inr (.inr ⟨e, _⟩)) => e ▸ Nat.zero_le 4

include hN hn hBn hbase hsp hbp in
/-- row 0 is the initial configuration on the encoding -/
theorem row0 (hI : P.CInit B) (hq0 : P.M.q0 < P.Qn) (hG : 4 < P.G)
    (hlen : lenG (enc P.m P.ar A) ≤ B.n ^ P.d) :
    CfgEq (P.row Kc hn hU 0) (initC P.M (enc P.m P.ar A)) := by
  have hpos : 0 < B.n ^ P.d := pow_pos1 B.n hn P.d
  have hz := P.tk_spec hn hpos
  have ci := hI (P.tk B 0) hz.1 ((P.mn_iff hN hn hz.1.2).2 hz.2)
  refine ⟨(P.rowQ_uniq Kc hn hU hpos hq0 ci.1).symm, ?_, fun i => ?_⟩
  · show num B.n (P.rowHT Kc hn hU 0) = 0
    rw [← P.rowHT_uniq Kc hn hU hpos hz.1 ci.2.1]
    exact hz.2
  · show P.rowA Kc hn hU 0 i = wAt (enc P.m P.ar A) i
    match Nat.lt_or_ge i (B.n ^ P.d) with
    | .inl hi =>
      have hs := P.tk_spec hn hi
      have hI' : P.InitSym B (wAt (enc P.m P.ar A) i) (P.tk B i) :=
        (P.initSym_iff A hN hn hBn hbase hsp hbp (P.tk B i) hs.1 _).2 (by rw [hs.2])
      have ha : wAt (enc P.m P.ar A) i < P.G := Nat.lt_of_le_of_lt (P.initSym_le hI') hG
      exact (P.rowA_uniq Kc hn hU hpos hi ha ((ci.2.2 _ hs.1 _ ha).2 hI')).symm
    | .inr hi =>
      rw [P.rowA_beyond Kc hn hU (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hi)),
        wAt_beyond _ i (Nat.le_trans hlen hi)]

end TabP

end Fg

end Found

#print axioms Found.Fg.TabP.initSym_le
#print axioms Found.Fg.TabP.row0
