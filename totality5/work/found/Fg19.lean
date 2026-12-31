/-
  T185 (Fagin: NP = ESO), part 19. found/Fg19 — the initial symbols: under
  the natural order and the numeric layout, the symbol prescribed at
  position s by the tableau sentence is the symbol of the encoding at
  position num s.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg18

namespace Found

namespace Fg

open Gt

theorem appG_nil {X : Type} : (l : List X) → appG l [] = l
  | [] => rfl
  | x :: l => by show x :: appG l [] = x :: l; rw [appG_nil l]

theorem bitOf_iff (a : Nat) : (b : Bool) → ((a = 2 ∧ b = true) ∨ (a = 1 ∧ ¬ b = true) ↔ bitOf b = a)
  | true => ⟨fun h => h.elim (fun ⟨e, _⟩ => e.symm) (fun ⟨_, h⟩ => (h rfl).elim), fun h => .inl ⟨h.symm, rfl⟩⟩
  | false => ⟨fun h => h.elim (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨e, _⟩ => e.symm),
      fun h => .inr ⟨h.symm, fun h' => Bool.noConfusion h'⟩⟩

namespace TabP

variable (P : TabP) (A : FStr) {B : FStr} (hN : ∀ x y, x < B.n → y < B.n → (ltR P.iLT B x y ↔ x < y))
  (hn : 1 ≤ B.n) (hBn : B.n = A.n) (hbase : ∀ i, i < P.m → ∀ l, B.rel i l = A.rel i l)
  (hsp : ∀ i, i < P.m → P.SpOK B i) (hbp : ∀ i, i < P.m → P.BpOK B i)

include hN hn hBn hbase hsp hbp in
theorem initSym_iff (s : List Nat) (hs : TabP.Tu B P.d s) (a : Nat) :
    P.InitSym B a s ↔ wAt (enc P.m P.ar A) (num B.n s) = a := by
  have hun := P.unary_iff hN hn hs
  have sp := fun i hi => hsp i hi s hs
  have bp := fun i hi u hu => hbp i hi u hu s hs
  have hBn' : offE B.n P.ar = offE A.n P.ar := by rw [hBn]
  have notU : ∀ k, B.n ≤ k → num B.n s = k → ¬ P.Unary B s := fun k hk e hU =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hun.1 hU) (e ▸ hk))
  rcases classify B.n P.ar (num B.n s) P.m with h | ⟨i, hi, e⟩ | ⟨i, hi, r, hr, e⟩ | h
  · -- unary block
    have hw : wAt (enc P.m P.ar A) (num B.n s) = 3 :=
      wAt_enc_unary P.m P.ar A (Nat.lt_of_lt_of_le h (Nat.le_of_eq hBn))
    rw [hw]
    refine ⟨fun hI => ?_, fun ha => .inl ⟨ha.symm, hun.2 h⟩⟩
    rcases hI with ⟨ha, _⟩ | ⟨_, j, hj, hS⟩ | ⟨j, hj, u, hu, hB, _⟩ | ⟨_, hnu, _⟩
    · exact ha.symm
    · exact absurd (sp j hj |>.1 hS) (fun e' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (e' ▸ offE_ge B.n P.ar j)))
    · exact absurd (bp j hj u hu |>.1 hB) (fun e' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h
        (e' ▸ Nat.le_trans (offE_ge B.n P.ar j) (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)))))
    · exact (hnu (hun.2 h)).elim
  · -- separator of block i
    have hw : wAt (enc P.m P.ar A) (num B.n s) = 4 := by rw [e, hBn']; exact wAt_enc_sep P.m P.ar A hi
    rw [hw]
    refine ⟨fun hI => ?_, fun ha => .inr (.inl ⟨ha.symm, i, hi, (sp i hi).2 e⟩)⟩
    rcases hI with ⟨_, hU⟩ | ⟨ha, _⟩ | ⟨j, hj, u, hu, hB, _⟩ | ⟨_, _, hns, _⟩
    · exact (notU _ (offE_ge B.n P.ar i) e hU).elim
    · exact ha.symm
    · have q := (bp j hj u hu).1 hB
      rw [e] at q
      have hu' := num_lt B.n u hu.2
      rw [hu.1] at hu'
      exact (sep_ne_bit B.n P.ar hu' q).elim
    · exact (hns i hi ((sp i hi).2 e)).elim
  · -- bit r of block i
    have hw : wAt (enc P.m P.ar A) (num B.n s) = bitOf (A.rel i (iterL A.n (P.ar i) r)) := by
      rw [e, hBn']; exact wAt_enc_bit P.m P.ar A hi (hBn ▸ hr)
    rw [hw]
    have hr' : r < B.n ^ P.ar i := hr
    match tup_of (B := B) hn (P.ar i) r hr' with
    | ⟨u0, hu0, hu0v⟩ =>
    have hu0e : u0 = iterL A.n (P.ar i) r := by
      have it := iter_spec B.n hn (P.ar i) r hr'
      rw [← hBn]
      exact num_inj B.n u0 _ (hu0.1.trans it.2.2.symm) hu0.2 it.1 (hu0v.trans it.2.1.symm)
    have hB0 : TabP.R2 B (P.iBp i) u0 s := (bp i hi u0 hu0).2 (by rw [e, hu0v])
    have hR : TabP.R1 B i u0 ↔ A.rel i (iterL A.n (P.ar i) r) = true := by
      show B.rel i (appG u0 []) = true ↔ _
      rw [appG_nil, hbase i hi, hu0e]
    refine ⟨fun hI => ?_, fun ha => .inr (.inr (.inl ⟨i, hi, u0, hu0, hB0, ?_⟩))⟩
    · rcases hI with ⟨_, hU⟩ | ⟨_, j, hj, hS⟩ | ⟨j, hj, u, hu, hB, hbits⟩ | ⟨_, _, _, hnb⟩
      · exact (notU _ (Nat.le_trans (offE_ge B.n P.ar i) (Nat.le_trans (Nat.le_add_right _ 1)
          (Nat.le_add_right _ _))) e hU).elim
      · have q := (sp j hj).1 hS
        rw [e] at q
        exact (sep_ne_bit B.n P.ar hr' q.symm).elim
      · have q := (bp j hj u hu).1 hB
        rw [e] at q
        have hu' := num_lt B.n u hu.2
        rw [hu.1] at hu'
        have bi := bit_inj B.n P.ar hr' hu' q
        have hij := bi.1
        subst hij
        have hue : u = u0 := num_inj B.n u u0 (hu.1.trans hu0.1.symm) hu.2 hu0.2 (bi.2.symm.trans hu0v.symm)
        subst hue
        exact (bitOf_iff a _).1 (hbits.elim (fun ⟨x, y⟩ => .inl ⟨x, hR.1 y⟩) (fun ⟨x, y⟩ => .inr ⟨x, fun z => y (hR.2 z)⟩))
      · exact (hnb i hi ⟨u0, hu0, hB0⟩).elim
    · exact (bitOf_iff a _).2 ha |> fun h => h.elim (fun ⟨x, y⟩ => .inl ⟨x, hR.2 y⟩) (fun ⟨x, y⟩ => .inr ⟨x, fun z => y (hR.1 z)⟩)
  · -- past the end
    have hw : wAt (enc P.m P.ar A) (num B.n s) = 0 := by rw [hBn'] at h; exact wAt_enc_end P.m P.ar A h
    rw [hw]
    have hge : B.n ≤ num B.n s := Nat.le_trans (offE_ge B.n P.ar P.m) h
    have nsp : ∀ j, j < P.m → ¬ TabP.R1 B (P.iSp j) s := fun j hj hS => by
      have q := (sp j hj).1 hS
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (q ▸ offE_lt B.n P.ar hj) h)
    have nbp : ∀ j, j < P.m → ¬ ∃ u, TabP.Tu B (P.ar j) u ∧ TabP.R2 B (P.iBp j) u s := fun j hj ⟨u, hu, hB⟩ => by
      have q := (bp j hj u hu).1 hB
      have hu' := num_lt B.n u hu.2
      rw [hu.1] at hu'
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (q ▸ Nat.lt_of_lt_of_le (bit_lt_next B.n P.ar hu')
        (region_lt_end B.n P.ar hj)) h)
    refine ⟨fun hI => ?_, fun ha => .inr (.inr (.inr ⟨ha.symm, notU _ hge rfl, nsp, nbp⟩))⟩
    rcases hI with ⟨_, hU⟩ | ⟨_, j, hj, hS⟩ | ⟨j, hj, u, hu, hB, _⟩ | ⟨ha, _⟩
    · exact (notU _ hge rfl hU).elim
    · exact (nsp j hj hS).elim
    · exact (nbp j hj ⟨u, hu, hB⟩).elim
    · exact ha.symm

end TabP

end Fg

end Found

#print axioms Found.Fg.TabP.initSym_iff
#print axioms Found.Fg.appG_nil
#print axioms Found.Fg.bitOf_iff
