/-
  T190 (Lindström), part 10. found/Lin10 — in a countable normal model of
  θ_τ with a nonempty set Dd of levels (symbol dS) closed under
  predecessors, the finite lists of pairs inside the graph of some code at
  a level of Dd form a back-and-forth system between the A-part and the
  B-part (with the copied τ-relations); by Cantor these parts are
  isomorphic.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.Lin9

namespace Found

namespace Lind

open FO FOCT NBGc

def thetaD (dS : Nat) : Fm :=
  .conj (.ex (m1 dS 0)) (.all (.imp (m1 dS 0) (.conj (m1 3 0) (.ex (.conj (m1 dS 0) (m2 4 0 1))))))

theorem fv_thetaD (dS : Nat) : FV 0 (thetaD dS) := fvB_ok 0 _ rfl

section BF

variable {C : Type} (R : Nat → List C → Prop) (τ : List (Nat × Nat)) (dS : Nat) (ρ : Nat → C)

abbrev SA := {x : C // R 1 [x]}
abbrev SB := {y : C // R 2 [y]}

def RA2 (r : Nat) (l : List (SA R)) : Prop := (r, lenB l) ∈ τ ∧ R (cA r) (lmap Subtype.val l)
def RB2 (r : Nat) (l : List (SB R)) : Prop := (r, lenB l) ∈ τ ∧ R (cB r) (lmap Subtype.val l)

def Isys (L : List (SA R × SB R)) : Prop :=
  ∃ u p, R dS [u] ∧ R 6 [p, u] ∧ ∀ q, q ∈ L → R 7 [p, q.1.val, q.2.val]

theorem getT {x : Fm} (hθ : Sat R (theta τ) ρ) (hx : x ∈ [T1, T2, T3, T4, T6, T8, T9, NA, NB]) : Sat R x ρ :=
  (sat_conjL R _ ρ).1 hθ x (mem_appL_l _ _ hx)

theorem getP {r ar : Nat} (hθ : Sat R (theta τ) ρ) (h : (r, ar) ∈ τ) : Sat R (presF 7 (cA r) (cB r) ar) ρ :=
  (sat_conjL R _ ρ).1 hθ _ (mem_appL_r _ _ (lmap_mem (fun q => presF 7 (cA q.1) (cB q.1) q.2) τ h))

def vals (l : List (SA R × SB R)) : List (C × C) := lmap (fun q => (q.1.val, q.2.val)) l

theorem fst_vals : (l : List (SA R × SB R)) → fstL (vals R l) = lmap Subtype.val (fstL l)
  | [] => rfl
  | _ :: l => congrArg (List.cons _) (fst_vals l)

theorem snd_vals : (l : List (SA R × SB R)) → sndL (vals R l) = lmap Subtype.val (sndL l)
  | [] => rfl
  | _ :: l => congrArg (List.cons _) (snd_vals l)

theorem len_vals : (l : List (SA R × SB R)) → lenB (vals R l) = lenB l
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_vals l)

theorem mem_vals {l : List (SA R × SB R)} {q : C × C} (h : q ∈ vals R l) : ∃ q', q' ∈ l ∧ q = (q'.1.val, q'.2.val) :=
  mem_lmap l h

theorem bfs (K : CP.Classical') (hN : Normal R) (hθ : Sat R (theta τ) ρ) (hD : Sat R (thetaD dS) ρ) :
    BFS (RA2 R τ) (RB2 R τ) (Isys R dS) where
  nil := match hD.1 with
    | ⟨u, hu⟩ => match getT R τ ρ hθ (.head _) u (hD.2 u hu).1 with
      | ⟨p, _, hp⟩ => ⟨u, p, hu, hp, fun _ m => nomatch m⟩
  piso := fun L ⟨u, p, _, _, hL⟩ => by
    refine ⟨fun r l hl => ?_, fun x y hx hy => ?_⟩
    · refine (K.lem ((r, lenB (fstL l)) ∈ τ)).elim (fun hin => ?_) (fun hn => ?_)
      · have hin' : (r, lenB l) ∈ τ := by rw [len_fst] at hin; exact hin
        have pr := (sat_presL R 7 (cA r) (cB r) (lenB l) ρ).1 (getP R τ ρ hθ hin') p (vals R l) (len_vals R l)
          (fun q hq => match mem_vals R hq with
            | ⟨q', hq', e⟩ => by rw [e]; exact hL q' (hl q' hq'))
        rw [fst_vals, snd_vals] at pr
        have hinB : (r, lenB (sndL l)) ∈ τ := by rw [len_snd]; exact hin'
        exact ⟨fun h => ⟨hinB, pr.1 h.2⟩, fun h => ⟨hin, pr.2 h.2⟩⟩
      · have hnB : (r, lenB (sndL l)) ∈ τ → False := fun h => hn (by rw [len_fst]; rw [len_snd] at h; exact h)
        exact ⟨fun h => (hn h.1).elim, fun h => (hnB h.1).elim⟩
    · have t4 := getT R τ ρ hθ (.tail _ (.tail _ (.tail _ (.head _)))) p x.1.val x.2.val y.1.val y.2.val
        ⟨hL x hx, hL y hy⟩
      have e : x.1.val = y.1.val ↔ x.2.val = y.2.val :=
        ⟨fun h => (hN _ _).1 (t4.1 ((hN _ _).2 h)), fun h => (hN _ _).1 (t4.2 ((hN _ _).2 h))⟩
      exact ⟨fun h => Subtype.ext (e.1 (congrArg Subtype.val h)), fun h => Subtype.ext (e.2 (congrArg Subtype.val h))⟩
  forth := fun L ⟨u, p, hu, hp, hL⟩ a => match (hD.2 u hu).2 with
    | ⟨u', hu', hpre⟩ => match getT R τ ρ hθ (.tail _ (.head _)) p u u' ⟨hp, hpre⟩ a.val a.property with
      | ⟨q, hq, hext, y, hy, hg⟩ => ⟨⟨y, hy⟩, u', q, hu', hq, fun z hz => by
          cases hz with
          | head => exact hg
          | tail _ hz' => exact hext _ _ (hL z hz')⟩
  back := fun L ⟨u, p, hu, hp, hL⟩ b => match (hD.2 u hu).2 with
    | ⟨u', hu', hpre⟩ => match getT R τ ρ hθ (.tail _ (.tail _ (.head _))) p u u' ⟨hp, hpre⟩ b.val b.property with
      | ⟨q, hq, hext, x, hx, hg⟩ => ⟨⟨x, hx⟩, u', q, hu', hq, fun z hz => by
          cases hz with
          | head => exact hg
          | tail _ hz' => exact hext _ _ (hL z hz')⟩

/-- enumerating a subtype of a countable type -/
theorem cnt_sub (K : CP.Classical') {P : C → Prop} (hc : Cnt C) (a0 : {x // P x}) : Cnt {x // P x} :=
  match hc with
  | ⟨e, he⟩ =>
    have ex : ∀ k, ∃ a : {x // P x}, a.val = e k ∨ ((P (e k) → False) ∧ a = a0) := fun k =>
      (K.lem (P (e k))).elim (fun h => ⟨⟨e k, h⟩, .inl rfl⟩) (fun h => ⟨a0, .inr ⟨h, rfl⟩⟩)
    ⟨fun k => K.ch _ (ex k), fun a => match he a.val with
      | ⟨k, hk⟩ => ⟨k, (K.ch_spec _ (ex k)).elim (fun h => Subtype.ext (h.trans hk))
          (fun ⟨h, _⟩ => (h (by rw [hk]; exact a.property)).elim)⟩⟩

/-- the two parts are isomorphic -/
def partsIso (K : CP.Classical') (hN : Normal R) (hθ : Sat R (theta τ) ρ) (hD : Sat R (thetaD dS) ρ)
    (hc : Cnt C) (a0 : SA R) (b0 : SB R) : Iso (RA2 R τ) (RB2 R τ) :=
  let hA := cnt_sub K hc a0
  let hB := cnt_sub K hc b0
  cantor K (bfs R τ dS ρ K hN hθ hD) (K.ch (fun e : Nat → SA R => ∀ a, ∃ k, e k = a) hA)
    (K.ch (fun e : Nat → SB R => ∀ b, ∃ k, e k = b) hB)
    (K.ch_spec (fun e : Nat → SA R => ∀ a, ∃ k, e k = a) hA) (K.ch_spec (fun e : Nat → SB R => ∀ b, ∃ k, e k = b) hB)

end BF

end Lind

end Found

#print axioms Found.Lind.fv_thetaD
#print axioms Found.Lind.bfs
#print axioms Found.Lind.cnt_sub
#print axioms Found.Lind.partsIso
#print axioms Found.Lind.getT
#print axioms Found.Lind.getP
#print axioms Found.Lind.fst_vals
#print axioms Found.Lind.snd_vals
#print axioms Found.Lind.len_vals
#print axioms Found.Lind.mem_vals
