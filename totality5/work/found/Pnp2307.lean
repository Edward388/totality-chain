/-
  T330 piece 2307. found/Pnp2307 -- finitely many levels suffice for a register check (cell 3, (S1')).

  In the height-annotated list ann h ops every height is below h + |ops|, so a level l >= h + |ops| has no events
  (lev_big). Hence the register check of a record t on a register holding s is the local height check together with
  the neighbour checks chkE of the levels l < |s| + |t| only (stk_levels), with Pnp2304.stk_local and
  Pnp2305.chk_lev.
    * lt_beq, lt_beq1, lev_big, stk_levels.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2304
import found.Pnp2305

namespace Found.Pnp2307

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp2300 (beq_eq stk)
open Found.Pnp2303 (Op ann hOK chkL nthO revB)
open Found.Pnp2304 (opsOf len_opsOf stk_local)
open Found.Pnp2305 (Ev lev chkE chk_lev)

theorem lt_beq (a b : Nat) (h : a < b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true =>
    rw [beq_eq a b hb] at h
    exact absurd h (Nat.lt_irrefl b)

theorem lt_beq1 (a b : Nat) (h : a < b) : Nat.beq a (b + 1) = false :=
  lt_beq a (b + 1) (Nat.lt_trans h (Nat.lt_succ_self b))

theorem pred_le' : forall h : Nat, Nat.pred h <= h
  | 0 => Nat.le_refl 0
  | h + 1 => Nat.le_succ h

theorem lev_big (l : Nat) : forall (ops : List Op) (h : Nat), h + ops.length <= l -> lev l (ann h ops) = []
  | [], _, _ => rfl
  | .psh b :: t, h, hl => by
    have hlt : h < l := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos t.length)) hl
    have hl' : (h + 1) + t.length <= l := by rw [Nat.succ_add]; exact hl
    show (match Nat.beq h l with | true => Ev.W b :: lev l (ann (h + 1) t) | false => lev l (ann (h + 1) t)) = []
    rw [lt_beq h l hlt]
    exact lev_big l t (h + 1) hl'
  | .pp none :: t, h, hl => by
    have hl' : h + t.length <= l := Nat.le_trans (Nat.add_le_add_left (Nat.le_succ t.length) h) hl
    exact lev_big l t h hl'
  | .pp (some b) :: t, h, hl => by
    have hlt : h < l := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos t.length)) hl
    have hl' : Nat.pred h + t.length <= l :=
      Nat.le_trans (Nat.add_le_add_right (pred_le' h) t.length)
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ t.length) h) hl)
    show (match Nat.beq h (l + 1) with
      | true => Ev.R b :: lev l (ann (Nat.pred h) t) | false => lev l (ann (Nat.pred h) t)) = []
    rw [lt_beq1 h l hlt]
    exact lev_big l t (Nat.pred h) hl'
  | .sk :: t, h, hl => by
    have hl' : h + t.length <= l := Nat.le_trans (Nat.add_le_add_left (Nat.le_succ t.length) h) hl
    exact lev_big l t h hl'

/-- The register check reads the levels below |s| + |t| only. -/
theorem stk_levels (p : List Ins) (r pc : Nat) (s : List Bool) (t : List (Option Bool)) :
    Iff (stk p r pc s t = true)
      (hOK (ann s.length (opsOf p r pc t)) = true /\
        forall l, l < s.length + t.length -> chkE (nthO (revB s) l) (lev l (ann s.length (opsOf p r pc t))) = true) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have ⟨h1, h2⟩ := (stk_local p r pc s t).mp h
    exact And.intro h1 (fun l _ => (chk_lev l _ _).symm.trans (h2 l))
  · refine (stk_local p r pc s t).mpr (And.intro h.1 (fun l => ?_))
    rw [chk_lev]
    cases Nat.lt_or_ge l (s.length + t.length) with
    | inl hl => exact h.2 l hl
    | inr hg =>
      have hg' : s.length + (opsOf p r pc t).length <= l := by rw [len_opsOf]; exact hg
      rw [lev_big l _ s.length hg']
      rfl

end Found.Pnp2307
#print axioms Found.Pnp2307.lt_beq
#print axioms Found.Pnp2307.lt_beq1
#print axioms Found.Pnp2307.pred_le'
#print axioms Found.Pnp2307.lev_big
#print axioms Found.Pnp2307.stk_levels
