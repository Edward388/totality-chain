/-
  T330 piece 2332. found/Pnp2332 -- the sorted pass decides the level checks of one register (cell 3, local check of a
  run record).

  For an annotated operation list A of length at most B whose event levels are below L (lvlt_ann: this holds for
  A = ann h ops when h + |ops| <= L), the sorting network on the padded event keys followed by one left-to-right pass
  cK gives true exactly when every level l < L passes its check chkE (ini l) (lev l A) (reg_sorted). This is the form
  of the per-register level condition in Pnp2307.stk_levels and Pnp2309.rec_sorted.
    * stlt_evI, lvlt_ann, chkAll_iff, reg_sorted.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2328

namespace Found.Pnp2332

set_option autoImplicit false

open Found.Pnp2303 (Op ann)
open Found.Pnp2305 (Ev lev chkE)
open Found.Pnp2310 (srt)
open Found.Pnp2311 (srtB)
open Found.Pnp2323 (kb)
open Found.Pnp2324 (evI selL lev_sel)
open Found.Pnp2325 (AllGe)
open Found.Pnp2326 (kA LvLt)
open Found.Pnp2327 (sorted_blocks)
open Found.Pnp2328 (cK StLt PadW HeadGe chkAll check_sorted)

theorem stlt_evI (B : Nat) : forall (A : List (Op × Nat)) (s : Nat), s + A.length <= B -> StLt B (evI s A)
  | [], _, _ => True.intro
  | (.psh _, _) :: A, s, h =>
    And.intro (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right s A.length)) h)
      (stlt_evI B A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) h))
  | (.pp (some _), _ + 1) :: A, s, h =>
    And.intro (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right s A.length)) h)
      (stlt_evI B A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) h))
  | (.pp (some _), 0) :: A, s, h => stlt_evI B A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) h)
  | (.pp none, _) :: A, s, h => stlt_evI B A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) h)
  | (.sk, _) :: A, s, h => stlt_evI B A (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add s A.length)) h)

theorem lvlt_ann (L : Nat) : forall (ops : List Op) (h s : Nat), h + ops.length <= L -> LvLt L (evI s (ann h ops))
  | [], _, _, _ => True.intro
  | .psh _ :: t, h, s, hl =>
    And.intro (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right h t.length)) hl)
      (lvlt_ann L t (h + 1) (s + 1) (Nat.le_trans (Nat.le_of_eq (Nat.succ_add h t.length)) hl))
  | .pp none :: t, h, s, hl =>
    lvlt_ann L t h (s + 1) (Nat.le_trans (Nat.le_succ _) hl)
  | .sk :: t, h, s, hl =>
    lvlt_ann L t h (s + 1) (Nat.le_trans (Nat.le_succ _) hl)
  | .pp (some _) :: t, 0, s, hl =>
    lvlt_ann L t 0 (s + 1) (Nat.le_trans (Nat.le_succ _) hl)
  | .pp (some _) :: t, h + 1, s, hl =>
    And.intro (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self h) (Nat.le_add_right (h + 1) _)) hl)
      (lvlt_ann L t h (s + 1) (Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ h) _)
        (Nat.le_succ _)) hl))

theorem chkAll_iff (ini : Nat -> Option Bool) (A : List ((Nat × Nat) × Ev)) : forall L : Nat,
    Iff (chkAll ini A L = true) (forall l, l < L -> chkE (ini l) (selL l A) = true)
  | 0 => Iff.intro (fun _ _ hl => absurd hl (Nat.not_lt_zero _)) (fun _ => rfl)
  | L + 1 => by
    have ih := chkAll_iff ini A L
    show Iff ((chkAll ini A L && chkE (ini L) (selL L A)) = true) _
    cases h1 : chkAll ini A L with
    | false =>
      refine Iff.intro (fun h => by cases h) (fun h => ?_)
      have h2 := ih.2 (fun l hl => h l (Nat.lt_trans hl (Nat.lt_succ_self L)))
      rw [h1] at h2
      cases h2
    | true =>
      cases h3 : chkE (ini L) (selL L A) with
      | false =>
        refine Iff.intro (fun h => by cases h) (fun h => ?_)
        have h4 := h L (Nat.lt_succ_self L)
        rw [h3] at h4
        cases h4
      | true =>
        refine Iff.intro (fun _ l hl => ?_) (fun _ => rfl)
        cases Nat.lt_or_ge l L with
        | inl hlt => exact ih.1 h1 l hlt
        | inr hge =>
          have e : l = L := Nat.le_antisymm (Nat.le_of_lt_succ hl) hge
          rw [e]
          exact h3

/-- One register: the sorted pass is true exactly when every level below L passes its check. -/
theorem reg_sorted (k B L : Nat) (ini : Nat -> Option Bool) (A : List (Op × Nat)) (pad : List Nat)
    (hlen : (kA B (evI 0 A) ++ pad).length = 2 ^ k) (hB : 0 + A.length <= B) (hL : LvLt L (evI 0 A))
    (hp : srt pad = true) (hg : AllGe (kb 4 (kb B L 0) 0) pad) (hP : PadW pad) (hH : HeadGe B L pad) :
    Iff (cK B ini none none (srtB k (kA B (evI 0 A) ++ pad)) = true)
      (forall l, l < L -> chkE (ini l) (lev l A) = true) := by
  rw [sorted_blocks k B L A pad hlen hB hL hp hg, check_sorted B L ini _ (stlt_evI B A 0 hB) pad hP hH]
  refine (chkAll_iff ini _ L).trans (Iff.intro (fun h l hl => ?_) (fun h l hl => ?_))
  · rw [lev_sel l A 0]; exact h l hl
  · rw [<- lev_sel l A 0]; exact h l hl

end Found.Pnp2332
#print axioms Found.Pnp2332.stlt_evI
#print axioms Found.Pnp2332.lvlt_ann
#print axioms Found.Pnp2332.chkAll_iff
#print axioms Found.Pnp2332.reg_sorted
