/-
  T330 piece 165. found/Pnp165 -- the literal trees of the layer induction (proof complexity
  ladder, step 3: bounded-depth Frege).

  A literal whose variable decodes to (a, c) starts as "ask pigeon a, leaf (j' == c)" and is
  restricted level by level. For i <= D, with rho = rs i:
    (A) if a is matched by rho, the tree has the branch ([], rho a == c);
    (B) if a is free, it has the branch ([(a, j')], j' == c) for every free hole j';
    (C) if a is free, every branch is [(a, j')] for some j';
    (H) its height is at most 1.
  Proved by induction on the level with the branch relations of restr (BrFwd, BrBack of Pnp140):
  lit_tree. Tools: nil_of_sub, single_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp164

namespace Found.Pnp165

open Found.Pnp115 (mem_cons_cases beq_eq)
open Found.Pnp125 (lt_of_blt)
open Found.Pnp132 (Fm depth)
open Found.Pnp133 (Cons Compat Mt)
open Found.Pnp136 (MT MTL brs ht br_len mem_brsP brsP_of)
open Found.Pnp139 (restr ht_restr)
open Found.Pnp140 (restr_ok)
open Found.Pnp141 (mkCh inch_mkCh mkCh_inch)
open Found.Pnp143 (tp tp_mt InjR)
open Found.Pnp144 (mB)
open Found.Pnp153 (PgU HlU)
open Found.Pnp156 (extB)
open Found.Pnp161 (litT newP tree)
open Found.Pnp162 (pgU_get hlU_get pgU_of mem_newP newP_of newP_sub rfree_step ext_mB)
open Found.Pnp163 (wf_tree ht_lit)
open Found.Pnp164 (tree_low cons_free br_free pe)

theorem nil_of_sub (l : List (Nat × Nat)) (h : forall z, z ∈ l -> z ∈ ([] : List (Nat × Nat))) : l = [] := by
  cases l with
  | nil => rfl
  | cons z _ => exact nomatch h z (List.Mem.head _)

theorem single_of (l : List (Nat × Nat)) (z : Nat × Nat) (hz : z ∈ l) (hl : l.length <= 1)
    (hs : forall w, w ∈ l -> w = z) : l = [z] := by
  cases l with
  | nil => exact nomatch hz
  | cons w l' =>
    cases l' with
    | nil => rw [hs w (List.Mem.head _)]
    | cons w2 l'' => exact absurd hl (Nat.not_succ_le_self 1 |> fun h => fun h2 => h (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h2))

theorem mem_single {α : Type} (z w : α) (h : w ∈ [z]) : w = z := by
  cases mem_cons_cases h with
  | inl e => exact e
  | inr h2 => exact nomatch h2

structure LA (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat)) (i : Nat) (v : Nat) (b : Bool)
    (a c : Nat) : Prop where
  pA : mB N (rs i) a = true -> ([], Nat.beq (rs i a) c) ∈ brs (tree N rs dc i (Fm.lit v b))
  pB : mB N (rs i) a = false -> forall j', j' ∈ HlU N (rs i) -> ([(a, j')], Nat.beq j' c) ∈ brs (tree N rs dc i (Fm.lit v b))
  pC : mB N (rs i) a = false -> forall x, x ∈ brs (tree N rs dc i (Fm.lit v b)) -> Exists fun j' => x.1 = [(a, j')]
  pH : ht (tree N rs dc i (Fm.lit v b)) <= 1

section
variable (N : Nat) (rs : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat))

theorem lit_tree (D : Nat) (hinj : forall i, i <= D -> InjR N (rs i))
    (hext : forall i, i < D -> extB N (rs i) (rs (i + 1)) = true)
    (hdc : forall v i j, dc v = some (i, j) -> i ∈ PgU N (rs 0)) (v : Nat) (b : Bool) (a c : Nat)
    (hv : dc v = some (a, c)) : forall i, i <= D -> LA N rs dc i v b a c
  | 0, _ => by
    have e0 : tree N rs dc 0 (Fm.lit v b) = MT.qp a (mkCh (fun j' => MT.leaf (Nat.beq j' c)) (HlU N (rs 0))) := by
      show (match dc v with
        | none => MT.leaf false
        | some (i, j) => MT.qp i (mkCh (fun j' => MT.leaf (Nat.beq j' j)) (HlU N (rs 0)))) = _
      rw [hv]
    have a0 := (pgU_get N (rs 0) a (hdc v a c hv)).2
    refine LA.mk (fun h => ?_) (fun _ j' hj' => ?_) (fun _ x hx => ?_) ?_
    · rw [a0] at h; exact Bool.noConfusion h
    · rw [e0]
      exact brsP_of a j' _ ([], Nat.beq j' c) (List.Mem.head _) _
        (inch_mkCh (fun j' => MT.leaf (Nat.beq j' c)) j' (HlU N (rs 0)) hj')
    · rw [e0] at hx
      have ⟨j, t, hin, y, hy, hxe⟩ := mem_brsP a x _ hx
      have ht := (mkCh_inch _ j t _ hin).2
      rw [ht] at hy
      have ey : y = ([], Nat.beq j c) := mem_single _ y hy
      exact Exists.intro j (by rw [hxe, ey])
    · exact ht_lit N rs dc 1 (Nat.le_refl 1) v
  | i + 1, hi => by
    have ih := lit_tree D hinj hext hdc v b a c hv i (Nat.le_of_succ_le hi)
    have wi := wf_tree N rs dc D hinj hext hdc i (Nat.le_of_succ_le hi) (Fm.lit v b) (Nat.zero_le i)
    have wi1 := wf_tree N rs dc D hinj hext hdc (i + 1) hi (Fm.lit v b) (Nat.zero_le _)
    have rf := rfree_step N rs i (hinj (i + 1) hi) (hext i hi)
    have M' := tp_mt N (rs (i + 1)) (hinj (i + 1) hi)
    have eT := tree_low N rs dc i (Fm.lit v b) (Nat.zero_le i)
    have ok := restr_ok rf (tree N rs dc i (Fm.lit v b)) [] wi []
      (And.intro (fun _ h => nomatch h) (And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)))
    have aN : a < N + 1 := (pgU_get N (rs 0) a (hdc v a c hv)).1
    have hH : ht (tree N rs dc (i + 1) (Fm.lit v b)) <= 1 := by
      rw [eT]; exact Nat.le_trans (ht_restr _ _) ih.pH
    have hC : mB N (rs (i + 1)) a = false -> forall x, x ∈ brs (tree N rs dc (i + 1) (Fm.lit v b)) ->
        Exists fun j' => x.1 = [(a, j')] := fun hf x hx => by
      have hx' : x ∈ brs (restr (newP N rs i) (tree N rs dc i (Fm.lit v b))) := by rw [<- eT]; exact hx
      have ⟨x0, hx0, _, hx0s, hxx0⟩ := ok.2.1 x hx'
      have af : mB N (rs i) a = false := (pgU_get N (rs i) a (rf.p2 a (pgU_of N (rs (i + 1)) a aN hf)).1).2
      have ⟨j0, hj0⟩ := ih.pC af x0 hx0
      have inx : (a, j0) ∈ x.1 := by
        cases hx0s (a, j0) (by rw [hj0]; exact List.Mem.head _) with
        | inl h1 =>
          have t := mem_newP N rs i (a, j0) h1
          have m := Found.Pnp162.mB_true N (rs (i + 1)) a t.2.2.1
          rw [hf] at m
          exact Bool.noConfusion m
        | inr h2 => exact h2
      refine Exists.intro j0 (single_of x.1 (a, j0) inx (Nat.le_trans (br_len _ x hx) hH) (fun w hw => ?_))
      have t := hxx0 w hw
      rw [hj0] at t
      exact mem_single _ w t
    refine LA.mk (fun hm => ?_) (fun hf j' hj' => ?_) hC hH
    · rw [eT]
      cases em : mB N (rs i) a with
      | true =>
        have ee := ext_mB N (rs i) (rs (i + 1)) (hext i hi) a aN em
        have ⟨y, hy, hy2, hy1⟩ := ok.2.2 ([], Nat.beq (rs i a) c) (ih.pA em) (fun _ h => nomatch h)
        have e1 : y.1 = [] := nil_of_sub y.1 hy1
        have ey : ([], Nat.beq (rs (i + 1) a) c) = y := by
          rw [ee.1, <- e1]
          exact pe y _ hy2
        rw [ey]
        exact hy
      | false =>
        have hnew := newP_of N rs i a aN em (lt_of_blt _ _ hm)
        have hU := rf.mt.rng _ hnew
        have hB := ih.pB em (rs (i + 1) a) hU.2
        have ⟨y, hy, hy2, hy1⟩ := ok.2.2 _ hB (fun z hz w hw => by
          have ez := mem_single _ z hz
          rw [ez]
          exact rf.mt.cons _ hnew w hw)
        have e1 : y.1 = [] := by
          cases ey : y.1 with
          | nil => rfl
          | cons z _ =>
            have hz : z ∈ y.1 := by rw [ey]; exact List.Mem.head _
            have fz := br_free N (rs (i + 1)) _ wi1 y (by rw [eT]; exact hy) z hz
            have ez := mem_single _ z (hy1 z hz)
            rw [ez] at fz
            have m := (pgU_get N (rs (i + 1)) a fz.1).2
            rw [hm] at m
            exact Bool.noConfusion m
        have ey : ([], Nat.beq (rs (i + 1) a) c) = y := by
          rw [<- e1]
          exact pe y _ hy2
        rw [ey]
        exact hy
    · have af : mB N (rs i) a = false := (pgU_get N (rs i) a (rf.p2 a (pgU_of N (rs (i + 1)) a aN hf)).1).2
      have jf := (rf.h2 j' hj').1
      have hB := ih.pB af j' jf
      have ⟨y, hy, hy2, hy1⟩ := ok.2.2 _ hB (fun z hz w hw => by
        have ez := mem_single _ z hz
        rw [ez]
        exact (cons_free N (rs (i + 1)) (a, j') w (pgU_of N (rs (i + 1)) a aN hf) hj' (newP_sub N rs i w hw)).1)
      have hyT : y ∈ brs (tree N rs dc (i + 1) (Fm.lit v b)) := by rw [eT]; exact hy
      have ⟨j0, hj0⟩ := hC hf y hyT
      have t := hy1 (a, j0) (by rw [hj0]; exact List.Mem.head _)
      have q := mem_single _ _ t
      have ey : ([(a, j')], Nat.beq j' c) = y := by
        have e1 : y.1 = [(a, j')] := hj0.trans (by rw [q])
        rw [<- e1]
        exact pe y _ hy2
      rw [ey]
      exact hyT

end

end Found.Pnp165

#print axioms Found.Pnp165.nil_of_sub
#print axioms Found.Pnp165.single_of
#print axioms Found.Pnp165.mem_single
#print axioms Found.Pnp165.lit_tree
