/-
  hodge/SubsSum.lean — T41 cycle 1934 (goal G862b, tool): the split step of the inductive closure (OpenCerts)
  in terms of splittings and additive functionals. For A ∈ subs c:
    subs_split   there is R with (A, R) ∈ splits c
    splits_gs    (A, R) ∈ splits c ⇒ gs f A + gs f R = gs f c for every f
    sub_spec     if A is a sub-multiset of c (in the gs sense), sub c A succeeds with the complement
    compl_spec   gs f (compl c A) = gs f R for every f
    hodgeB_congr hodgeB depends on a list only through its additive functionals; lsum_gs: lsumN = gs id
  Lean 4 core plus hodge/OpenCerts, hodge/Q4Conv, hodge/CosetSplitA; no axioms.
-/
import hodge.OpenCerts
import hodge.Q4Conv
import hodge.CosetSplitA

namespace SubsSum
open FermatGens OpenCerts Indecomp QFamPrime

theorem beq_eq_h : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq_h a b h)

theorem beq_refl_h : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_refl_h a

theorem mem_map_inv (g : List Nat → List Nat) (y : List Nat) : ∀ l : List (List Nat), y ∈ l.map g → ∃ x, x ∈ l ∧ y = g x
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      have ⟨z, hz, e⟩ := mem_map_inv g y l h'
      exact ⟨z, List.Mem.tail _ hz, e⟩

theorem mem_app_l {α : Type} (y : α) : ∀ (l r : List α), y ∈ l → y ∈ l ++ r
  | [], _, h => nomatch h
  | _ :: l, r, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l y l r h')

theorem mem_app_r {α : Type} (y : α) : ∀ (l r : List α), y ∈ r → y ∈ l ++ r
  | [], _, h => h
  | _ :: l, r, h => List.Mem.tail _ (mem_app_r y l r h)

theorem mem_flatMap_of {α β : Type} (f : α → List β) (y : β) (p : α) (hy : y ∈ f p) :
    ∀ l : List α, p ∈ l → y ∈ l.flatMap f
  | [], h => nomatch h
  | q :: l, h => by
    show y ∈ f q ++ l.flatMap f
    cases h with
    | head => exact mem_app_l y _ _ hy
    | tail _ h' => exact mem_app_r y _ _ (mem_flatMap_of f y p hy l h')

/-- every sub-list in subs c is the first half of a splitting of c -/
theorem subs_split : ∀ (c A : List Nat), A ∈ subs c → ∃ R, (A, R) ∈ splits c
  | [], A, h => by
    cases h with
    | head => exact ⟨[], List.Mem.head _⟩
    | tail _ h' => exact nomatch h'
  | x :: l, A, h => by
    rcases Q4Conv.mem_app_inv A _ _ h with h1 | h1
    · have ⟨A', hA', e⟩ := mem_map_inv (x :: ·) A (subs l) h1
      subst e
      have ⟨R, hR⟩ := subs_split l A' hA'
      refine ⟨R, ?_⟩
      show (x :: A', R) ∈ (splits l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])
      exact mem_flatMap_of _ _ (A', R) (List.Mem.head _) (splits l) hR
    · have ⟨R, hR⟩ := subs_split l A h1
      refine ⟨x :: R, ?_⟩
      show (A, x :: R) ∈ (splits l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])
      exact mem_flatMap_of _ _ (A, R) (List.Mem.tail _ (List.Mem.head _)) (splits l) hR

theorem splits_gs (f : Nat → Nat) : ∀ (c A R : List Nat), (A, R) ∈ splits c → gs f A + gs f R = gs f c
  | [], A, R, h => by
    have e : (A, R) = (([] : List Nat), ([] : List Nat)) := by
      cases h with
      | head => rfl
      | tail _ h' => exact nomatch h'
    injection e with e1 e2
    subst e1; subst e2
    rfl
  | z :: l, A, R, h => by
    cases Q4Conv.mem_flatMap_inv _ _ (splits l) h with
    | intro p hp =>
      have ih := splits_gs f l p.1 p.2 hp.1
      cases hp.2 with
      | head =>
        show (f z + gs f p.1) + gs f p.2 = f z + gs f l
        rw [← ih]; lib_nat
      | tail _ h2 => cases h2 with
        | head =>
          show gs f p.1 + (f z + gs f p.2) = f z + gs f l
          rw [← ih]; lib_nat
        | tail _ h3 => exact nomatch h3

def ind (x z : Nat) : Nat := if Nat.beq z x then 1 else 0

theorem pos_mem (x : Nat) : ∀ l : List Nat, 0 < gs (ind x) l → x ∈ l
  | [], h => absurd h (Nat.lt_irrefl 0)
  | y :: l, h => by
    cases hb : Nat.beq y x with
    | true => rw [beq_eq_h y x hb]; exact List.Mem.head _
    | false =>
      have e : ind x y = 0 := by unfold ind; rw [hb] <;> rfl
      have h2 : 0 < ind x y + gs (ind x) l := h
      rw [e, show 0 + gs (ind x) l = gs (ind x) l by lib_nat] at h2
      have h' := h2
      exact List.Mem.tail _ (pos_mem x l h')

theorem erase1_spec (x : Nat) : ∀ l : List Nat, x ∈ l → ∃ l', erase1 x l = some l' ∧ ∀ f : Nat → Nat, f x + gs f l' = gs f l
  | [], h => nomatch h
  | y :: l, h => by
    cases hb : Nat.beq x y with
    | true =>
      have e := beq_eq_h x y hb
      refine ⟨l, ?_, fun f => by show f x + gs f l = f y + gs f l; rw [e]⟩
      show (if Nat.beq x y = true then some l else (erase1 x l).map (y :: ·)) = some l
      rw [hb] <;> rfl
    | false =>
      have hx : x ∈ l := by
        cases h with
        | head => rw [beq_refl_h x] at hb; exact nomatch hb
        | tail _ h' => exact h'
      have ⟨l', e, hf⟩ := erase1_spec x l hx
      refine ⟨y :: l', ?_, fun f => ?_⟩
      · show (if Nat.beq x y = true then some l else (erase1 x l).map (y :: ·)) = some (y :: l')
        rw [hb, e] <;> rfl
      · show f x + (f y + gs f l') = f y + gs f l
        rw [← hf f]; lib_nat

theorem sub_spec : ∀ (A c R : List Nat), (∀ f : Nat → Nat, gs f A + gs f R = gs f c) →
    ∃ B, sub c A = some B ∧ ∀ f : Nat → Nat, gs f A + gs f B = gs f c
  | [], c, _, _ => ⟨c, rfl, fun f => by show 0 + gs f c = gs f c; lib_nat⟩
  | x :: A, c, R, h => by
    have hpos : 0 < gs (ind x) c := by
      rw [← h (ind x)]
      show 0 < (ind x x + gs (ind x) A) + gs (ind x) R
      have e : ind x x = 1 := by unfold ind; rw [beq_refl_h x] <;> rfl
      rw [e]
      exact Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _))
    have ⟨c', e, hf⟩ := erase1_spec x c (pos_mem x c hpos)
    have h' : ∀ f : Nat → Nat, gs f A + gs f R = gs f c' := fun f =>
      BalAppend.add_cancel (f x) _ _ (by
        rw [hf f, ← h f]
        show f x + (gs f A + gs f R) = (f x + gs f A) + gs f R
        lib_nat)
    have ⟨B, hB, hB'⟩ := sub_spec A c' R h'
    refine ⟨B, ?_, fun f => ?_⟩
    · show (match erase1 x c with | none => none | some c' => sub c' A) = some B
      rw [e] <;> exact hB
    · show (f x + gs f A) + gs f B = gs f c
      rw [← hf f, ← hB' f]; lib_nat

/-- the complement computed by the closure has the same additive functionals as the splitting partner -/
theorem compl_spec (c A : List Nat) (hA : A ∈ subs c) :
    ∃ R, (A, R) ∈ splits c ∧ ∀ f : Nat → Nat, gs f (compl c A) = gs f R := by
  have ⟨R, hR⟩ := subs_split c A hA
  have hs := fun f => splits_gs f c A R hR
  have ⟨B, hB, hB'⟩ := sub_spec A c R hs
  refine ⟨R, hR, fun f => ?_⟩
  have e : compl c A = B := by show (sub c A).getD [] = B; rw [hB] <;> rfl
  rw [e]
  exact BalAppend.add_cancel (gs f A) _ _ (by rw [hB' f, hs f])

theorem tsum_gs (m t : Nat) : ∀ L : List Nat, FermatGens.tsum m t L = gs (fun x => (t * x) % m) L
  | [] => rfl
  | x :: L => by
    show (t * x) % m + FermatGens.tsum m t L = (t * x) % m + gs (fun x => (t * x) % m) L
    rw [tsum_gs m t L]

theorem lsum_gs : ∀ L : List Nat, lsumN L = gs (fun x => x) L
  | [] => rfl
  | x :: L => by
    show x + lsumN L = x + gs (fun x => x) L
    rw [lsum_gs L]

theorem all_congr (P Q : Nat → Bool) (h : ∀ t, P t = Q t) : ∀ U : List Nat, U.all P = U.all Q
  | [] => rfl
  | t :: U => by
    show (P t && U.all P) = (Q t && U.all Q)
    rw [h t, all_congr P Q h U]

theorem hodgeB_congr (m : Nat) (U L L' : List Nat) (h : ∀ f : Nat → Nat, gs f L = gs f L') :
    hodgeB m U L = hodgeB m U L' := by
  unfold hodgeB
  have hl : L.length = L'.length := by
    rw [← CosetSplitA.gs_one L, ← CosetSplitA.gs_one L', h]
  apply all_congr
  intro t
  show Nat.beq (FermatGens.tsum m t L + FermatGens.tsum m t L) (L.length * m) = Nat.beq (FermatGens.tsum m t L' + FermatGens.tsum m t L') (L'.length * m)
  rw [tsum_gs m t L, tsum_gs m t L', h, hl]

end SubsSum

#print axioms SubsSum.beq_eq_h
#print axioms SubsSum.beq_refl_h
#print axioms SubsSum.mem_map_inv
#print axioms SubsSum.mem_app_l
#print axioms SubsSum.mem_app_r
#print axioms SubsSum.mem_flatMap_of
#print axioms SubsSum.subs_split
#print axioms SubsSum.splits_gs
#print axioms SubsSum.pos_mem
#print axioms SubsSum.erase1_spec
#print axioms SubsSum.sub_spec
#print axioms SubsSum.compl_spec
#print axioms SubsSum.tsum_gs
#print axioms SubsSum.lsum_gs
#print axioms SubsSum.all_congr
#print axioms SubsSum.hodgeB_congr
