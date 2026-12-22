/-
  lib/acc/AccRamseyD.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 191 (wall W34b): the
  d-uniform Ramsey theorem, constructive, for every uniformity. If col colours sets (ascending lists) with C colours
  and L is ascending with RD C e s ≤ |L|, then some ascending M ⊆ L with s ≤ |M| has all its (e+1)-sublists of one
  colour c (ramseyD). Induction on e: e = 0 is the class pigeonhole; for e+1 the end-homogeneous sequence (endH) of
  length RD C e s with top z turns the colouring into χ(T) = col (T ++ [z]) on (e+1)-sets, and the induction
  hypothesis for χ gives M directly.
    RD, subl_nil_eq, mem_of_subl, asc_subl, mem_cons_ne, le_head, subl_of_mem, asc_snoc_lt, split_last, ramseyD
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRamseyEH

namespace LibAccRamseyD
open LibMod LibAccRamsey LibAccSubs LibAccRamseyEH

def RD (C : Nat) : Nat → Nat → Nat
  | 0, s => C * s
  | e + 1, s => bndH C 0 (RD C e s)

theorem subl_nil_eq : ∀ T : List Nat, SubL T [] → T = []
  | [], _ => rfl
  | _ :: _, h => False.elim h

theorem mem_of_subl (t : Nat) : ∀ (T M : List Nat), SubL T M → t ∈ T → t ∈ M
  | [], _, _, h => nomatch h
  | _ :: _, [], hs, _ => False.elim hs
  | u :: T, a :: M, hs, ht => by
    match hs with
    | Or.inl ⟨hua, hT⟩ =>
      match ht with
      | List.Mem.head _ => rw [hua]; exact List.Mem.head _
      | List.Mem.tail _ h => exact List.Mem.tail _ (mem_of_subl t T M hT h)
    | Or.inr hs' => exact List.Mem.tail _ (mem_of_subl t (u :: T) M hs' ht)

theorem asc_subl : ∀ (T M : List Nat), Asc M → SubL T M → Asc T
  | [], _, _, _ => trivial
  | _ :: _, [], _, hs => False.elim hs
  | u :: T, a :: M, hA, hs => by
    match hs with
    | Or.inl ⟨hua, hT⟩ =>
      refine ⟨fun w hw => ?_, asc_subl T M hA.2 hT⟩
      rw [hua]
      exact hA.1 w (mem_of_subl w T M hT hw)
    | Or.inr hs' => exact asc_subl (u :: T) M hA.2 hs'

theorem mem_cons_ne (u a : Nat) (l : List Nat) (hm : u ∈ a :: l) (h : a < u) : u ∈ l :=
  match u, hm with
  | _, List.Mem.head _ => absurd h (Nat.lt_irrefl _)
  | _, List.Mem.tail _ h2 => h2

theorem le_head (t u : Nat) (T : List Nat) (hA : Asc (t :: T)) (hu : u ∈ t :: T) : t ≤ u :=
  match u, hu with
  | _, List.Mem.head _ => Nat.le_refl t
  | u, List.Mem.tail _ h2 => Nat.le_of_lt (hA.1 u h2)

theorem subl_of_mem : ∀ (T l : List Nat), Asc l → Asc T → (∀ t, t ∈ T → t ∈ l) → SubL T l
  | [], l, _, _, _ => sn l
  | t :: _, [], _, _, h => nomatch h t (List.Mem.head _)
  | t :: T, a :: l, hl, hT, h => by
    match Nat.lt_or_ge a t with
    | Or.inl hat =>
      exact Or.inr (subl_of_mem (t :: T) l hl.2 hT (fun u hu =>
        mem_cons_ne u a l (h u hu) (Nat.lt_of_lt_of_le hat (le_head t u T hT hu))))
    | Or.inr hta =>
      have ht := h t (List.Mem.head _)
      match t, ht, hT, h, hta with
      | _, List.Mem.head _, hT, h, _ =>
        exact Or.inl ⟨rfl, subl_of_mem T l hl.2 hT.2 (fun u hu =>
          mem_cons_ne u a l (h u (List.Mem.tail _ hu)) (hT.1 u hu))⟩
      | t, List.Mem.tail _ h2, _, _, hta => exact absurd (Nat.lt_of_lt_of_le (hl.1 t h2) hta) (Nat.lt_irrefl _)

theorem asc_snoc_lt (x : Nat) : ∀ T0 : List Nat, Asc (T0 ++ [x]) → ∀ t, t ∈ T0 → t < x
  | [], _, _, h => nomatch h
  | u :: T0, hA, t, ht => match ht with
    | List.Mem.head _ => hA.1 x (mem_app_r x T0 [x] (List.Mem.head _))
    | List.Mem.tail _ h => asc_snoc_lt x T0 hA.2 t h

theorem split_last : ∀ (k : Nat) (T : List Nat), T.length = k + 1 → ∃ T0 x, T = T0 ++ [x] ∧ T0.length = k
  | _, [], h => Nat.noConfusion h
  | 0, [x], _ => ⟨[], x, rfl, rfl⟩
  | 0, _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | k + 1, a :: T, h => match split_last k T (Nat.succ.inj h) with
    | ⟨T0, x, e, hl⟩ => ⟨a :: T0, x, by rw [e]; rfl, congrArg Nat.succ hl⟩

/-- **d-uniform Ramsey theorem.** -/
theorem ramseyD (C : Nat) (hC : 0 < C) : ∀ (e : Nat) (col : List Nat → Nat), (∀ T, col T < C) →
    ∀ (s : Nat) (L : List Nat), Asc L → RD C e s ≤ L.length →
    ∃ M : List Nat, ∃ c, (∀ x, x ∈ M → x ∈ L) ∧ Asc M ∧ s ≤ M.length ∧
      ∀ T, SubL T M → T.length = e + 1 → col T = c
  | 0, col, hc, s, L, hA, hl => by
    obtain ⟨c, _, hcl⟩ := cls_ph (fun w => col [w]) C s hC L (fun w _ => hc [w]) hl
    refine ⟨filt (fun w => col [w]) c L, c, fun x hx => (mem_filt _ c x L hx).1, asc_filt _ c L hA, hcl,
      fun T hT hlen => ?_⟩
    match T, hlen, hT with
    | [], h, _ => exact Nat.noConfusion h
    | [t], _, hT => exact (mem_filt _ c t L (mem_of_subl t [t] _ hT (List.Mem.head _))).2
    | _ :: _ :: _, h, _ => exact Nat.noConfusion (Nat.succ.inj h)
  | e + 1, col, hc, s, L, hA, hl => by
    have hI : ∀ T, SubL T [] → T.length = e + 1 → ∀ w w', w ∈ L → w' ∈ L → col (T ++ [w]) = col (T ++ [w']) :=
      fun T hT hlen => by
        rw [subl_nil_eq T hT] at hlen
        exact Nat.noConfusion hlen
    obtain ⟨seq, z, hsl, hsm, _, hsA, _, hout⟩ :=
      endH col C e hC hc (RD C e s) [] L hA (fun _ h => nomatch h) hI hl
    obtain ⟨M, c, hMm, hMA, hMl, hMc⟩ := ramseyD C hC e (fun T => col (T ++ [z])) (fun T => hc _) s seq hsA
      (Nat.le_of_eq hsl.symm)
    refine ⟨M, c, fun x hx => hsm x (hMm x hx), hMA, hMl, fun T hT hlen => ?_⟩
    obtain ⟨T0, x, eT, hT0⟩ := split_last (e + 1) T hlen
    have hTA : Asc T := asc_subl T M hMA hT
    rw [eT] at hTA hT
    have hxM : x ∈ M := mem_of_subl x _ M hT (mem_app_r x T0 [x] (List.Mem.head _))
    have hT0M : SubL T0 M := subl_of_mem T0 M hMA (asc_subl T0 (T0 ++ [x]) hTA (subl_app [x] T0 T0 (subl_nil T0)))
      (fun t ht => mem_of_subl t _ M hT (mem_app_l t T0 [x] ht))
    have hT0s : SubL T0 ([] ++ seq) := subl_of_mem T0 seq hsA (asc_subl T0 M hMA hT0M)
      (fun t ht => hMm t (mem_of_subl t T0 M hT0M ht))
    rw [eT, hout T0 x hT0s hT0 (hMm x hxM) (asc_snoc_lt x T0 hTA)]
    exact hMc T0 hT0M hT0

end LibAccRamseyD

#print axioms LibAccRamseyD.subl_nil_eq
#print axioms LibAccRamseyD.mem_of_subl
#print axioms LibAccRamseyD.asc_subl
#print axioms LibAccRamseyD.mem_cons_ne
#print axioms LibAccRamseyD.le_head
#print axioms LibAccRamseyD.subl_of_mem
#print axioms LibAccRamseyD.asc_snoc_lt
#print axioms LibAccRamseyD.split_last
#print axioms LibAccRamseyD.ramseyD
