/-
  lib/acc/AccRamsey3.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 162 (wall W34b): a
  constructive 3-uniform Ramsey (Erdős–Rado) sequence. For a triple colouring col3 with colours < C, a prefix P and
  an increasing candidate list L on which every earlier pair's colour is constant (Inv), if L is long enough
  (bnd C |P| s) there are s increasing vertices seq ⊆ L and a top vertex z ∈ L above them such that every triple
  u < v < x with x ∈ seq (u, v from P or seq) has col3 u v x = col3 u v z (ramsey3). Each step filters the
  candidates by the base-C code of the colours of (u, head, w) over u ∈ P (codeL, codeL_inj) with the class
  pigeonhole. With z fixed, the pair colouring (u, v) ↦ col3 u v z feeds the graph Ramsey sequence.
    codeL, bnd, codeL_lt, codeL_inj, ramsey3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDeg3Sym

namespace LibAccRamsey3
open LibMod LibAccRamsey

/-- base-C code of the colours col3 u v w over u in us. -/
def codeL (col3 : Nat → Nat → Nat → Nat) (C v w : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => col3 u v w + C * codeL col3 C v w us

def bnd (C : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | m, s + 1 => C ^ m * bnd C (m + 1) s + 1

theorem codeL_lt (col3 : Nat → Nat → Nat → Nat) (C v w : Nat) (hc : ∀ a b c, col3 a b c < C) :
    ∀ us : List Nat, codeL col3 C v w us < C ^ us.length
  | [] => Nat.lt_succ_self 0
  | u :: us => by
    show col3 u v w + C * codeL col3 C v w us < C ^ us.length * C
    have h1 := hc u v w
    have h2 := codeL_lt col3 C v w hc us
    have e : C ^ us.length * C = C * C ^ us.length := Nat.mul_comm _ _
    rw [e]
    have h3 : C * codeL col3 C v w us + C ≤ C * C ^ us.length := by
      have : C * codeL col3 C v w us + C = C * (codeL col3 C v w us + 1) := by
        generalize codeL col3 C v w us = q
        lib_nat
      rw [this]
      exact Nat.mul_le_mul_left C h2
    have h4 : col3 u v w + C * codeL col3 C v w us < C * codeL col3 C v w us + C := by
      rw [Nat.add_comm (col3 u v w)]
      exact Nat.add_lt_add_left h1 _
    exact Nat.lt_of_lt_of_le h4 h3

theorem codeL_inj (col3 : Nat → Nat → Nat → Nat) (C v w w' : Nat) (hc : ∀ a b c, col3 a b c < C) :
    ∀ us : List Nat, codeL col3 C v w us = codeL col3 C v w' us → ∀ u, u ∈ us → col3 u v w = col3 u v w'
  | [], _, _, h => nomatch h
  | u :: us, h, u', hu => by
    have h' : C * codeL col3 C v w us + col3 u v w = C * codeL col3 C v w' us + col3 u v w' := by
      rw [Nat.add_comm, Nat.add_comm (C * codeL col3 C v w' us)]
      exact h
    have du := div_unique _ _ _ _ (hc u v w) (hc u v w') h'
    match u', hu with
    | _, List.Mem.head _ => exact du.2
    | u', List.Mem.tail _ h2 => exact codeL_inj col3 C v w w' hc us du.1 u' h2

/-- **3-uniform Ramsey sequence.** -/
theorem ramsey3 (col3 : Nat → Nat → Nat → Nat) (C : Nat) (hC : 0 < C) (hc : ∀ a b c, col3 a b c < C) :
    ∀ (s : Nat) (P L : List Nat), Asc L → (∀ u, u ∈ P → ∀ w, w ∈ L → u < w) →
    (∀ u v, u ∈ P → v ∈ P → u < v → ∀ w w', w ∈ L → w' ∈ L → col3 u v w = col3 u v w') →
    bnd C P.length s ≤ L.length →
    ∃ seq : List Nat, ∃ z, seq.length = s ∧ (∀ x, x ∈ seq → x ∈ L) ∧ z ∈ L ∧ Asc seq ∧ (∀ x, x ∈ seq → x < z) ∧
      ∀ u v x, (u ∈ P ∨ u ∈ seq) → (v ∈ P ∨ v ∈ seq) → x ∈ seq → u < v → v < x → col3 u v x = col3 u v z
  | 0, _, [], _, _, _, h => absurd h (Nat.not_succ_le_zero 0)
  | 0, _, z :: _, _, _, _, _ => ⟨[], z, rfl, (fun _ h => nomatch h), List.Mem.head _, trivial, (fun _ h => nomatch h),
      (fun _ _ _ _ _ h => nomatch h)⟩
  | s + 1, _, [], _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | s + 1, P, v :: R, hA, hPL, hI, hlen => by
    have hR : C ^ P.length * bnd C (P.length + 1) s ≤ R.length := Nat.le_of_succ_le_succ hlen
    have hCm : 0 < C ^ P.length := LibAccMod6Kummer.pw_pos C hC _
    obtain ⟨c, _, hcl⟩ := cls_ph (fun w => codeL col3 C v w P) (C ^ P.length) (bnd C (P.length + 1) s) hCm R
      (fun w _ => codeL_lt col3 C v w hc P) hR
    let L' := filt (fun w => codeL col3 C v w P) c R
    have hL'm : ∀ w, w ∈ L' → w ∈ R ∧ codeL col3 C v w P = c := fun w hw => mem_filt _ c w R hw
    have hPL' : ∀ u, u ∈ v :: P → ∀ w, w ∈ L' → u < w := fun u hu w hw => match u, hu with
      | _, List.Mem.head _ => hA.1 w (hL'm w hw).1
      | u, List.Mem.tail _ h => hPL u h w (List.Mem.tail _ (hL'm w hw).1)
    have hI' : ∀ u v', u ∈ v :: P → v' ∈ v :: P → u < v' → ∀ w w', w ∈ L' → w' ∈ L' →
        col3 u v' w = col3 u v' w' := fun u v' hu hv' huv w w' hw hw' => by
      match u, hu, v', hv' with
      | _, List.Mem.head _, _, List.Mem.head _ => exact absurd huv (Nat.lt_irrefl _)
      | _, List.Mem.head _, v', List.Mem.tail _ h =>
        exact absurd (Nat.lt_trans huv (hPL v' h v (List.Mem.head _))) (Nat.lt_irrefl _)
      | u, List.Mem.tail _ h, _, List.Mem.head _ =>
        exact codeL_inj col3 C v w w' hc P ((hL'm w hw).2.trans (hL'm w' hw').2.symm) u h
      | u, List.Mem.tail _ h, v', List.Mem.tail _ h' =>
        exact hI u v' h h' huv w w' (List.Mem.tail _ (hL'm w hw).1) (List.Mem.tail _ (hL'm w' hw').1)
    obtain ⟨seq, z, hl, hm, hz, hAs, hxz, hout⟩ := ramsey3 col3 C hC hc s (v :: P) L' (asc_filt _ c R hA.2) hPL' hI' hcl
    refine ⟨v :: seq, z, by rw [← hl]; rfl, fun x hx => ?_, List.Mem.tail _ (hL'm z hz).1,
      ⟨fun x hx => hA.1 x (hL'm x (hm x hx)).1, hAs⟩, fun x hx => ?_, fun u v' x hu hv' hx huv hvx => ?_⟩
    · match x, hx with
      | _, List.Mem.head _ => exact List.Mem.head _
      | x, List.Mem.tail _ h => exact List.Mem.tail _ (hL'm x (hm x h)).1
    · match x, hx with
      | _, List.Mem.head _ => exact hA.1 z (hL'm z hz).1
      | x, List.Mem.tail _ h => exact hxz x h
    · have conv : ∀ y, (y ∈ P ∨ y ∈ v :: seq) → (y ∈ v :: P ∨ y ∈ seq) := fun y hy => match hy with
        | Or.inl h => Or.inl (List.Mem.tail _ h)
        | Or.inr (List.Mem.head _) => Or.inl (List.Mem.head _)
        | Or.inr (List.Mem.tail _ h) => Or.inr h
      match x, hx with
      | x, List.Mem.tail _ h => exact hout u v' x (conv u hu) (conv v' hv') h huv hvx
      | _, List.Mem.head _ =>
        have inP : ∀ y, (y ∈ P ∨ y ∈ v :: seq) → y < v → y ∈ P := fun y hy hyv => match hy with
          | Or.inl h => h
          | Or.inr (List.Mem.head _) => absurd hyv (Nat.lt_irrefl _)
          | Or.inr (List.Mem.tail _ h) =>
            absurd (Nat.lt_trans hyv (hA.1 y (hL'm y (hm y h)).1)) (Nat.lt_irrefl _)
        exact hI u v' (inP u hu (Nat.lt_trans huv hvx)) (inP v' hv' hvx) huv v z (List.Mem.head _)
          (List.Mem.tail _ (hL'm z hz).1)

end LibAccRamsey3

#print axioms LibAccRamsey3.codeL_lt
#print axioms LibAccRamsey3.codeL_inj
#print axioms LibAccRamsey3.ramsey3
