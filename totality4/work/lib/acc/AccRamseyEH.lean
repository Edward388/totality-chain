/-
  lib/acc/AccRamseyEH.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 190 (wall W34b): the
  end-homogeneous (Erdős–Rado) sequence for colourings of (e+2)-element sets. Sets are ascending lists, col gives
  colours < C. Keeping a prefix P and candidates L on which col (T ++ [w]) does not depend on w ∈ L for every
  (e+1)-sublist T of P (invariant), each step takes the head v and keeps the candidates w with the most common base-C
  code of the colours col ((T' ++ [v]) ++ [w]) over the e-sublists T' of P (codeS, codeS_inj, class pigeonhole).
  Result (endH): s increasing vertices seq and a top vertex z such that col (T ++ [x]) = col (T ++ [z]) whenever
  x ∈ seq and T is an (e+1)-sublist of P ++ seq below x.
    codeS, bndH, app_assoc, subl_head_mem, subl_lt, pow_mono, codeS_lt, codeS_inj, endH
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubs
import lib.acc.AccRamsey3

namespace LibAccRamseyEH
open LibMod LibAccRamsey LibAccSubs LibAccRamsey3

/-- base-C code of col ((T ++ [v]) ++ [w]) over T in Ts. -/
def codeS (col : List Nat → Nat) (C v w : Nat) : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => col ((T ++ [v]) ++ [w]) + C * codeS col C v w Ts

def bndH (C : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | m, s + 1 => C ^ (2 ^ m) * bndH C (m + 1) s + 1

theorem app_assoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem subl_head_mem : ∀ (t : Nat) (T l : List Nat), SubL (t :: T) l → t ∈ l
  | _, _, [], h => False.elim h
  | t, T, a :: l, h => match h with
    | Or.inl ⟨hta, _⟩ => by rw [hta]; exact List.Mem.head _
    | Or.inr h2 => List.Mem.tail _ (subl_head_mem t T l h2)

/-- a sublist of P ++ v :: Q lying below v avoids v and Q. -/
theorem subl_lt (v : Nat) (Q : List Nat) (hQ : ∀ q, q ∈ Q → v < q) :
    ∀ (P T : List Nat), SubL T (P ++ v :: Q) → (∀ t, t ∈ T → t < v) → SubL T P
  | [], [], _, _ => trivial
  | [], t :: T, h, hT => by
    have h' : (t = v ∧ SubL T Q) ∨ SubL (t :: T) Q := h
    match h' with
    | Or.inl ⟨htv, _⟩ => exact absurd (hT t (List.Mem.head _)) (by rw [htv]; exact Nat.lt_irrefl v)
    | Or.inr h2 => exact absurd (Nat.lt_trans (hT t (List.Mem.head _)) (hQ t (subl_head_mem t T Q h2))) (Nat.lt_irrefl t)
  | _ :: _, [], _, _ => sn _
  | a :: P, t :: T, h, hT => by
    have h' : (t = a ∧ SubL T (P ++ v :: Q)) ∨ SubL (t :: T) (P ++ v :: Q) := h
    match h' with
    | Or.inl ⟨hta, h2⟩ => exact Or.inl ⟨hta, subl_lt v Q hQ P T h2 (fun t' ht' => hT t' (List.Mem.tail _ ht'))⟩
    | Or.inr h2 => exact Or.inr (subl_lt v Q hQ P (t :: T) h2 hT)

theorem pow_mono (C : Nat) (hC : 0 < C) (a b : Nat) (h : a ≤ b) : C ^ a ≤ C ^ b :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => by
    rw [← hk]
    exact go k
where
  go : ∀ k, C ^ a ≤ C ^ (a + k)
    | 0 => Nat.le_refl _
    | k + 1 => by
      show C ^ a ≤ C ^ (a + k) * C
      exact Nat.le_trans (go k) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hC))

theorem codeS_lt (col : List Nat → Nat) (C v w : Nat) (hc : ∀ T, col T < C) :
    ∀ Ts : List (List Nat), codeS col C v w Ts < C ^ Ts.length
  | [] => Nat.lt_succ_self 0
  | T :: Ts => by
    show col ((T ++ [v]) ++ [w]) + C * codeS col C v w Ts < C ^ Ts.length * C
    have h1 := hc ((T ++ [v]) ++ [w])
    have h2 := codeS_lt col C v w hc Ts
    rw [Nat.mul_comm (C ^ Ts.length)]
    have h3 : C * codeS col C v w Ts + C ≤ C * C ^ Ts.length := by
      have : C * codeS col C v w Ts + C = C * (codeS col C v w Ts + 1) := by
        generalize codeS col C v w Ts = q
        lib_nat
      rw [this]
      exact Nat.mul_le_mul_left C h2
    have h4 : col ((T ++ [v]) ++ [w]) + C * codeS col C v w Ts < C * codeS col C v w Ts + C := by
      rw [Nat.add_comm (col _)]
      exact Nat.add_lt_add_left h1 _
    exact Nat.lt_of_lt_of_le h4 h3

theorem codeS_inj (col : List Nat → Nat) (C v w w' : Nat) (hc : ∀ T, col T < C) :
    ∀ Ts : List (List Nat), codeS col C v w Ts = codeS col C v w' Ts → ∀ T, T ∈ Ts →
      col ((T ++ [v]) ++ [w]) = col ((T ++ [v]) ++ [w'])
  | [], _, _, h => nomatch h
  | T :: Ts, h, T', hT => by
    have h' : C * codeS col C v w Ts + col ((T ++ [v]) ++ [w]) = C * codeS col C v w' Ts + col ((T ++ [v]) ++ [w']) := by
      rw [Nat.add_comm, Nat.add_comm (C * codeS col C v w' Ts)]
      exact h
    have du := div_unique _ _ _ _ (hc _) (hc _) h'
    match T', hT with
    | _, List.Mem.head _ => exact du.2
    | T', List.Mem.tail _ h2 => exact codeS_inj col C v w w' hc Ts du.1 T' h2

/-- **End-homogeneous sequence** for (e+2)-sets. -/
theorem endH (col : List Nat → Nat) (C e : Nat) (hC : 0 < C) (hc : ∀ T, col T < C) :
    ∀ (s : Nat) (P L : List Nat), Asc L → (∀ u, u ∈ P → ∀ w, w ∈ L → u < w) →
    (∀ T, SubL T P → T.length = e + 1 → ∀ w w', w ∈ L → w' ∈ L → col (T ++ [w]) = col (T ++ [w'])) →
    bndH C P.length s ≤ L.length →
    ∃ seq : List Nat, ∃ z, seq.length = s ∧ (∀ x, x ∈ seq → x ∈ L) ∧ z ∈ L ∧ Asc seq ∧ (∀ x, x ∈ seq → x < z) ∧
      ∀ T x, SubL T (P ++ seq) → T.length = e + 1 → x ∈ seq → (∀ t, t ∈ T → t < x) → col (T ++ [x]) = col (T ++ [z])
  | 0, _, [], _, _, _, h => absurd h (Nat.not_succ_le_zero 0)
  | 0, _, z :: _, _, _, _, _ => ⟨[], z, rfl, (fun _ h => nomatch h), List.Mem.head _, trivial, (fun _ h => nomatch h),
      (fun _ _ _ _ h _ => nomatch h)⟩
  | s + 1, _, [], _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | s + 1, P, v :: R, hA, hPL, hI, hlen => by
    have hR : C ^ (2 ^ P.length) * bndH C (P.length + 1) s ≤ R.length := Nat.le_of_succ_le_succ hlen
    have hCm : 0 < C ^ (2 ^ P.length) := LibAccMod6Kummer.pw_pos C hC _
    let key : Nat → Nat := fun w => codeS col C v w (subs e P)
    have hkey : ∀ w, key w < C ^ (2 ^ P.length) := fun w =>
      Nat.lt_of_lt_of_le (codeS_lt col C v w hc (subs e P)) (pow_mono C hC _ _ (len_subs e P))
    obtain ⟨c, _, hcl⟩ := cls_ph key (C ^ (2 ^ P.length)) (bndH C (P.length + 1) s) hCm R (fun w _ => hkey w) hR
    let L' := filt key c R
    have hL'm : ∀ w, w ∈ L' → w ∈ R ∧ key w = c := fun w hw => mem_filt key c w R hw
    have hPL' : ∀ u, u ∈ P ++ [v] → ∀ w, w ∈ L' → u < w := fun u hu w hw =>
      match mem_app_or u P [v] hu with
      | Or.inl h => hPL u h w (List.Mem.tail _ (hL'm w hw).1)
      | Or.inr (List.Mem.head _) => hA.1 w (hL'm w hw).1
    have hI' : ∀ T, SubL T (P ++ [v]) → T.length = e + 1 → ∀ w w', w ∈ L' → w' ∈ L' →
        col (T ++ [w]) = col (T ++ [w']) := fun T hT hl w w' hw hw' => by
      match subl_snoc v T P hT with
      | Or.inl h => exact hI T h hl w w' (List.Mem.tail _ (hL'm w hw).1) (List.Mem.tail _ (hL'm w' hw').1)
      | Or.inr ⟨T', e1, h⟩ =>
        have hl' : T'.length = e := by
          rw [e1, len_app] at hl
          exact Nat.succ.inj hl
        rw [e1]
        exact codeS_inj col C v w w' hc (subs e P) ((hL'm w hw).2.trans (hL'm w' hw').2.symm) T'
          (mem_subs e P T' hl' h)
    have hlen' : bndH C (P ++ [v]).length s ≤ L'.length := by
      rw [len_app]
      exact hcl
    obtain ⟨seq, z, hl, hm, hz, hAs, hxz, hout⟩ := endH col C e hC hc s (P ++ [v]) L' (asc_filt key c R hA.2) hPL' hI' hlen'
    refine ⟨v :: seq, z, by rw [← hl]; rfl, fun x hx => ?_, List.Mem.tail _ (hL'm z hz).1,
      ⟨fun x hx => hA.1 x (hL'm x (hm x hx)).1, hAs⟩, fun x hx => ?_, fun T x hT hl1 hx hTx => ?_⟩
    · match x, hx with
      | _, List.Mem.head _ => exact List.Mem.head _
      | x, List.Mem.tail _ h => exact List.Mem.tail _ (hL'm x (hm x h)).1
    · match x, hx with
      | _, List.Mem.head _ => exact hA.1 z (hL'm z hz).1
      | x, List.Mem.tail _ h => exact hxz x h
    · have hT' : SubL T ((P ++ [v]) ++ seq) := by
        rw [app_assoc]
        exact hT
      match x, hx with
      | x, List.Mem.tail _ h => exact hout T x hT' hl1 h hTx
      | _, List.Mem.head _ =>
        have hseq : ∀ q, q ∈ seq → v < q := fun q hq => hA.1 q (hL'm q (hm q hq)).1
        have hTP : SubL T P := subl_lt v seq hseq P T hT hTx
        exact hI T hTP hl1 v z (List.Mem.head _) (List.Mem.tail _ (hL'm z hz).1)

end LibAccRamseyEH

#print axioms LibAccRamseyEH.app_assoc
#print axioms LibAccRamseyEH.subl_head_mem
#print axioms LibAccRamseyEH.subl_lt
#print axioms LibAccRamseyEH.pow_mono
#print axioms LibAccRamseyEH.codeS_lt
#print axioms LibAccRamseyEH.codeS_inj
#print axioms LibAccRamseyEH.endH
