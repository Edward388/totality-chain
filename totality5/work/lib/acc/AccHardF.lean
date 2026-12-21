/-
  lib/acc/AccHardF.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, step H1): the hard
  function as an explicit Lean function. checkFar T tests by brute force that T agrees with every table of the class
  (decodings of words of length W) in fewer than K places; extB p tests whether some completion of p of length 2^q passes
  checkFar; hardTab = srch extB (2^q) [] is the table found by prefix search and hardF = lookT (cube q) hardTab. Under the
  counting condition of hard_exists, hardF agrees with every formula with moduli ≤ M and code length ≤ W in fewer than K
  places (hardF_far). Any decision procedure equal to extB pointwise (e.g. one supplied by a hypothesis of the
  surrounding chain) computes the same table.
    allL, all_true, all_mem, ltB, ltB_true, checkFar, check_spec, check_of, subOf, extB, ext_sound, ext_comp,
    far_to_hard, hardTab, hardF, hardF_far
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPrefixSearch

namespace LibAccHardF
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccAFCode LibAccTailCount LibAccHardExists
open LibAccPrefixSearch LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit

def allL {A : Type} (p : A → Bool) : List A → Bool
  | [] => true
  | a :: l => p a && allL p l

theorem all_mem {A : Type} (p : A → Bool) : ∀ (l : List A), allL p l = true → ∀ a, a ∈ l → p a = true
  | [], _, _, h => nomatch h
  | b :: l, h, a, ha => by
    have h' : (p b && allL p l) = true := h
    cases hb : p b with
    | false => rw [hb] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hb] at h'
      cases ha with
      | head => exact hb
      | tail _ h2 => exact all_mem p l h' a h2

theorem all_true {A : Type} (p : A → Bool) : ∀ (l : List A), (∀ a, a ∈ l → p a = true) → allL p l = true
  | [], _ => rfl
  | b :: l, h => by
    show (p b && allL p l) = true
    rw [h b (List.Mem.head _), all_true p l (fun a ha => h a (List.Mem.tail _ ha))]; rfl

theorem anyB_ex {A : Type} (p : A → Bool) : ∀ l : List A, anyB p l = true → ∃ a, a ∈ l ∧ p a = true
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    cases hb : p b with
    | true => exact ⟨b, List.Mem.head _, hb⟩
    | false =>
      have h' : (p b || anyB p l) = true := h
      rw [hb] at h'
      match anyB_ex p l h' with
      | ⟨a, ha, hp⟩ => exact ⟨a, List.Mem.tail _ ha, hp⟩

def ltB (a b : Nat) : Bool := match Nat.decLt a b with
  | isTrue _ => true
  | isFalse _ => false

theorem ltB_true (a b : Nat) (h : ltB a b = true) : a < b := by
  unfold ltB at h
  cases hd : Nat.decLt a b with
  | isTrue hh => exact hh
  | isFalse _ => rw [hd] at h; exact Bool.noConfusion h

theorem ltB_of (a b : Nat) (h : a < b) : ltB a b = true := by
  unfold ltB
  cases Nat.decLt a b with
  | isTrue _ => rfl
  | isFalse hh => exact absurd h hh

variable (q M W K : Nat)

def Gs : List (List Bool) := mapL (ttW q W) (wordsN (q + 1 + M + 5) W)

def checkFar (T : List Bool) : Bool := allL (fun G => ltB (agrT G T) K) (Gs q M W)

theorem check_spec (T : List Bool) (h : checkFar q M W K T = true) : ∀ G, G ∈ Gs q M W → agrT G T < K :=
  fun G hG => ltB_true _ _ (all_mem _ _ h G hG)

theorem check_of (T : List Bool) (h : ∀ G, G ∈ Gs q M W → agrT G T < K) : checkFar q M W K T = true :=
  all_true _ _ (fun G hG => ltB_of _ _ (h G hG))

theorem subOf : ∀ (a k : Nat), (a + k) - a = k
  | 0, k => Nat.zero_add k
  | a + 1, k => by
    show (a + 1 + k) - (a + 1) = k
    rw [show a + 1 + k = (a + k) + 1 by lib_nat, succ_sub_succ_n]
    exact subOf a k
where
  succ_sub_succ_n (x y : Nat) : (x + 1) - (y + 1) = x - y := LibAccNWView.succ_sub_succ' x y

def extB (N : Nat) (p : List Bool) : Bool := match Nat.decLe p.length N with
  | isTrue _ => anyB (fun s => checkFar q M W K (p ++ s)) (cube (N - p.length))
  | isFalse _ => false

theorem ext_sound (N : Nat) (p : List Bool) (h : extB q M W K N p = true) :
    ∃ s, (p ++ s).length = N ∧ (fun T => ∀ G, G ∈ Gs q M W → agrT G T < K) (p ++ s) := by
  unfold extB at h
  cases hd : Nat.decLe p.length N with
  | isFalse _ => rw [hd] at h; exact Bool.noConfusion h
  | isTrue hle =>
    rw [hd] at h
    match anyB_ex _ _ h with
    | ⟨s, hs, hc⟩ =>
      refine ⟨s, ?_, check_spec q M W K _ hc⟩
      match Nat.le.dest hle with
      | ⟨k, hk⟩ =>
        have hsl : s.length = k := (mem_len_cube' _ s hs).trans (hk ▸ subOf p.length k)
        exact (LibAccCodeCost.len_app p s).trans ((congrArg _ hsl).trans hk)

theorem ext_comp (N : Nat) (p s : List Bool) (hl : (p ++ s).length = N)
    (hP : (fun T => ∀ G, G ∈ Gs q M W → agrT G T < K) (p ++ s)) : extB q M W K N p = true := by
  have hl' : p.length + s.length = N := (LibAccCodeCost.len_app p s).symm.trans hl
  unfold extB
  cases hd : Nat.decLe p.length N with
  | isFalse h => exact absurd (hl' ▸ Nat.le_add_right _ _) h
  | isTrue _ =>
    have hsub : N - p.length = s.length := hl' ▸ subOf p.length s.length
    exact LibAccScan.anyB_true _ _ s (hsub ▸ LibAccScan.mem_cube_of_len _ s rfl) (check_of q M W K _ hP)

/-- A far table gives a function far from every formula of the class. -/
theorem far_to_hard (T : List Bool) (hTl : T.length = 2 ^ q) (hfar : ∀ G, G ∈ Gs q M W → agrT G T < K) :
    ∀ F : AF, ModLe M F → 3 * szA F + lvA F ≤ W →
      cntT (fun y => beq' (evA (asgB y) F) (lookT (cube q) T y)) (cube q) < K := by
  intro F hM hW
  have hTl' : T.length = (cube q).length := hTl.trans (len_cube q).symm
  have hT' : mapL (lookT (cube q) T) (cube q) = T := map_look' (cube q) T (LibAccConcatPos.nd_cube q) hTl'
  have hW' : (encA (clampA q F)).length ≤ W := by
    have := len_enc (clampA q F)
    rw [sz_clamp, lv_clamp] at this
    exact Nat.le_trans this hW
  match Nat.le.dest hW' with
  | ⟨k, hk⟩ =>
    have hw : encA (clampA q F) ++ zerosN k ∈ wordsN (q + 1 + M + 5) W :=
      mem_words _ W _ ((LibAccCodeCost.len_app _ _).trans ((congrArg _ (len_zeros k)).trans hk))
        (tok_app _ _ _ (tok_enc (q + 1) M _ (var_clamp q F) (mod_clamp q M F hM))
          (tok_zeros _ (Nat.succ_pos _) k))
    have hdec : ttW q W (encA (clampA q F) ++ zerosN k) = tabA q (clampA q F) := by
      unfold ttW
      rw [dec_enc (clampA q F) W (zerosN k) hW']
    have hmem : tabA q (clampA q F) ∈ Gs q M W := hdec ▸ mem_mapL _ _ _ hw
    have h1 := hfar _ hmem
    have e1 : agrT (tabA q (clampA q F)) T = cntT (fun y => beq' (evA (asgB y) (clampA q F)) (lookT (cube q) T y)) (cube q) := by
      show agrT (mapL (fun y => evA (asgB y) (clampA q F)) (cube q)) T = _
      conv => lhs; rw [← hT']
      exact agr_map _ _ _
    have e2 : cntT (fun y => beq' (evA (asgB y) (clampA q F)) (lookT (cube q) T y)) (cube q) =
        cntT (fun y => beq' (evA (asgB y) F) (lookT (cube q) T y)) (cube q) :=
      LibAccPrgLink.cnt_congr q _ _ (fun y hy => by rw [ev_clamp q y hy F])
    rw [e1, e2] at h1
    exact h1

def hardTab : List Bool := srch (extB q M W K (2 ^ q)) (2 ^ q) []

def hardF : List Bool → Bool := lookT (cube q) (hardTab q M W K)

/-- **The explicit hard function.** -/
theorem hardF_far (J a b : Nat) (hab : a ≤ b) (hKJ : K + J = 2 ^ q)
    (hsmall : (q + 1 + M + 5) ^ W * (a + b) ^ (2 ^ q) < 2 ^ (2 ^ q) * (b ^ K * a ^ J)) :
    ∀ F : AF, ModLe M F → 3 * szA F + lvA F ≤ W →
      cntT (fun y => beq' (evA (asgB y) F) (hardF q M W K y)) (cube q) < K := by
  have hG : ∀ G, G ∈ Gs q M W → G.length = 2 ^ q := by
    intro G hG
    have aux : ∀ ws : List (List Nat), ∀ G, G ∈ mapL (ttW q W) ws → G.length = 2 ^ q := by
      intro ws
      induction ws with
      | nil => intro G h; exact nomatch h
      | cons w ws ih =>
        intro G h
        cases h with
        | head =>
          show (ttW q W w).length = 2 ^ q
          unfold ttW
          cases decA W w with
          | none => exact (len_mapL _ _).trans (len_cube q)
          | some p => exact (len_mapL _ _).trans (len_cube q)
        | tail _ h2 => exact ih G h2
    exact aux _ G hG
  have hlen : (Gs q M W).length = (q + 1 + M + 5) ^ W := (len_mapL _ _).trans (len_words _ W)
  match far_exists a b hab (2 ^ q) K J hKJ _ hG (hlen.symm ▸ hsmall) with
  | ⟨T, hT, hfar⟩ =>
    have he : extB q M W K (2 ^ q) [] = true :=
      ext_comp q M W K (2 ^ q) [] T (mem_len_cube' _ T hT) hfar
    have hP := srch_spec (fun T => ∀ G, G ∈ Gs q M W → agrT G T < K) (2 ^ q) (extB q M W K (2 ^ q))
      (ext_sound q M W K (2 ^ q)) (ext_comp q M W K (2 ^ q)) (2 ^ q) [] (Nat.zero_add _) he
    have hl : (hardTab q M W K).length = 2 ^ q := (srch_len _ (2 ^ q) []).trans (Nat.zero_add _)
    exact far_to_hard q M W K (hardTab q M W K) hl hP

end LibAccHardF

#print axioms LibAccHardF.all_mem
#print axioms LibAccHardF.all_true
#print axioms LibAccHardF.anyB_ex
#print axioms LibAccHardF.ltB_true
#print axioms LibAccHardF.ltB_of
#print axioms LibAccHardF.check_spec
#print axioms LibAccHardF.check_of
#print axioms LibAccHardF.subOf
#print axioms LibAccHardF.ext_sound
#print axioms LibAccHardF.ext_comp
#print axioms LibAccHardF.far_to_hard
#print axioms LibAccHardF.hardF_far
