/-
  lib/acc/AccHardExists.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, step H2):
  the hardness hypothesis of the seed scan is not vacuous. Every formula (variables clamped to ≤ q, which does not
  change its values on q-bit inputs) of code length ≤ W with moduli ≤ M is the decoding of a word of length W over
  q + M + 6 letters; so at most (q+M+6)^W truth tables occur, and far_exists gives a table — hence a function f on q
  bits — agreeing with each of them in fewer than K places once (q+M+6)^W·(a+b)^(2^q) < 2^(2^q)·b^K·a^J. The function is
  found by finite search over tables (no choice principle).
    projB_ge, clampA, ev_clamp, sz_clamp, lv_clamp, mod_clamp, var_clamp
    digits, wordsN, mem_words, len_words, tabA, ttW, lookT, map_look, agr_map
    hard_exists
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAFCode

namespace LibAccHardExists
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccAFCode LibAccTailCount LibAccEwDegOps
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccNWPolys LibAccPrgNextBit

theorem projB_ge : ∀ (y : List Bool) (i : Nat), y.length ≤ i → projB i y = false
  | [], i, _ => by cases i <;> rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: y, i + 1, h => projB_ge y i (Nat.le_of_succ_le_succ h)

def clampV (q i : Nat) : Nat := match Nat.decLt i q with
  | isTrue _ => i
  | isFalse _ => q

mutual
def clampA (q : Nat) : AF → AF
  | .var i => .var (clampV q i)
  | .neg f => .neg (clampA q f)
  | .andG l => .andG (clampL q l)
  | .orG l => .orG (clampL q l)
  | .modG m l => .modG m (clampL q l)
def clampL (q : Nat) : AFL → AFL
  | .nil => .nil
  | .cons f l => .cons (clampA q f) (clampL q l)
end

theorem ev_clampV (q : Nat) (y : List Bool) (hy : y.length = q) (i : Nat) : asgB y (clampV q i) = asgB y i := by
  unfold clampV
  cases Nat.decLt i q with
  | isTrue _ => rfl
  | isFalse h =>
    show projB q y = projB i y
    rw [projB_ge y q (Nat.le_of_eq hy), projB_ge y i (hy ▸ Nat.ge_of_not_lt h)]

theorem clamp_sub (q : Nat) : ∀ F : AF, clampA q F = subA (fun i => .var (clampV q i)) F := by
  intro F
  exact go F
where
  go : ∀ F : AF, clampA q F = subA (fun i => .var (clampV q i)) F
    | .var _ => rfl
    | .neg f => congrArg AF.neg (go f)
    | .andG l => congrArg AF.andG (goL l)
    | .orG l => congrArg AF.orG (goL l)
    | .modG m l => congrArg (AF.modG m) (goL l)
  goL : ∀ l : AFL, clampL q l = subL (fun i => .var (clampV q i)) l
    | .nil => rfl
    | .cons f l => by
      show AFL.cons (clampA q f) (clampL q l) = AFL.cons (subA _ f) (subL _ l)
      rw [go f, goL l]

theorem ev_clamp (q : Nat) (y : List Bool) (hy : y.length = q) (F : AF) :
    evA (asgB y) (clampA q F) = evA (asgB y) F := by
  rw [clamp_sub, ev_sub]
  exact LibAccNWAssemble.ev_congr _ _ (fun i => ev_clampV q y hy i) F

mutual
theorem sz_clamp (q : Nat) : ∀ F : AF, szA (clampA q F) = szA F
  | .var _ => rfl
  | .neg f => congrArg (· + 1) (sz_clamp q f)
  | .andG l => congrArg (· + 1) (szL_clamp q l)
  | .orG l => congrArg (· + 1) (szL_clamp q l)
  | .modG _ l => congrArg (· + 1) (szL_clamp q l)
theorem szL_clamp (q : Nat) : ∀ l : AFL, szL (clampL q l) = szL l
  | .nil => rfl
  | .cons f l => by
    show szA (clampA q f) + szL (clampL q l) = szA f + szL l
    rw [sz_clamp q f, szL_clamp q l]
end

mutual
theorem lv_clamp (q : Nat) : ∀ F : AF, lvA (clampA q F) = lvA F
  | .var _ => rfl
  | .neg f => lv_clamp q f
  | .andG l => lvL_clamp q l
  | .orG l => lvL_clamp q l
  | .modG _ l => lvL_clamp q l
theorem lvL_clamp (q : Nat) : ∀ l : AFL, lvL (clampL q l) = lvL l
  | .nil => rfl
  | .cons f l => by
    show lvA (clampA q f) + lvL (clampL q l) = lvA f + lvL l
    rw [lv_clamp q f, lvL_clamp q l]
end

mutual
theorem mod_clamp (q M : Nat) : ∀ F : AF, ModLe M F → ModLe M (clampA q F)
  | .var _, _ => trivial
  | .neg f, h => mod_clamp q M f h
  | .andG l, h => modL_clamp q M l h
  | .orG l, h => modL_clamp q M l h
  | .modG _ l, h => ⟨h.1, modL_clamp q M l h.2⟩
theorem modL_clamp (q M : Nat) : ∀ l : AFL, ModLeL M l → ModLeL M (clampL q l)
  | .nil, _ => trivial
  | .cons f l, h => ⟨mod_clamp q M f h.1, modL_clamp q M l h.2⟩
end

theorem clampV_lt (q i : Nat) : clampV q i < q + 1 := by
  unfold clampV
  cases Nat.decLt i q with
  | isTrue h => exact Nat.lt_succ_of_lt h
  | isFalse _ => exact Nat.lt_succ_self q

mutual
theorem var_clamp (q : Nat) : ∀ F : AF, VarB (q + 1) (clampA q F)
  | .var i => clampV_lt q i
  | .neg f => var_clamp q f
  | .andG l => varL_clamp q l
  | .orG l => varL_clamp q l
  | .modG _ l => varL_clamp q l
theorem varL_clamp (q : Nat) : ∀ l : AFL, VarBL (q + 1) (clampL q l)
  | .nil => trivial
  | .cons f l => ⟨var_clamp q f, varL_clamp q l⟩
end

def digits : Nat → List Nat
  | 0 => []
  | T + 1 => T :: digits T

theorem mem_digits : ∀ (T t : Nat), t < T → t ∈ digits T
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | T + 1, t, h => by
    cases Nat.decEq t T with
    | isTrue e => rw [e]; exact List.Mem.head _
    | isFalse ne => exact List.Mem.tail _ (mem_digits T t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne))

theorem len_digits : ∀ T, (digits T).length = T
  | 0 => rfl
  | T + 1 => congrArg (· + 1) (len_digits T)

def consN (t : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | w :: ws => (t :: w) :: consN t ws

def catL (f : Nat → List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | t :: ts => f t ++ catL f ts

def wordsN (T : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | W + 1 => catL (fun t => consN t (wordsN T W)) (digits T)

theorem len_consN (t : Nat) : ∀ ws : List (List Nat), (consN t ws).length = ws.length
  | [] => rfl
  | _ :: ws => congrArg (· + 1) (len_consN t ws)

theorem len_catL (f : Nat → List (List Nat)) (c : Nat) (hf : ∀ t, (f t).length = c) :
    ∀ ts : List Nat, (catL f ts).length = ts.length * c
  | [] => (Nat.zero_mul c).symm
  | t :: ts => by
    show (f t ++ catL f ts).length = (ts.length + 1) * c
    rw [LibAccCodeCost.len_app, hf t, len_catL f c hf ts, Nat.succ_mul, Nat.add_comm]

theorem len_words (T : Nat) : ∀ W, (wordsN T W).length = T ^ W
  | 0 => rfl
  | W + 1 => by
    show (catL (fun t => consN t (wordsN T W)) (digits T)).length = T ^ W * T
    rw [len_catL _ (T ^ W) (fun t => (len_consN t _).trans (len_words T W)), len_digits, Nat.mul_comm]

theorem mem_consN (t : Nat) (w : List Nat) : ∀ ws : List (List Nat), w ∈ ws → (t :: w) ∈ consN t ws
  | [], h => nomatch h
  | _ :: ws, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_consN t w ws h2)

theorem mem_catL (f : Nat → List (List Nat)) (w : List Nat) (t : Nat) (hw : w ∈ f t) :
    ∀ ts : List Nat, t ∈ ts → w ∈ catL f ts
  | [], h => nomatch h
  | s :: ts, h => by
    show w ∈ f s ++ catL f ts
    cases h with
    | head => exact LibAccNWPolys.mem_app_l _ _ _ hw
    | tail _ h2 => exact LibAccNWPolys.mem_app_r _ _ _ (mem_catL f w t hw ts h2)

theorem mem_words (T : Nat) : ∀ (W : Nat) (w : List Nat), w.length = W → TokLt T w → w ∈ wordsN T W
  | 0, [], _, _ => List.Mem.head _
  | 0, _ :: _, h, _ => Nat.noConfusion h
  | _ + 1, [], h, _ => Nat.noConfusion h
  | W + 1, t :: w, h, ht =>
    mem_catL _ _ t (mem_consN t w _ (mem_words T W w (Nat.succ.inj h) (fun s hs => ht s (List.Mem.tail _ hs))))
      _ (mem_digits T t (ht t (List.Mem.head _)))

def zerosN : Nat → List Nat
  | 0 => []
  | k + 1 => 0 :: zerosN k

theorem len_zeros : ∀ k, (zerosN k).length = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (len_zeros k)

theorem tok_zeros (T : Nat) (hT : 0 < T) : ∀ k, TokLt T (zerosN k)
  | 0 => fun _ h => nomatch h
  | k + 1 => tok_cons T 0 _ hT (tok_zeros T hT k)

def mapL {A B : Type} (g : A → B) : List A → List B
  | [] => []
  | a :: l => g a :: mapL g l

theorem len_mapL {A B : Type} (g : A → B) : ∀ l : List A, (mapL g l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mapL g l)

theorem mem_mapL {A B : Type} (g : A → B) (a : A) : ∀ l : List A, a ∈ l → g a ∈ mapL g l
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_mapL g a l h2)

def tabA (q : Nat) (F : AF) : List Bool := mapL (fun y => evA (asgB y) F) (cube q)

def ttW (q W : Nat) (w : List Nat) : List Bool := match decA W w with
  | some (F, _) => tabA q F
  | none => tabA q (.var 0)

def lookT : List (List Bool) → List Bool → List Bool → Bool
  | [], _, _ => false
  | _ :: _, [], _ => false
  | c :: cs, t :: ts, y => match LibAccDnfLook.eqW c y with
    | true => t
    | false => lookT cs ts y

theorem look_other (cs : List (List Bool)) (ts : List Bool) (c : List Bool) (t : Bool) (y : List Bool) (hne : y ≠ c) :
    lookT (c :: cs) (t :: ts) y = lookT cs ts y := by
  show (match LibAccDnfLook.eqW c y with | true => t | false => lookT cs ts y) = _
  cases he : LibAccDnfLook.eqW c y with
  | true => exact absurd (LibAccDnfLook.eqW_eq c y he).symm hne
  | false => rfl

theorem map_look' : ∀ (L : List (List Bool)) (T : List Bool), Nd L → T.length = L.length →
    mapL (lookT L T) L = T
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | c :: cs, t :: ts, ⟨hc, hn⟩, h => by
    show lookT (c :: cs) (t :: ts) c :: mapL (lookT (c :: cs) (t :: ts)) cs = t :: ts
    have h1 : lookT (c :: cs) (t :: ts) c = t := by
      show (match LibAccDnfLook.eqW c c with | true => t | false => lookT cs ts c) = t
      rw [LibAccDnfLook.eqW_refl]
    have h2 : mapL (lookT (c :: cs) (t :: ts)) cs = mapL (lookT cs ts) cs := by
      have : ∀ l : List (List Bool), (∀ y, y ∈ l → y ≠ c) → mapL (lookT (c :: cs) (t :: ts)) l = mapL (lookT cs ts) l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons y l ih =>
          intro hl
          show lookT (c :: cs) (t :: ts) y :: mapL _ l = lookT cs ts y :: mapL _ l
          rw [look_other cs ts c t y (hl y (List.Mem.head _)), ih (fun z hz => hl z (List.Mem.tail _ hz))]
      exact this cs hc
    rw [h1, h2, map_look' cs ts hn (Nat.succ.inj h)]

theorem agr_map (g f : List Bool → Bool) : ∀ L : List (List Bool),
    agrT (mapL g L) (mapL f L) = cntT (fun y => beq' (g y) (f y)) L
  | [] => rfl
  | y :: L => by
    show agrT (mapL g L) (mapL f L) + (match xor (f y) (g y) with | false => 1 | true => 0) =
      cntT (fun y => beq' (g y) (f y)) L + (match beq' (g y) (f y) with | true => 1 | false => 0)
    rw [agr_map g f L]
    cases g y <;> cases f y <;> rfl

/-- **Non-vacuity of the hardness hypothesis: a function on q bits far from every formula of the class.** -/
theorem hard_exists (q M W K J a b : Nat) (hab : a ≤ b) (hKJ : K + J = 2 ^ q)
    (hsmall : (q + 1 + M + 5) ^ W * (a + b) ^ (2 ^ q) < 2 ^ (2 ^ q) * (b ^ K * a ^ J)) :
    ∃ f : List Bool → Bool, ∀ F : AF, ModLe M F → 3 * szA F + lvA F ≤ W →
      cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube q) < K := by
  have hG : ∀ G, G ∈ mapL (ttW q W) (wordsN (q + 1 + M + 5) W) → G.length = 2 ^ q := by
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
  have hlen : (mapL (ttW q W) (wordsN (q + 1 + M + 5) W)).length = (q + 1 + M + 5) ^ W :=
    (len_mapL _ _).trans (len_words _ W)
  match far_exists a b hab (2 ^ q) K J hKJ _ hG (hlen.symm ▸ hsmall) with
  | ⟨T, hT, hfar⟩ =>
    have hTl : T.length = (cube q).length := (mem_len_cube' _ T hT).trans (len_cube q).symm
    refine ⟨lookT (cube q) T, fun F hM hW => ?_⟩
    have hT' : mapL (lookT (cube q) T) (cube q) = T := map_look' (cube q) T (LibAccConcatPos.nd_cube q) hTl
    have hC : ∀ y, y ∈ cube q → evA (asgB y) (clampA q F) = evA (asgB y) F := fun y hy =>
      ev_clamp q y (mem_len_cube' q y hy) F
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
      have hmem : tabA q (clampA q F) ∈ mapL (ttW q W) (wordsN (q + 1 + M + 5) W) :=
        hdec ▸ mem_mapL _ _ _ hw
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

end LibAccHardExists

#print axioms LibAccHardExists.projB_ge
#print axioms LibAccHardExists.ev_clampV
#print axioms LibAccHardExists.clamp_sub
#print axioms LibAccHardExists.ev_clamp
#print axioms LibAccHardExists.sz_clamp
#print axioms LibAccHardExists.szL_clamp
#print axioms LibAccHardExists.lv_clamp
#print axioms LibAccHardExists.lvL_clamp
#print axioms LibAccHardExists.mod_clamp
#print axioms LibAccHardExists.modL_clamp
#print axioms LibAccHardExists.clampV_lt
#print axioms LibAccHardExists.var_clamp
#print axioms LibAccHardExists.varL_clamp
#print axioms LibAccHardExists.mem_digits
#print axioms LibAccHardExists.len_digits
#print axioms LibAccHardExists.len_consN
#print axioms LibAccHardExists.len_catL
#print axioms LibAccHardExists.len_words
#print axioms LibAccHardExists.mem_consN
#print axioms LibAccHardExists.mem_catL
#print axioms LibAccHardExists.mem_words
#print axioms LibAccHardExists.len_zeros
#print axioms LibAccHardExists.tok_zeros
#print axioms LibAccHardExists.len_mapL
#print axioms LibAccHardExists.mem_mapL
#print axioms LibAccHardExists.look_other
#print axioms LibAccHardExists.map_look'
#print axioms LibAccHardExists.agr_map
#print axioms LibAccHardExists.hard_exists
