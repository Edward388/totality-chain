/-
  lib/acc/AccSig3Bin.lean — T46 shared library, P vs NP cell 5' (combination C3c of work/PNP_MAG.md): Sigma_3-SAT with
  fixed-width binary indices, and the unconditional ACC0 formula lower bound for it.
  Instances: a CNF over literals (s, (tag, i)) (AccCoEdCnf.Lit). Tag 0 = block X (exists), tag 1 = block Y (for all),
  tag t + 2 = block Z (exists) with variable (t, i). Sig3True f := ∃ αX, ∀ αY, ∃ αZ, the CNF holds.
  Encoding: encSig3 W f = 1^W 0 ++ encCnfB W f (AccBinCnf); well-formed (WF W f) when every tag and index is < 2^W.
  Sig3Lang y := ∃ W f, WF W f ∧ y = encSig3 W f ∧ Sig3True f.
    enc_inj     encSig3 is injective on well-formed instances (so Sig3Lang is a well-defined language)
    sat_sig3    Sig3True (shiftF f) ↔ f satisfiable (SAT is the case with X, Y empty: tags shifted by 2)
    len_sig3    |encSig3 W (shiftF f)| = W + 1 + |encCnfB W f|: the SAT → Sigma_3-SAT map costs W + 1 = O(log n) bits
    sig3_lb     every ACC0 formula g for a language L deciding Sig3Lang, reading the m encoding bits of the
                non-distinctness instances, satisfies 2^(w·K·(K+1)) ≤ 4^(K+1)·(2·(nodes g + 1) + 5)^(3·leaves g):
                with m = Θ(n log n) (AccBinLen), Sigma_3-SAT needs ACC0 formulas with m^(2−o(1)) leaves
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofTwo

namespace LibAccSig3Bin
open Found.Pnp815 LibAccNechAF LibAccNechCount LibAccNechED LibAccNechProj LibAccCoEdCnf LibAccBinCnf LibAccSatLb

def comb (a b : Nat → Bool) (c : Nat × Nat → Bool) (v : Nat × Nat) : Bool :=
  match v.1 with
  | 0 => a v.2
  | 1 => b v.2
  | t + 2 => c (t, v.2)

def Sig3True (f : List (List Lit)) : Prop :=
  ∃ a : Nat → Bool, ∀ b : Nat → Bool, ∃ c : Nat × Nat → Bool, cnfT (comb a b c) f = true

def hdr : Nat → List Bool
  | 0 => [false]
  | W + 1 => true :: hdr W

def encSig3 (W : Nat) (f : List (List Lit)) : List Bool := hdr W ++ encCnfB W f

def AllF (P : Lit → Prop) (f : List (List Lit)) : Prop := ∀ c, LibAccMcsp.Mem c f → ∀ l, LibAccMcsp.Mem l c → P l

def WF (W : Nat) (f : List (List Lit)) : Prop := AllF (fun l => l.2.1 < 2 ^ W ∧ l.2.2 < 2 ^ W) f

def Sig3Lang (y : List Bool) : Prop := ∃ W f, WF W f ∧ y = encSig3 W f ∧ Sig3True f

def shiftL (l : Lit) : Lit := (l.1, (l.2.1 + 2, l.2.2))

def shiftF (f : List (List Lit)) : List (List Lit) := LibAccMcsp.mapB (LibAccMcsp.mapB shiftL) f

theorem appA {α : Type} : ∀ a b c : List α, (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (appA a b c)

theorem cons_inj {α : Type} {a b : α} {l m : List α} (h : a :: l = b :: m) : a = b ∧ l = m :=
  ⟨congrArg (fun l => List.headD l a) h, congrArg List.tail h⟩

theorem lit_inj (W : Nat) (l l' : Lit) (h1 : l.2.1 < 2 ^ W ∧ l.2.2 < 2 ^ W) (h2 : l'.2.1 < 2 ^ W ∧ l'.2.2 < 2 ^ W)
    (e : encLitB W l = encLitB W l') : l = l' := by
  have e1 := cons_inj e
  have e2 := appS _ _ _ _ (by rw [LibAccHadAgree.len_binT, LibAccHadAgree.len_binT]) e1.2
  have a := LibAccHadAgree.binT_inj W _ _ h1.1 h2.1 e2.1
  have b := LibAccHadAgree.binT_inj W _ _ h1.2 h2.2 e2.2
  match l, l', e1.1, a, b with
  | (s, (t, i)), (_, (_, _)), rfl, rfl, rfl => rfl

theorem len_lit (W : Nat) (l : Lit) : (encLitB W l).length = 1 + 2 * W := by
  show (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2).length + 1 = 1 + 2 * W
  rw [lenApp, LibAccHadAgree.len_binT, LibAccHadAgree.len_binT]
  generalize W = a; lib_nat

def WFc (W : Nat) (c : List Lit) : Prop := ∀ l, LibAccMcsp.Mem l c → l.2.1 < 2 ^ W ∧ l.2.2 < 2 ^ W

theorem cl_inj (W : Nat) : ∀ (c c' : List Lit) (r r' : List Bool), WFc W c → WFc W c' →
    encClB W c ++ r = encClB W c' ++ r' → c = c' ∧ r = r'
  | [], [], r, r', _, _, e => ⟨rfl, (cons_inj e).2⟩
  | [], _ :: _, _, _, _, _, e => Bool.noConfusion (cons_inj e).1
  | _ :: _, [], _, _, _, _, e => Bool.noConfusion (cons_inj e).1
  | l :: c, l' :: c', r, r', h, h', e => by
    have e1 : (encLitB W l ++ encClB W c) ++ r = (encLitB W l' ++ encClB W c') ++ r' := (cons_inj e).2
    rw [appA, appA] at e1
    have e2 := appS _ _ _ _ (by rw [len_lit, len_lit]) e1
    have hl := lit_inj W l l' (h l (Or.inl rfl)) (h' l' (Or.inl rfl)) e2.1
    have ih := cl_inj W c c' r r' (fun m hm => h m (Or.inr hm)) (fun m hm => h' m (Or.inr hm)) e2.2
    rw [hl, ih.1]; exact ⟨rfl, ih.2⟩

theorem cnf_inj (W : Nat) : ∀ (f f' : List (List Lit)), WF W f → WF W f' → encCnfB W f = encCnfB W f' → f = f'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => Bool.noConfusion (cons_inj e).1
  | _ :: _, [], _, _, e => Bool.noConfusion (cons_inj e).1
  | c :: f, c' :: f', h, h', e => by
    have e1 : encClB W c ++ encCnfB W f = encClB W c' ++ encCnfB W f' := (cons_inj e).2
    have e2 := cl_inj W c c' _ _ (h c (Or.inl rfl)) (h' c' (Or.inl rfl)) e1
    have ih := cnf_inj W f f' (fun d hd => h d (Or.inr hd)) (fun d hd => h' d (Or.inr hd)) e2.2
    rw [e2.1, ih]

theorem hdr_inj : ∀ (W W' : Nat) (a b : List Bool), hdr W ++ a = hdr W' ++ b → W = W' ∧ a = b
  | 0, 0, _, _, e => ⟨rfl, (cons_inj e).2⟩
  | 0, _ + 1, _, _, e => Bool.noConfusion (cons_inj e).1
  | _ + 1, 0, _, _, e => Bool.noConfusion (cons_inj e).1
  | W + 1, W' + 1, a, b, e => by
    have ih := hdr_inj W W' a b (cons_inj e).2
    rw [ih.1]; exact ⟨rfl, ih.2⟩

/-- **Injective encoding** on well-formed instances. -/
theorem enc_inj (W W' : Nat) (f f' : List (List Lit)) (h : WF W f) (h' : WF W' f')
    (e : encSig3 W f = encSig3 W' f') : W = W' ∧ f = f' := by
  have e1 := hdr_inj W W' _ _ e
  have e2 := e1.2
  rw [← e1.1] at h' e2
  exact ⟨e1.1, cnf_inj W f f' h h' e2⟩

theorem cnf_shift (a b : Nat → Bool) (c : Nat × Nat → Bool) :
    ∀ f : List (List Lit), cnfT (comb a b c) (shiftF f) = cnfT c f
  | [] => rfl
  | d :: f => by
    have hd : ∀ d : List Lit, clT (comb a b c) (LibAccMcsp.mapB shiftL d) = clT c d := by
      intro d; induction d with
      | nil => rfl
      | cons l d ih =>
        show (litT (comb a b c) (shiftL l) || clT (comb a b c) (LibAccMcsp.mapB shiftL d)) = (litT c l || clT c d)
        rw [ih]; rfl
    show (clT (comb a b c) (LibAccMcsp.mapB shiftL d) && cnfT (comb a b c) (shiftF f)) = (clT c d && cnfT c f)
    rw [hd, cnf_shift a b c f]

/-- **SAT is Sigma_3-SAT with empty X, Y blocks.** -/
theorem sat_sig3 (f : List (List Lit)) : (Sig3True (shiftF f) → ∃ α, cnfT α f = true) ∧
    ((∃ α, cnfT α f = true) → Sig3True (shiftF f)) :=
  ⟨fun ⟨a, h⟩ => match h a with
    | ⟨c, hc⟩ => ⟨c, by rw [← cnf_shift a a c f]; exact hc⟩,
   fun ⟨α, h⟩ => ⟨fun _ => false, fun b => ⟨α, by rw [cnf_shift]; exact h⟩⟩⟩

theorem len_hdr : ∀ W, (hdr W).length = W + 1
  | 0 => rfl
  | W + 1 => congrArg Nat.succ (len_hdr W)

theorem len_encS (W : Nat) : ∀ f : List (List Lit), (encCnfB W (shiftF f)).length = (encCnfB W f).length
  | [] => rfl
  | c :: f => by
    have hc : ∀ c : List Lit, (encClB W (LibAccMcsp.mapB shiftL c)).length = (encClB W c).length := by
      intro c; induction c with
      | nil => rfl
      | cons l c ih =>
        show (encLitB W (shiftL l) ++ encClB W (LibAccMcsp.mapB shiftL c)).length + 1 = (encLitB W l ++ encClB W c).length + 1
        rw [lenApp, lenApp, len_lit, len_lit, ih]
    show (encClB W (LibAccMcsp.mapB shiftL c) ++ encCnfB W (shiftF f)).length + 1 = (encClB W c ++ encCnfB W f).length + 1
    rw [lenApp, lenApp, hc, len_encS W f]

/-- **Length of the SAT → Sigma_3-SAT map**: W + 1 extra bits. -/
theorem len_sig3 (W : Nat) (f : List (List Lit)) : (encSig3 W (shiftF f)).length = W + 1 + (encCnfB W f).length := by
  show (hdr W ++ encCnfB W (shiftF f)).length = _
  rw [lenApp, len_hdr, len_encS]

def Bd (N : Nat) (l : Lit) : Prop := l.2.1 ≤ 4 ∧ l.2.2 < N

/-- every literal of phi ++ unitX x has tag ≤ 4 and index < (K+1)·r. -/
theorem phi_bd (K r : Nat) (hr : 0 < r) (x : Nat → Bool) :
    AllF (Bd ((K + 1) * r)) (phi K r ++ unitX x ((K + 1) * r)) := by
  have hK : ∀ i, i < K + 1 → i < (K + 1) * r := fun i hi =>
    Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_right (K + 1) hr)
  have hR : ∀ t, t < r → t < (K + 1) * r := fun t ht =>
    Nat.lt_of_lt_of_le ht (Nat.le_mul_of_pos_left r (Nat.succ_pos K))
  have t4 : ∀ t, t ≤ 4 → t ≤ 4 := fun _ h => h
  have sel_bd : ∀ tg sel, tg ≤ 4 → sel ≤ 4 → ∀ c, LibAccMcsp.Mem c (cl4 K r tg sel) → ∀ l, LibAccMcsp.Mem l c → Bd ((K + 1) * r) l := by
    intro tg sel htg hsel c hc l hl
    match join_mem c _ hc with
    | ⟨l1, h1, hc1⟩ => match LibAccMcsp.mem_map_inv _ l1 _ h1 with
      | ⟨i, hi, ei⟩ =>
        rw [ei] at hc1
        match join_mem c _ hc1 with
        | ⟨l2, h2, hc2⟩ => match LibAccMcsp.mem_map_inv _ l2 _ h2 with
          | ⟨t, ht, et⟩ =>
            rw [et] at hc2
            have hi' := rngM_lt _ i hi
            have ht' := rngM_lt _ t ht
            have hp := lt_mul_blk r i t K hi' ht'
            have h3 : ∀ s1 s2 s3 : Bool, ∀ l, LibAccMcsp.Mem l [(s1, (sel, i)), (s2, (tg, t)), (s3, (0, r * i + t))] → Bd ((K + 1) * r) l := by
              intro s1 s2 s3 l hl
              match hl with
              | Or.inl e => rw [e]; exact ⟨hsel, hK i hi'⟩
              | Or.inr (Or.inl e) => rw [e]; exact ⟨htg, hR t ht'⟩
              | Or.inr (Or.inr (Or.inl e)) => rw [e]; exact ⟨Nat.zero_le 4, hp⟩
              | Or.inr (Or.inr (Or.inr hh)) => exact nomatch hh
            match hc2 with
            | Or.inl e => rw [e] at hl; exact h3 _ _ _ l hl
            | Or.inr (Or.inl e) => rw [e] at hl; exact h3 _ _ _ l hl
            | Or.inr (Or.inr hh) => exact nomatch hh
  intro c hc l hl
  match LibAccMcsp.mem_app c _ _ hc with
  | Or.inr hu =>
    match LibAccMcsp.mem_map_inv _ c _ hu with
    | ⟨p, hp, ep⟩ =>
      rw [ep] at hl
      match hl with
      | Or.inl e => rw [e]; exact ⟨Nat.zero_le 4, rngM_lt _ p hp⟩
      | Or.inr hh => exact nomatch hh
  | Or.inl hph =>
    match hph with
    | Or.inl e =>
      rw [e] at hl
      match LibAccMcsp.mem_map_inv _ l _ hl with
      | ⟨i, hi, ei⟩ => rw [ei]; exact ⟨t4 1 (by decide), hK i (rngM_lt _ i hi)⟩
    | Or.inr (Or.inl e) =>
      rw [e] at hl
      match LibAccMcsp.mem_map_inv _ l _ hl with
      | ⟨i, hi, ei⟩ => rw [ei]; exact ⟨t4 2 (by decide), hK i (rngM_lt _ i hi)⟩
    | Or.inr (Or.inr hr) =>
      match LibAccMcsp.mem_app c _ _ hr with
      | Or.inl h3 =>
        match LibAccMcsp.mem_map_inv _ c _ h3 with
        | ⟨i, hi, ei⟩ =>
          rw [ei] at hl
          match hl with
          | Or.inl e => rw [e]; exact ⟨t4 1 (by decide), hK i (rngM_lt _ i hi)⟩
          | Or.inr (Or.inl e) => rw [e]; exact ⟨t4 2 (by decide), hK i (rngM_lt _ i hi)⟩
          | Or.inr (Or.inr hh) => exact nomatch hh
      | Or.inr hr2 =>
        match LibAccMcsp.mem_app c _ _ hr2 with
        | Or.inl hc4 => exact sel_bd 3 1 (by decide) (by decide) c hc4 l hl
        | Or.inr hr3 =>
          match LibAccMcsp.mem_app c _ _ hr3 with
          | Or.inl hc5 => exact sel_bd 4 2 (by decide) (by decide) c hc5 l hl
          | Or.inr hc6 =>
            match join_mem c _ hc6 with
            | ⟨l1, h1, hc1⟩ => match LibAccMcsp.mem_map_inv _ l1 _ h1 with
              | ⟨t, ht, et⟩ =>
                rw [et] at hc1
                have ht' := hR t (rngM_lt _ t ht)
                have h2 : ∀ s1 s2 : Bool, ∀ l, LibAccMcsp.Mem l [(s1, (3, t)), (s2, (4, t))] → Bd ((K + 1) * r) l := by
                  intro s1 s2 l hl
                  match hl with
                  | Or.inl e => rw [e]; exact ⟨t4 3 (by decide), ht'⟩
                  | Or.inr (Or.inl e) => rw [e]; exact ⟨t4 4 (by decide), ht'⟩
                  | Or.inr (Or.inr hh) => exact nomatch hh
                match hc1 with
                | Or.inl e => rw [e] at hl; exact h2 _ _ l hl
                | Or.inr (Or.inl e) => rw [e] at hl; exact h2 _ _ l hl
                | Or.inr (Or.inr hh) => exact nomatch hh

theorem mem_mapB_inv {α β : Type} (f : α → β) (b : β) (l : List α) (h : LibAccMcsp.Mem b (LibAccMcsp.mapB f l)) :
    ∃ a, LibAccMcsp.Mem a l ∧ b = f a :=
  match LibAccMcsp.mem_map_inv f b l h with
  | ⟨a, ha, e⟩ => ⟨a, ha, e⟩

/-- **Well-formed**: with (K+1)·r + 7 ≤ 2^W the shifted instance is well-formed. -/
theorem wf_inst (K r W : Nat) (hr : 0 < r) (hW : (K + 1) * r + 7 ≤ 2 ^ W) (x : Nat → Bool) :
    WF W (shiftF (phi K r ++ unitX x ((K + 1) * r))) := by
  intro c hc l hl
  match mem_mapB_inv _ c _ hc with
  | ⟨c0, hc0, ec⟩ =>
    rw [ec] at hl
    match mem_mapB_inv _ l _ hl with
    | ⟨l0, hl0, el⟩ =>
      have hb := phi_bd K r hr x c0 hc0 l0 hl0
      rw [el]
      refine ⟨Nat.lt_of_lt_of_le ?_ hW, Nat.lt_of_lt_of_le hb.2 (Nat.le_trans (Nat.le_add_right _ 7) hW)⟩
      show l0.2.1 + 2 < (K + 1) * r + 7
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hb.1 2) (Nat.lt_of_lt_of_le (by decide : 4 + 2 < 7) (Nat.le_add_left 7 _))

/-- template literal shifted by 2 in the tag. -/
def shT (l : TLit) : TLit := (l.1, (l.2.1 + 2, l.2.2))

def tmplS (K r n : Nat) : List (List TLit) := LibAccMcsp.mapB (LibAccMcsp.mapB shT) (tmplF K r n)

theorem tmplS_fill (x : Nat → Bool) (K r n : Nat) :
    LibAccMcsp.mapB (LibAccMcsp.mapB (fillLit x)) (tmplS K r n) = shiftF (phi K r ++ unitX x n) := by
  rw [shiftF, ← tmpl_fill x K r n, tmplS, map_map, map_map]
  exact map_congr' _ _ (fun c => by rw [map_map, map_map]; exact map_congr' _ _ (fun l => rfl) c) _

theorem fill_app (x : Nat → Bool) (a b : List (Bool ⊕ Nat)) : fill x (a ++ b) = fill x a ++ fill x b := map_app _ a b

theorem encS_fill (x : Nat → Bool) (K r n W : Nat) :
    encSig3 W (shiftF (phi K r ++ unitX x n)) = fill x (cst (hdr W) ++ tCnfB W (tmplS K r n)) := by
  rw [fill_app, fill_cst, fill_cnf, tmplS_fill]; rfl

/-- **Sigma_3-SAT lower bound (C3c).** -/
theorem sig3_lb (K w u W : Nat) (hw : 0 < w) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u)
    (hW : (K + 1) * (w + u) + 7 ≤ 2 ^ W) (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (g : AF) (hg : ∀ y, evA y g = L (rdF y (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))).length)) :
    2 ^ (w * K * (K + 1)) ≤ 4 ^ (K + 1) * (2 * (ndA g + 1) + 5) ^ (3 * blA (fun _ => true) g) := by
  have hr : 0 < w + u := Nat.lt_of_lt_of_le hw (Nat.le_add_right w u)
  let t := cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))
  have key : ∀ x, L (rdF (fun i => evA x (tbit (getT t i))) t.length) =
      L (encSig3 W (shiftF (phi K (w + u) ++ unitX x ((K + 1) * (w + u))))) := fun x => by
    rw [rd_tmpl, encS_fill]
  exact proj_lb K w u hw hK hu (fun i => tbit (getT t i)) (fun i => tbit_lit _)
    (fun y => evA y (.neg g)) (fun x => by
      show (!evA (fun i => evA x (tbit (getT t i))) g) = edB K (w + u) x
      rw [hg, key]
      cases he : edB K (w + u) x with
      | false =>
        rw [(hL _).2 ⟨W, _, wf_inst K (w + u) W hr hW x, rfl, (sat_sig3 _).2 (co_ed_complete K (w + u) x he)⟩]; rfl
      | true =>
        cases hl : L (encSig3 W (shiftF (phi K (w + u) ++ unitX x ((K + 1) * (w + u))))) with
        | false => rfl
        | true =>
          match (hL _).1 hl with
          | ⟨W', f', hwf, he', ht⟩ =>
            have hi := enc_inj W W' _ f' (wf_inst K (w + u) W hr hW x) hwf he'
            rw [← hi.2] at ht
            match (sat_sig3 _).1 ht with
            | ⟨α, hα⟩ => rw [co_ed_sound K (w + u) x α hα] at he; exact Bool.noConfusion he)
    (.neg g) (fun y => rfl)

end LibAccSig3Bin

#print axioms LibAccSig3Bin.appA
#print axioms LibAccSig3Bin.cons_inj
#print axioms LibAccSig3Bin.lit_inj
#print axioms LibAccSig3Bin.len_lit
#print axioms LibAccSig3Bin.cl_inj
#print axioms LibAccSig3Bin.cnf_inj
#print axioms LibAccSig3Bin.hdr_inj
#print axioms LibAccSig3Bin.enc_inj
#print axioms LibAccSig3Bin.cnf_shift
#print axioms LibAccSig3Bin.sat_sig3
#print axioms LibAccSig3Bin.len_hdr
#print axioms LibAccSig3Bin.len_encS
#print axioms LibAccSig3Bin.len_sig3
#print axioms LibAccSig3Bin.phi_bd
#print axioms LibAccSig3Bin.mem_mapB_inv
#print axioms LibAccSig3Bin.wf_inst
#print axioms LibAccSig3Bin.tmplS_fill
#print axioms LibAccSig3Bin.fill_app
#print axioms LibAccSig3Bin.encS_fill
#print axioms LibAccSig3Bin.sig3_lb
