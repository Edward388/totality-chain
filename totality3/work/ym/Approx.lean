/-
  ym/Approx — T45, cycle 39 (Lad1, ℤ₂, any dimension): finite-volume comparison.

  One plaquette list P (N plaquettes, each of length L), loop n (length L), masks B ⊆ Pm.
  σ q = touch q n; cl = Seeds.clS σ P (= Factor's cl); X(A) = A ∪ {plaquettes touching the loop or A}.
    term_dec        D detached from the loop and from A, disjoint from A:  term_n(A ∪ D) = term_n(A) · term_0(D)
    upper_P         G_n(Pm) ≤ Σ_{A conn ⊆ Pm} term_n(A) · (A ⊆ B ? G_0(Pm \ X(A)) : G_0(Pm))
    lower_B         Σ_{A conn ⊆ B} term_n(A) · G_0(B \ X(A)) ≤ G_n(B)
    approx          G_n(Pm) G_0(B) ≤ G_n(B) G_0(Pm) + T · G_0(Pm) G_0(B),
                    T = Σ_{A conn ⊆ Pm, A ⊄ B} term_n(A)               i.e.  ⟨W⟩_Pm ≤ ⟨W⟩_B + T
  (with Ratio.ratio for the A ⊆ B terms). T only contains loop-connected sets that leave B.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Cluster

namespace Approx

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Count GPerm MaskMono Tail Ratio Cluster

variable {R : Type} (K : DetChain.CRing R)

def Xm (n : List Nat) (P : List (List Nat)) (A : List Bool) : List Bool :=
  orB A (P.map (fun q => touch q n || anyT P A q))

theorem sel_nth : ∀ (P : List (List Nat)) (D : List Bool) (q : List Nat), memL q (selL P D) →
    ∃ i, i < P.length ∧ nthB D i = true ∧ q = nthL P i
  | [], _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | p :: P, true :: D, q, h => by
    cases h with
    | inl e => exact ⟨0, Nat.succ_pos _, rfl, e⟩
    | inr h =>
      obtain ⟨i, hi, h1, h2⟩ := sel_nth P D q h
      exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩
  | _ :: P, false :: D, q, h => by
    obtain ⟨i, hi, h1, h2⟩ := sel_nth P D q h
    exact ⟨i + 1, Nat.succ_lt_succ hi, h1, h2⟩

/-- **Weight of a detached union.** -/
theorem term_dec (t : R) (n : List Nat) (P : List (List Nat)) (A D : List Bool)
    (hA : A.length = P.length) (hD : D.length = P.length) (hdisj : disjM A D)
    (hDs : ∀ i, i < P.length → nthB D i = true → touch (nthL P i) n = false ∧ anyT P A (nthL P i) = false) :
    MaskSum.term K t n P (orB A D) = K.mul (MaskSum.term K t n P A) (MaskSum.term K t (zl n.length) P D) := by
  have hB : ∀ q, memL q (selL P D) → touch q n = false ∧ anyT P A q = false := by
    intro q hq
    obtain ⟨i, hi, h1, h2⟩ := sel_nth P D q hq
    rw [h2]; exact hDs i hi h1
  have e := term_split K t P A D n (zl n.length) hA hD hdisj (disj_zl n _) (fun q _ => disj_zl q _)
    (fun q hq => disj_comm _ _ (touch_disj _ _ (hB q hq).1))
    (fun q q' hq hq' => disj_comm _ _ (touch_disj _ _ (anyT_sel P A q' (hB q' hq').2 q hq)))
  rw [Decouple.zadd_zl] at e
  exact e

theorem len_Xm (n : List Nat) (P : List (List Nat)) (A : List Bool) (hA : A.length = P.length) :
    (Xm n P A).length = P.length := len_orB _ _ _ hA (len_map _ P)

/-- `D ⊆ ¬X(A)` read pointwise. -/
theorem off_Xm (n : List Nat) (P : List (List Nat)) (A D : List Bool) (hA : A.length = P.length)
    (hD : D.length = P.length) (h : andB D (notB (Xm n P A)) = D) (i : Nat) (hi : i < P.length)
    (hDi : nthB D i = true) :
    nthB A i = false ∧ touch (nthL P i) n = false ∧ anyT P A (nthL P i) = false := by
  have e := congrArg (fun z => nthB z i) h
  simp only [nth_andB] at e
  rw [hDi, nth_notB _ i (by rw [len_Xm n P A hA]; exact hi), Xm, nth_orB A _ i (hA.trans (len_map _ P).symm),
    nth_map _ P i hi] at e
  cases e1 : nthB A i <;> cases e2 : touch (nthL P i) n <;> cases e3 : anyT P A (nthL P i) <;>
    rw [e1, e2, e3] at e <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd e (by decide)

theorem disj_of_off (A D : List Bool) (hl : A.length = D.length)
    (h : ∀ i, nthB D i = true → nthB A i = false) : disjM A D := by
  induction A generalizing D with
  | nil => trivial
  | cons a A ih =>
    cases D with
    | nil => trivial
    | cons d D =>
      refine ⟨fun hh => ?_, ih D (Nat.succ.inj hl) (fun i hi => h (i + 1) hi)⟩
      have := h 0 hh.2
      rw [hh.1] at this
      exact Bool.noConfusion this

theorem sub_of_le : ∀ (C S M : List Bool), leB C S → andB S M = S → andB C M = C
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => by cases h
  | c :: C, s :: S, m :: M, h, e => by
    have a := (cons_iff _ _ _ _).1 e
    show (c && m) :: andB C M = c :: C
    rw [sub_of_le C S M h.2 a.2]
    have k : c = true → s = true := h.1
    have a1 : (s && m) = s := a.1
    cases c <;> cases s <;> cases m <;> first | rfl | exact absurd (k rfl) Bool.noConfusion | exact absurd a1 (by decide)

theorem or_sub : ∀ (A D M : List Bool), andB A M = A → andB D M = D → andB (orB A D) M = orB A D
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, _ :: _, [], h, _ => by cases h
  | a :: A, d :: D, m :: M, h1, h2 => by
    have a1 := (cons_iff _ _ _ _).1 h1
    have a2 := (cons_iff _ _ _ _).1 h2
    show ((a || d) && m) :: andB (orB A D) M = (a || d) :: orB A D
    rw [or_sub A D M a1.2 a2.2]
    have e1 : (a && m) = a := a1.1
    have e2 : (d && m) = d := a2.1
    cases a <;> cases d <;> cases m <;> first | rfl | exact absurd e1 (by decide) | exact absurd e2 (by decide)

theorem andB_assoc_sub (D B Y : List Bool) (h : andB D (andB B Y) = D) (hl : B.length = Y.length) : andB D B = D :=
  sub_mono D (andB B Y) B (andB_le B Y hl) h

variable (O : ORing K)

theorem G_sel_nn (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (P : List (List Nat)) (n : List Nat) (M : List Bool) :
    O.le K.zero (G K t n (selL P M)) := G_nn K O h1 t ht _ n

/-- **Lower bound in the small volume.** -/
theorem lower_B (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n : List Nat) (P : List (List Nat))
    (B : List Bool) (hB : B.length = P.length) :
    O.le (sumK K (fun A => if clS (fun q => touch q n) P A = A ∧ andB A B = A then
        K.mul (MaskSum.term K t n P A) (G K t (zl n.length) (selL P (andB B (notB (Xm n P A))))) else K.zero) (bools P.length))
      (G K t n (selL P B)) := by
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  have hmem := ChangeVar2D.mem_bools_len N
  let c : List Bool → List Bool := clS σ P
  let d : List Bool → List Bool := fun S => andB S (notB (c S))
  let Φ : List Bool → R := fun S => if andB S B = S then MaskSum.term K t n P S else K.zero
  have hc : ∀ S, S.length = N → (c S).length = N := fun S hS => cl_len (Vs σ P) N (hV σ P) S hS
  have hd : ∀ S, S.length = N → (d S).length = N := fun S hS =>
    (len_andB S _ (hS.trans ((len_notB _).trans (hc S hS)).symm)).trans hS
  have hΦ : ∀ S, O.le K.zero (Φ S) := fun S => by
    show O.le K.zero (if _ then _ else _)
    by_cases e : andB S B = S
    · rw [ip e]; exact term_nn K O h1 t ht P n S
    · rw [ineg e]; exact O.le_refl _
  let F : List Bool → List Bool → R := fun A D =>
    if clS σ P A = A ∧ andB A B = A then
      (if andB D (andB B (notB (Xm n P A))) = D then
        K.mul (MaskSum.term K t n P A) (MaskSum.term K t (zl n.length) P D) else K.zero) else K.zero
  have eF : ∀ A, A.length = N → (if clS σ P A = A ∧ andB A B = A then
        K.mul (MaskSum.term K t n P A) (G K t (zl n.length) (selL P (andB B (notB (Xm n P A))))) else K.zero)
      = sumK K (fun D => F A D) (bools N) := by
    intro A hAl
    show _ = sumK K (fun D => if clS σ P A = A ∧ andB A B = A then _ else K.zero) (bools N)
    by_cases cA : clS σ P A = A ∧ andB A B = A
    · rw [ip cA]
      have hXl : (andB B (notB (Xm n P A))).length = P.length :=
        (len_andB B _ (by rw [len_notB, len_Xm n P A hAl, hB])).trans hB
      rw [G_sel K t P _ _ hXl, mul_sumK]
      exact sumK_ext K _ _ (fun D => by
        rw [ip cA]
        by_cases cD : andB D (andB B (notB (Xm n P A))) = D
        · rw [ip cD, ip cD]
        · rw [ineg cD, ineg cD, DetChain.mul_zero]) _
    · rw [ineg cA]
      exact ((sumK_ext K _ _ (fun D => ineg cA) _).trans (sum_zero K _)).symm
  rw [sumK_ext_mem K _ _ (bools N) (fun A hA => eF A (hmem A hA)), G_sel K t P B n hB]
  refine rev_inj K O N c d F Φ hc hd hΦ (fun A D hA hD => ?_)
  show O.le (if clS σ P A = A ∧ andB A B = A then _ else K.zero) _
  by_cases cA : clS σ P A = A ∧ andB A B = A
  · rw [ip cA]
    by_cases cD : andB D (andB B (notB (Xm n P A))) = D
    · rw [ip cD]
      have hXl : (notB (Xm n P A)).length = B.length := by rw [len_notB, len_Xm n P A hA, hB]
      have hDX : andB D (notB (Xm n P A)) = D := by
        have := sub_mono D (andB B (notB (Xm n P A))) (notB (Xm n P A))
          (by
            refine leB_of _ _ ((len_andB B _ hXl.symm).trans hXl.symm) (fun i hi => ?_)
            rw [nth_andB] at hi
            cases e : nthB (notB (Xm n P A)) i
            · rw [e, Bool.and_false] at hi; exact hi
            · rfl) cD
        exact this
      have off := fun i hi hDi => off_Xm n P A D hA hD hDX i hi hDi
      have hdisj : disjM A D := disj_of_off A D (hA.trans hD.symm) (fun i hDi => by
        by_cases hi : i < P.length
        · exact (off i hi hDi).1
        · rw [nthB_ge D i (by rw [hD]; exact Nat.le_of_not_lt hi)] at hDi; exact absurd hDi Bool.noConfusion)
      have hcu : c (orB A D) = A := cl_union σ P A D hA hD cA.1 hdisj (fun i hi hDi => ⟨(off i hi hDi).2.1, (off i hi hDi).2.2⟩)
      have hdu : d (orB A D) = D := by
        show andB (orB A D) (notB (c (orB A D))) = D
        rw [hcu]; exact rest_eq A D (hA.trans hD.symm) hdisj
      rw [ip ⟨hcu.symm, hdu.symm⟩]
      have hsub : andB (orB A D) B = orB A D :=
        or_sub A D B cA.2 (andB_assoc_sub D B _ cD hXl.symm)
      show O.le _ (if andB (orB A D) B = orB A D then _ else _)
      rw [ip hsub, term_dec K t n P A D hA hD hdisj (fun i hi hDi => ⟨(off i hi hDi).2.1, (off i hi hDi).2.2⟩)]
      exact O.le_refl _
    · rw [ineg cD]
      by_cases cc : A = c (orB A D) ∧ D = d (orB A D)
      · rw [ip cc]; exact hΦ _
      · rw [ineg cc]; exact O.le_refl _
  · rw [ineg cA]
    by_cases cc : A = c (orB A D) ∧ D = d (orB A D)
    · rw [ip cc]; exact hΦ _
    · rw [ineg cc]; exact O.le_refl _

theorem and_sub2 (D M Y : List Bool) (h1 : andB D M = D) (h2 : andB D Y = D) : andB D (andB M Y) = D := by
  induction D generalizing M Y with
  | nil => rfl
  | cons a D ih =>
    cases M with
    | nil => exact h1
    | cons m M =>
      cases Y with
      | nil => exact h2
      | cons y Y =>
        have a1 := (cons_iff _ _ _ _).1 h1
        have a2 := (cons_iff _ _ _ _).1 h2
        show (a && (m && y)) :: andB D (andB M Y) = a :: D
        rw [ih M Y a1.2 a2.2]
        have e1 : (a && m) = a := a1.1
        have e2 : (a && y) = a := a2.1
        cases a <;> cases m <;> cases y <;> first | rfl | exact absurd e1 (by decide) | exact absurd e2 (by decide)

/-- **Upper bound in the large volume.** -/
theorem upper_P (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n : List Nat) (P : List (List Nat))
    (B Pm : List Bool) (hPm : Pm.length = P.length) :
    O.le (G K t n (selL P Pm))
      (sumK K (fun A => if clS (fun q => touch q n) P A = A ∧ andB A Pm = A then
        K.mul (MaskSum.term K t n P A) (if andB A B = A then G K t (zl n.length) (selL P (andB Pm (notB (Xm n P A))))
          else G K t (zl n.length) (selL P Pm)) else K.zero) (bools P.length)) := by
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  have hmem := ChangeVar2D.mem_bools_len N
  let c : List Bool → List Bool := clS σ P
  let d : List Bool → List Bool := fun S => andB S (notB (c S))
  have hc : ∀ S, S.length = N → (c S).length = N := fun S hS => cl_len (Vs σ P) N (hV σ P) S hS
  have hsplit : ∀ S, S.length = N → S = orB (c S) (d S) ∧ disjM (c S) (d S) ∧ (d S).length = S.length :=
    fun S hS => split_mask (c S) S (cl_le (Vs σ P) N (hV σ P) S hS)
  have hd : ∀ S, S.length = N → (d S).length = N := fun S hS => (hsplit S hS).2.2.trans hS
  let tm := MaskSum.term K t n P
  let t0 := MaskSum.term K t (zl n.length) P
  let F : List Bool → List Bool → R := fun A D =>
    if clS σ P A = A ∧ andB A Pm = A then
      (if andB A B = A then (if andB D (andB Pm (notB (Xm n P A))) = D then K.mul (tm A) (t0 D) else K.zero)
       else (if andB D Pm = D then K.mul (tm A) (t0 D) else K.zero)) else K.zero
  have hF : ∀ A D, O.le K.zero (F A D) := fun A D => by
    have p := O.mul_nonneg _ _ (term_nn K O h1 t ht P n A) (term_nn K O h1 t ht P (zl n.length) D)
    show O.le K.zero (if _ then _ else _)
    by_cases c1 : clS σ P A = A ∧ andB A Pm = A
    · rw [ip c1]
      by_cases c2 : andB A B = A
      · rw [ip c2]
        by_cases c3 : andB D (andB Pm (notB (Xm n P A))) = D
        · rw [ip c3]; exact p
        · rw [ineg c3]; exact O.le_refl _
      · rw [ineg c2]
        by_cases c3 : andB D Pm = D
        · rw [ip c3]; exact p
        · rw [ineg c3]; exact O.le_refl _
    · rw [ineg c1]; exact O.le_refl _
  -- each term is bounded by F (c S) (d S)
  have hterm : ∀ S, S.length = N → O.le (if andB S Pm = S then tm S else K.zero) (F (c S) (d S)) := by
    intro S hS
    by_cases cS : andB S Pm = S
    · rw [ip cS]
      have hcS := hc S hS
      have hdS := hd S hS
      have hcle : leB (c S) S := cl_le (Vs σ P) N (hV σ P) S hS
      have hdle : leB (d S) S := andB_le S _ (hS.trans ((len_notB _).trans hcS).symm)
      have hoff : ∀ i, i < N → nthB (d S) i = true →
          nthB (c S) i = false ∧ touch (nthL P i) n = false ∧ anyT P (c S) (nthL P i) = false := by
        intro i hi hdi
        have e : nthB (andB S (notB (c S))) i = true := hdi
        rw [nth_andB, nth_notB _ i (by rw [hcS]; exact hi)] at e
        cases eS : nthB S i <;> cases eC : nthB (c S) i <;> rw [eS, eC] at e
        · exact absurd e Bool.noConfusion
        · exact absurd e Bool.noConfusion
        · refine ⟨rfl, ?_⟩
          cases er : (σ (nthL P i) || anyT P (clS σ P S) (nthL P i)) with
          | true =>
            have := closed σ P S hS i hi eS er
            rw [eC] at this; exact absurd this Bool.noConfusion
          | false =>
            have hf : (touch (nthL P i) n || anyT P (c S) (nthL P i)) = false := er
            cases e1 : touch (nthL P i) n with
            | true => rw [e1] at hf; exact absurd hf Bool.noConfusion
            | false => rw [e1, Bool.false_or] at hf; exact ⟨rfl, hf⟩
        · exact absurd e Bool.noConfusion
      have hdX : andB (d S) (notB (Xm n P (c S))) = d S := by
        refine ext_nth _ _ (len_andB _ _ (by rw [len_notB, len_Xm n P _ hcS, hdS])) (fun i => ?_)
        rw [nth_andB]
        by_cases hi : i < N
        · cases edi : nthB (d S) i
          · rfl
          · have o := hoff i hi edi
            rw [nth_notB _ i (by rw [len_Xm n P _ hcS]; exact hi), Xm, nth_orB _ _ i (hcS.trans (len_map _ P).symm),
              nth_map _ P i hi, o.1, o.2.1, o.2.2]
            rfl
        · rw [nthB_ge (d S) i (by rw [hdS]; exact Nat.le_of_not_lt hi)]; rfl
      have hdPm : andB (d S) Pm = d S := sub_of_le _ S Pm hdle cS
      have hcPm : andB (c S) Pm = c S := sub_of_le _ S Pm hcle cS
      have htm : tm S = K.mul (tm (c S)) (t0 (d S)) := by
        show MaskSum.term K t n P S = _
        conv => lhs; rw [(hsplit S hS).1]
        exact term_dec K t n P (c S) (d S) hcS hdS (hsplit S hS).2.1
          (fun i hi hdi => ⟨(hoff i hi hdi).2.1, (hoff i hi hdi).2.2⟩)
      show O.le (tm S) (if clS σ P (c S) = c S ∧ andB (c S) Pm = c S then _ else _)
      rw [ip ⟨cl_idem (Vs σ P) N (hV σ P) S hS, hcPm⟩, htm]
      by_cases cB : andB (c S) B = c S
      · rw [ip cB, ip (and_sub2 _ _ _ hdPm hdX)]; exact O.le_refl _
      · rw [ineg cB, ip hdPm]; exact O.le_refl _
    · rw [ineg cS]; exact hF _ _
  rw [G_sel K t P Pm n hPm]
  refine O.le_trans _ _ _ (MaskSum.sumK_le K O _ _ (bools N) (fun S hS => hterm S (hmem S hS))) ?_
  refine O.le_trans _ _ _ (inj2 K O N c d F hc hd (fun S hS => (hsplit S hS).1) hF) ?_
  refine MaskSum.sumK_le K O _ _ (bools N) (fun A hA => ?_)
  have hAl := hmem A hA
  show O.le (sumK K (fun D => if clS σ P A = A ∧ andB A Pm = A then _ else K.zero) (bools N)) _
  by_cases c1 : clS σ P A = A ∧ andB A Pm = A
  · rw [ip c1]
    by_cases c2 : andB A B = A
    · rw [ip c2]
      have hXl : (andB Pm (notB (Xm n P A))).length = P.length :=
        (len_andB Pm _ (by rw [len_notB, len_Xm n P A hAl, hPm])).trans hPm
      rw [G_sel K t P _ _ hXl, mul_sumK]
      refine O.le_trans _ _ _ (O.le_refl _) (O.le_trans _ _ _ ?_ (O.le_refl _))
      exact MaskSum.sumK_le K O _ _ (bools N) (fun D _ => by
        rw [ip c1, ip c2]
        by_cases c3 : andB D (andB Pm (notB (Xm n P A))) = D
        · rw [ip c3, ip c3]; exact O.le_refl _
        · rw [ineg c3, ineg c3, DetChain.mul_zero]; exact O.le_refl _)
    · rw [ineg c2, G_sel K t P Pm _ hPm, mul_sumK]
      exact MaskSum.sumK_le K O _ _ (bools N) (fun D _ => by
        rw [ip c1, ineg c2]
        by_cases c3 : andB D Pm = D
        · rw [ip c3, ip c3]; exact O.le_refl _
        · rw [ineg c3, ineg c3, DetChain.mul_zero]; exact O.le_refl _)
  · have hz : ∀ D, F A D = K.zero := fun D => ineg c1
    show O.le (sumK K (fun D => F A D) (bools N)) _
    rw [sumK_ext K _ _ hz, sum_zero, ineg c1]
    exact O.le_refl _

/-- The tail: loop-connected sets inside `Pm` that leave `B`. -/
def T (t : R) (n : List Nat) (P : List (List Nat)) (B Pm : List Bool) : R :=
  sumK K (fun A => if clS (fun q => touch q n) P A = A ∧ andB A Pm = A ∧ ¬ andB A B = A then
    MaskSum.term K t n P A else K.zero) (bools P.length)

/-- **Finite-volume comparison**: `⟨W⟩_Pm ≤ ⟨W⟩_B + T` for masks `B ⊆ Pm`. -/
theorem approx (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (n : List Nat) (hn : n.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L)
    (B Pm : List Bool) (hB : B.length = P.length) (hPm : Pm.length = P.length) (hBP : leB B Pm) :
    O.le (K.mul (G K t n (selL P Pm)) (G K t (zl L) (selL P B)))
      (K.add (K.mul (G K t n (selL P B)) (G K t (zl L) (selL P Pm)))
        (K.mul (T K t n P B Pm) (K.mul (G K t (zl L) (selL P Pm)) (G K t (zl L) (selL P B))))) := by
  let σ : List Nat → Bool := fun q => touch q n
  let N := P.length
  have hmem := ChangeVar2D.mem_bools_len N
  let G0 : List Bool → R := fun M => G K t (zl L) (selL P M)
  have G0n : ∀ M, O.le K.zero (G0 M) := fun M => G_nn K O h1 t ht0 _ _
  have tmn : ∀ A, O.le K.zero (MaskSum.term K t n P A) := fun A => term_nn K O h1 t ht0 P n A
  have u := upper_P K O h1 t ht0 n P B Pm hPm
  have l := lower_B K O h1 t ht0 n P B hB
  rw [hn] at u l
  have u' := O.mul_le_mul_right _ _ _ u (G0n B)
  refine O.le_trans _ _ _ u' ?_
  rw [sumK_mul]
  let g : List Bool → R := fun A => if clS σ P A = A ∧ andB A B = A then
    K.mul (MaskSum.term K t n P A) (G0 (andB B (notB (Xm n P A)))) else K.zero
  let h : List Bool → R := fun A => if clS σ P A = A ∧ andB A Pm = A ∧ ¬ andB A B = A then
    MaskSum.term K t n P A else K.zero
  have step : ∀ A, A.length = N → O.le (K.mul (if clS σ P A = A ∧ andB A Pm = A then
        K.mul (MaskSum.term K t n P A) (if andB A B = A then G0 (andB Pm (notB (Xm n P A))) else G0 Pm) else K.zero) (G0 B))
      (K.add (K.mul (g A) (G0 Pm)) (K.mul (h A) (K.mul (G0 Pm) (G0 B)))) := by
    intro A hA
    have gn : O.le K.zero (g A) := by
      show O.le K.zero (if _ then _ else _)
      by_cases e : clS σ P A = A ∧ andB A B = A
      · rw [ip e]; exact O.mul_nonneg _ _ (tmn A) (G0n _)
      · rw [ineg e]; exact O.le_refl _
    have hn' : O.le K.zero (h A) := by
      show O.le K.zero (if _ then _ else _)
      by_cases e : clS σ P A = A ∧ andB A Pm = A ∧ ¬ andB A B = A
      · rw [ip e]; exact tmn A
      · rw [ineg e]; exact O.le_refl _
    have rhs_nn : O.le K.zero (K.add (K.mul (g A) (G0 Pm)) (K.mul (h A) (K.mul (G0 Pm) (G0 B)))) := by
      have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ gn (G0n Pm)) (O.mul_nonneg _ _ hn' (O.mul_nonneg _ _ (G0n Pm) (G0n B)))
      rw [K.zero_add] at this; exact this
    by_cases c1 : clS σ P A = A ∧ andB A Pm = A
    · rw [ip c1]
      by_cases c2 : andB A B = A
      · rw [ip c2]
        have hgA : g A = K.mul (MaskSum.term K t n P A) (G0 (andB B (notB (Xm n P A)))) := ip ⟨c1.1, c2⟩
        have hhA : h A = K.zero := ineg (fun e => e.2.2 c2)
        rw [hgA, hhA, DetChain.zero_mul', DetChain.add_zero']
        have r := ratio K O h1 h10 t ht0 ht1 L P hP B Pm (Xm n P A) hB hPm (len_Xm n P A hA) hBP
        have r' := O.mul_le_mul_right _ _ _ r (tmn A)
        have e1 : K.mul (K.mul (MaskSum.term K t n P A) (G0 (andB Pm (notB (Xm n P A))))) (G0 B)
            = K.mul (K.mul (G0 (andB Pm (notB (Xm n P A)))) (G0 B)) (MaskSum.term K t n P A) := by
          rw [K.mul_comm (MaskSum.term K t n P A), K.mul_assoc, K.mul_comm (MaskSum.term K t n P A), ← K.mul_assoc]
        have e2 : K.mul (K.mul (MaskSum.term K t n P A) (G0 (andB B (notB (Xm n P A))))) (G0 Pm)
            = K.mul (K.mul (G0 (andB B (notB (Xm n P A)))) (G0 Pm)) (MaskSum.term K t n P A) := by
          rw [K.mul_comm (MaskSum.term K t n P A), K.mul_assoc, K.mul_comm (MaskSum.term K t n P A), ← K.mul_assoc]
        rw [e1, e2]
        exact r'
      · rw [ineg c2]
        have hgA : g A = K.zero := ineg (fun e => c2 e.2)
        have hhA : h A = MaskSum.term K t n P A := ip ⟨c1.1, c1.2, c2⟩
        rw [hgA, hhA, DetChain.zero_mul', K.zero_add, K.mul_assoc]
        exact O.le_refl _
    · rw [ineg c1, DetChain.zero_mul']
      exact rhs_nn
  refine O.le_trans _ _ _ (MaskSum.sumK_le K O _ _ (bools N) (fun A hA => step A (hmem A hA))) ?_
  rw [sumK_add, ← sumK_mul, ← sumK_mul]
  refine O.add_le_add _ _ _ _ ?_ (O.le_refl _)
  exact O.mul_le_mul_right _ _ _ l (G0n Pm)

end Approx

#print axioms Approx.sel_nth
#print axioms Approx.term_dec
#print axioms Approx.off_Xm
#print axioms Approx.disj_of_off
#print axioms Approx.lower_B
#print axioms Approx.upper_P
#print axioms Approx.approx
