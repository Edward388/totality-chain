/-
  ym/Ratio — T45, cycle 37 (Lad1, ℤ₂, any dimension): the partition-function ratio inequality.

  Masks over one plaquette list P; G(n, M) = G n (selL P M); M \ X = andB M (notB X).
    split_pw        Σ_S f S = Σ_{Y ⊆ X} Σ_{Z ⊆ ¬X} f (Y ∪ Z)                 (pointwise split of a mask sum)
    term_union      term n (Y ∪ Z) = t^|Y| · term (n + ∂Y) Z                    (Y, Z disjoint)
    expand_X        G(n, M) = Σ_{Y ⊆ M ∩ X} t^|Y| G(n + ∂Y, M \ X)
    ratio           B ⊆ P:  G(0, P \ X) · G(0, B) ≤ G(0, B \ X) · G(0, P)
  In words: deleting a set X of plaquettes costs relatively more in the larger volume,
  Z(P \ X)/Z(P) ≤ Z(B \ X)/Z(B) — the GKS input for comparing finite-volume expectations.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MaskMono

namespace Ratio

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Count GPerm MaskMono Tail

variable {R : Type} (K : DetChain.CRing R)

theorem ite_iff {α : Type} {c d : Prop} [Decidable c] [Decidable d] (h : c ↔ d) (a b : α) :
    (if c then a else b) = (if d then a else b) := by
  by_cases hc : c
  · rw [ip hc, ip (h.1 hc)]
  · rw [ineg hc, ineg (fun hd => hc (h.2 hd))]

theorem cons_iff (a b : Bool) (x y : List Bool) : (a :: x = b :: y) ↔ (a = b ∧ x = y) :=
  ⟨fun h => ⟨List.head_eq_of_cons_eq h, List.tail_eq_of_cons_eq h⟩, fun h => by rw [h.1, h.2]⟩

theorem head_iff (x s y z : Bool) :
    ((y && x) = y ∧ (z && !x) = z ∧ (y || z) = s) ↔ (y = (s && x) ∧ z = (s && !x)) := by
  cases x <;> cases s <;> cases y <;> cases z <;> decide

theorem decomp_iff : ∀ (X S Y Z : List Bool), S.length = X.length → Y.length = X.length → Z.length = X.length →
    ((andB Y X = Y ∧ andB Z (notB X) = Z ∧ orB Y Z = S) ↔ (Y = andB S X ∧ Z = andB S (notB X)))
  | [], [], [], [], _, _, _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | [], _ :: _, _, _, h, _, _ => absurd h Nat.noConfusion
  | [], [], _ :: _, _, _, h, _ => absurd h Nat.noConfusion
  | [], [], [], _ :: _, _, _, h => absurd h Nat.noConfusion
  | _ :: _, [], _, _, h, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], _, _, h, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, _ :: _, [], _, _, h => absurd h Nat.noConfusion
  | x :: X, s :: S, y :: Y, z :: Z, hS, hY, hZ => by
    have ih := decomp_iff X S Y Z (Nat.succ.inj hS) (Nat.succ.inj hY) (Nat.succ.inj hZ)
    have hh := head_iff x s y z
    show (((y && x) :: andB Y X = y :: Y) ∧ ((z && !x) :: andB Z (notB X) = z :: Z) ∧ ((y || z) :: orB Y Z = s :: S))
      ↔ ((y :: Y = (s && x) :: andB S X) ∧ (z :: Z = (s && !x) :: andB S (notB X)))
    have C := cons_iff
    exact ⟨fun h =>
        have a1 := (C _ _ _ _).1 h.1
        have a2 := (C _ _ _ _).1 h.2.1
        have a3 := (C _ _ _ _).1 h.2.2
        ⟨(C _ _ _ _).2 ⟨(hh.1 ⟨a1.1, a2.1, a3.1⟩).1, (ih.1 ⟨a1.2, a2.2, a3.2⟩).1⟩,
         (C _ _ _ _).2 ⟨(hh.1 ⟨a1.1, a2.1, a3.1⟩).2, (ih.1 ⟨a1.2, a2.2, a3.2⟩).2⟩⟩,
      fun h =>
        have b1 := (C _ _ _ _).1 h.1
        have b2 := (C _ _ _ _).1 h.2
        ⟨(C _ _ _ _).2 ⟨(hh.2 ⟨b1.1, b2.1⟩).1, (ih.2 ⟨b1.2, b2.2⟩).1⟩,
         (C _ _ _ _).2 ⟨(hh.2 ⟨b1.1, b2.1⟩).2.1, (ih.2 ⟨b1.2, b2.2⟩).2.1⟩,
         (C _ _ _ _).2 ⟨(hh.2 ⟨b1.1, b2.1⟩).2.2, (ih.2 ⟨b1.2, b2.2⟩).2.2⟩⟩⟩

theorem len_notB : ∀ x : List Bool, (notB x).length = x.length
  | [] => rfl
  | _ :: x => congrArg Nat.succ (len_notB x)

/-- **Pointwise split of a mask sum.** -/
theorem split_pw (f : List Bool → R) (X : List Bool) :
    sumK K f (bools X.length) = sumK K (fun Y => sumK K (fun Z =>
      if andB Y X = Y ∧ andB Z (notB X) = Z then f (orB Y Z) else K.zero) (bools X.length)) (bools X.length) := by
  let N := X.length
  have hmem := ChangeVar2D.mem_bools_len N
  -- step 1: each term as a selection over S
  have s1 : ∀ Y Z, Y.length = N → Z.length = N →
      (if andB Y X = Y ∧ andB Z (notB X) = Z then f (orB Y Z) else K.zero)
        = sumK K (fun S => if andB Y X = Y ∧ andB Z (notB X) = Z ∧ orB Y Z = S then f S else K.zero) (bools N) := by
    intro Y Z hY hZ
    by_cases c : andB Y X = Y ∧ andB Z (notB X) = Z
    · rw [ip c, ← sel K (f (orB Y Z)) N (orB Y Z) (len_orB N Y Z hY hZ)]
      exact sumK_ext K _ _ (fun S => by
        by_cases e : S = orB Y Z
        · rw [ip e, ip ⟨c.1, c.2, e.symm⟩, e]
        · rw [ineg e, ineg (fun h => e h.2.2.symm)]) _
    · rw [ineg c]
      exact ((sumK_ext K _ _ (fun S => ineg (fun h => c ⟨h.1, h.2.1⟩)) _).trans (sum_zero K _)).symm
  rw [sumK_ext_mem K _ _ (bools N) (fun Y hY => sumK_ext_mem K _ _ (bools N) (fun Z hZ => s1 Y Z (hmem Y hY) (hmem Z hZ)))]
  -- step 2: swap
  rw [sumK_ext K _ _ (fun Y => sumK_swap K _ (bools N) (bools N)), sumK_swap]
  -- step 3: inner = f S
  refine (sumK_ext_mem K _ _ (bools N) (fun S hS => ?_)).symm
  have hSl := hmem S hS
  have e3 : ∀ Y Z, Y.length = N → Z.length = N →
      (if andB Y X = Y ∧ andB Z (notB X) = Z ∧ orB Y Z = S then f S else K.zero)
        = (if Y = andB S X then (if Z = andB S (notB X) then f S else K.zero) else K.zero) := by
    intro Y Z hY hZ
    have iff := decomp_iff X S Y Z hSl hY hZ
    by_cases c1 : Y = andB S X
    · by_cases c2 : Z = andB S (notB X)
      · rw [ip (iff.2 ⟨c1, c2⟩), ip c1, ip c2]
      · rw [ineg (fun h => c2 (iff.1 h).2), ip c1, ineg c2]
    · rw [ineg (fun h => c1 (iff.1 h).1), ineg c1]
  rw [sumK_ext_mem K _ _ (bools N) (fun Y hY => sumK_ext_mem K _ _ (bools N) (fun Z hZ => e3 Y Z (hmem Y hY) (hmem Z hZ)))]
  have hl1 : (andB S X).length = N := (len_andB S X hSl).trans hSl
  have hl2 : (andB S (notB X)).length = N := (len_andB S (notB X) (hSl.trans (len_notB X).symm)).trans hSl
  have e4 : ∀ Y, sumK K (fun Z => if Y = andB S X then (if Z = andB S (notB X) then f S else K.zero) else K.zero) (bools N)
      = (if Y = andB S X then f S else K.zero) := by
    intro Y
    by_cases c1 : Y = andB S X
    · rw [ip c1]
      exact (sumK_ext K _ _ (fun Z => ip c1) _).trans (sel K (f S) N _ hl2)
    · rw [ineg c1]
      exact (sumK_ext K _ _ (fun Z => ineg c1) _).trans (sum_zero K _)
  rw [sumK_ext K _ _ e4]
  exact sel K (f S) N _ hl1

theorem term_union (t : R) : ∀ (P : List (List Nat)) (Y Z : List Bool) (n : List Nat),
    Y.length = P.length → Z.length = P.length → disjM Y Z →
    MaskSum.term K t n P (orB Y Z) = K.mul (pwR K t (cnt Y)) (MaskSum.term K t (zadd n (bdS P Y)) P Z)
  | [], [], [], n, _, _, _ => by
    show (if evenAll n = true then K.one else K.zero) = K.mul K.one (if evenAll (zadd n []) = true then K.one else K.zero)
    rw [AreaLower.zadd_nil, K.one_mul]
  | [], _ :: _, _, _, h, _, _ => absurd h Nat.noConfusion
  | [], [], _ :: _, _, _, h, _ => absurd h Nat.noConfusion
  | _ :: _, [], _, _, h, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], _, _, h, _ => absurd h Nat.noConfusion
  | q :: P, y :: Y, z :: Z, n, hY, hZ, hd => by
    have hY' := Nat.succ.inj hY
    have hZ' := Nat.succ.inj hZ
    cases y <;> cases z
    · exact term_union t P Y Z n hY' hZ' hd.2
    · show K.mul t (MaskSum.term K t (zadd n q) P (orB Y Z))
        = K.mul (pwR K t (cnt Y)) (K.mul t (MaskSum.term K t (zadd (zadd n (bdS P Y)) q) P Z))
      rw [term_union t P Y Z (zadd n q) hY' hZ' hd.2, Decouple.zadd_assoc, AreaLower.zadd_comm q,
        ← Decouple.zadd_assoc, ← K.mul_assoc, K.mul_comm t, K.mul_assoc]
    · show K.mul t (MaskSum.term K t (zadd n q) P (orB Y Z))
        = K.mul (K.mul (pwR K t (cnt Y)) t) (MaskSum.term K t (zadd n (zadd q (bdS P Y))) P Z)
      rw [term_union t P Y Z (zadd n q) hY' hZ' hd.2, Decouple.zadd_assoc, ← K.mul_assoc, K.mul_comm t]
    · exact absurd ⟨rfl, rfl⟩ hd.1

theorem cond_iff : ∀ (X M Y Z : List Bool), M.length = X.length → Y.length = X.length → Z.length = X.length →
    (((andB Y X = Y ∧ andB Z (notB X) = Z) ∧ andB (orB Y Z) M = orB Y Z)
      ↔ (andB Y (andB M X) = Y ∧ andB Z (andB M (notB X)) = Z))
  | [], [], [], [], _, _, _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl⟩, rfl⟩⟩
  | [], _ :: _, _, _, h, _, _ => absurd h Nat.noConfusion
  | [], [], _ :: _, _, _, h, _ => absurd h Nat.noConfusion
  | [], [], [], _ :: _, _, _, h => absurd h Nat.noConfusion
  | _ :: _, [], _, _, h, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], _, _, h, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, _ :: _, [], _, _, h => absurd h Nat.noConfusion
  | x :: X, m :: M, y :: Y, z :: Z, hM, hY, hZ => by
    have ih := cond_iff X M Y Z (Nat.succ.inj hM) (Nat.succ.inj hY) (Nat.succ.inj hZ)
    have hh : (((y && x) = y ∧ (z && !x) = z) ∧ ((y || z) && m) = (y || z)) ↔ ((y && (m && x)) = y ∧ (z && (m && !x)) = z) := by
      cases x <;> cases m <;> cases y <;> cases z <;> decide
    have C := cons_iff
    show (((((y && x) :: andB Y X = y :: Y)) ∧ ((z && !x) :: andB Z (notB X) = z :: Z)) ∧
        (((y || z) && m) :: andB (orB Y Z) M = (y || z) :: orB Y Z))
      ↔ (((y && (m && x)) :: andB Y (andB M X) = y :: Y) ∧ ((z && (m && !x)) :: andB Z (andB M (notB X)) = z :: Z))
    exact ⟨fun h =>
        have a1 := (C _ _ _ _).1 h.1.1
        have a2 := (C _ _ _ _).1 h.1.2
        have a3 := (C _ _ _ _).1 h.2
        ⟨(C _ _ _ _).2 ⟨(hh.1 ⟨⟨a1.1, a2.1⟩, a3.1⟩).1, (ih.1 ⟨⟨a1.2, a2.2⟩, a3.2⟩).1⟩,
         (C _ _ _ _).2 ⟨(hh.1 ⟨⟨a1.1, a2.1⟩, a3.1⟩).2, (ih.1 ⟨⟨a1.2, a2.2⟩, a3.2⟩).2⟩⟩,
      fun h =>
        have b1 := (C _ _ _ _).1 h.1
        have b2 := (C _ _ _ _).1 h.2
        ⟨⟨(C _ _ _ _).2 ⟨(hh.2 ⟨b1.1, b2.1⟩).1.1, (ih.2 ⟨b1.2, b2.2⟩).1.1⟩,
          (C _ _ _ _).2 ⟨(hh.2 ⟨b1.1, b2.1⟩).1.2, (ih.2 ⟨b1.2, b2.2⟩).1.2⟩⟩,
         (C _ _ _ _).2 ⟨(hh.2 ⟨b1.1, b2.1⟩).2, (ih.2 ⟨b1.2, b2.2⟩).2⟩⟩⟩

theorem disj_of : ∀ (X Y Z : List Bool), andB Y X = Y → andB Z (notB X) = Z → disjM Y Z
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _ => trivial
  | x :: X, y :: Y, z :: Z, h1, h2 => by
    have a1 := (cons_iff _ _ _ _).1 h1
    have a2 := (cons_iff _ _ _ _).1 h2
    refine ⟨fun h => ?_, disj_of X Y Z a1.2 a2.2⟩
    have e1 : (y && x) = y := a1.1
    have e2 : (z && !x) = z := a2.1
    rw [h.1] at e1
    rw [h.2] at e2
    cases x
    · exact absurd e1 (by decide)
    · exact absurd e2 (by decide)

/-- **Expansion over a set `X` of plaquettes.** -/
theorem expand_X (t : R) (P : List (List Nat)) (M X : List Bool) (hM : M.length = P.length) (hX : X.length = P.length)
    (n : List Nat) :
    G K t n (selL P M) = sumK K (fun Y => if andB Y (andB M X) = Y then
      K.mul (pwR K t (cnt Y)) (G K t (zadd n (bdS P Y)) (selL P (andB M (notB X)))) else K.zero) (bools P.length) := by
  have hmem := ChangeVar2D.mem_bools_len P.length
  have hMX : (andB M (notB X)).length = P.length := (len_andB M (notB X) (hM.trans (hX.symm.trans (len_notB X).symm))).trans hM
  rw [G_sel K t P M n hM, ← hX, split_pw K _ X, hX]
  refine sumK_ext_mem K _ _ (bools P.length) (fun Y hY => ?_)
  have hYl := hmem Y hY
  by_cases cY : andB Y (andB M X) = Y
  · rw [ip cY, G_sel K t P _ _ hMX, mul_sumK]
    refine sumK_ext_mem K _ _ (bools P.length) (fun Z hZ => ?_)
    have hZl := hmem Z hZ
    have iff := cond_iff X M Y Z (hM.trans hX.symm) (hYl.trans hX.symm) (hZl.trans hX.symm)
    by_cases cZ : andB Z (andB M (notB X)) = Z
    · have c := iff.2 ⟨cY, cZ⟩
      rw [ip c.1, ip c.2, ip cZ]
      exact term_union K t P Y Z n hYl hZl (disj_of X Y Z c.1.1 c.1.2)
    · rw [ineg cZ, DetChain.mul_zero]
      by_cases c1 : andB Y X = Y ∧ andB Z (notB X) = Z
      · rw [ip c1, ineg (fun h => cZ (iff.1 ⟨c1, h⟩).2)]
      · rw [ineg c1]
  · rw [ineg cY]
    refine (sumK_ext_mem K _ _ (bools P.length) (fun Z hZ => ?_)).trans (sum_zero K _)
    have hZl := hmem Z hZ
    have iff := cond_iff X M Y Z (hM.trans hX.symm) (hYl.trans hX.symm) (hZl.trans hX.symm)
    by_cases c1 : andB Y X = Y ∧ andB Z (notB X) = Z
    · rw [ip c1, ineg (fun h => cY (iff.1 ⟨c1, h⟩).1)]
    · rw [ineg c1]

theorem len_bdS (L : Nat) : ∀ (P : List (List Nat)) (Y : List Bool), (∀ q, memL q P → q.length = L) →
    (bdS P Y).length ≤ L
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | q :: P, true :: Y, hP => by
    show (zadd q (bdS P Y)).length ≤ L
    rw [AreaLower.len_zadd_le q _ (by rw [hP q (Or.inl rfl)]; exact len_bdS L P Y (fun r hr => hP r (Or.inr hr))),
      hP q (Or.inl rfl)]
    exact Nat.le_refl L
  | _ :: P, false :: Y, hP => len_bdS L P Y (fun r hr => hP r (Or.inr hr))

theorem leB_andB_mono : ∀ (B Q X : List Bool), leB B Q → leB (andB B X) (andB Q X)
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], _ => trivial
  | b :: B, c :: Q, x :: X, h => ⟨fun e => by
      have k : b = true → c = true := h.1
      cases b <;> cases c <;> cases x <;> first | rfl | exact e | exact absurd (k rfl) Bool.noConfusion,
    leB_andB_mono B Q X h.2⟩

theorem sub_mono : ∀ (Y B Q : List Bool), leB B Q → andB Y B = Y → andB Y Q = Y
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, h => by cases h
  | _ :: _, _ :: _, [], h, _ => h.elim
  | y :: Y, b :: B, c :: Q, h, e => by
    have a := (cons_iff _ _ _ _).1 e
    show (y && c) :: andB Y Q = y :: Y
    rw [sub_mono Y B Q h.2 a.2]
    have k : b = true → c = true := h.1
    have a1 : (y && b) = y := a.1
    cases y <;> cases b <;> cases c <;> first | rfl | exact absurd (k rfl) Bool.noConfusion | exact absurd a1 (by decide)

variable (O : ORing K)

/-- **Ratio inequality**: for masks `B ⊆ Pm`, `Z(Pm \ X) Z(B) ≤ Z(B \ X) Z(Pm)`. -/
theorem ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L)
    (B Pm X : List Bool) (hB : B.length = P.length) (hPm : Pm.length = P.length) (hX : X.length = P.length)
    (hBP : leB B Pm) :
    O.le (K.mul (G K t (zl L) (selL P (andB Pm (notB X)))) (G K t (zl L) (selL P B)))
      (K.mul (G K t (zl L) (selL P (andB B (notB X)))) (G K t (zl L) (selL P Pm))) := by
  have hnX : (notB X).length = P.length := (len_notB X).trans hX
  have hBX : (andB B (notB X)).length = P.length := (len_andB B _ (hB.trans hnX.symm)).trans hB
  have hPX : (andB Pm (notB X)).length = P.length := (len_andB Pm _ (hPm.trans hnX.symm)).trans hPm
  have hle : leB (andB B (notB X)) (andB Pm (notB X)) := leB_andB_mono B Pm (notB X) hBP
  rw [expand_X K t P B X hB hX (zl L), expand_X K t P Pm X hPm hX (zl L), mul_sumK, mul_sumK]
  refine MaskSum.sumK_le K O _ _ (bools P.length) (fun Y hY => ?_)
  have Gn : ∀ n M, O.le K.zero (G K t n (selL P M)) := fun n M => G_nn K O h1 t ht0 _ n
  have pwn : O.le K.zero (pwR K t (cnt Y)) := AreaLower.pw_nn K O t ht0 h1 _
  by_cases cB : andB Y (andB B X) = Y
  · have cP : andB Y (andB Pm X) = Y := sub_mono Y _ _ (leB_andB_mono B Pm X hBP) cB
    rw [ip cB, ip cP]
    let nY := zadd (zl L) (bdS P Y)
    have hnY : nY.length = L :=
      (AreaLower.len_zadd_le (zl L) _ (by rw [len_zl]; exact len_bdS L P Y hP)).trans (len_zl L)
    have mm := mask_mono K O h1 h10 t ht0 ht1 L nY hnY P hP (andB Pm (notB X)) hPX
      (cnt (andB Pm (notB X))) (andB B (notB X)) hBX hle (Nat.le_add_left _ _)
    -- mm : G(nY, B\X) G(0, Pm\X) ≤ G(nY, Pm\X) G(0, B\X)
    have := O.mul_le_mul_right _ _ _ mm pwn
    -- rearrange both sides
    have e1 : K.mul (G K t (zl L) (selL P (andB Pm (notB X)))) (K.mul (pwR K t (cnt Y)) (G K t nY (selL P (andB B (notB X)))))
        = K.mul (K.mul (G K t nY (selL P (andB B (notB X)))) (G K t (zl L) (selL P (andB Pm (notB X))))) (pwR K t (cnt Y)) := by
      rw [K.mul_comm (pwR K t (cnt Y)), ← K.mul_assoc, K.mul_comm (G K t (zl L) _)]
    have e2 : K.mul (G K t (zl L) (selL P (andB B (notB X)))) (K.mul (pwR K t (cnt Y)) (G K t nY (selL P (andB Pm (notB X)))))
        = K.mul (K.mul (G K t nY (selL P (andB Pm (notB X)))) (G K t (zl L) (selL P (andB B (notB X))))) (pwR K t (cnt Y)) := by
      rw [K.mul_comm (pwR K t (cnt Y)), ← K.mul_assoc, K.mul_comm (G K t (zl L) _)]
    show O.le (K.mul (G K t (zl L) (selL P (andB Pm (notB X)))) (K.mul (pwR K t (cnt Y)) (G K t nY (selL P (andB B (notB X))))))
      (K.mul (G K t (zl L) (selL P (andB B (notB X)))) (K.mul (pwR K t (cnt Y)) (G K t nY (selL P (andB Pm (notB X))))))
    rw [e1, e2]
    exact this
  · rw [ineg cB, DetChain.mul_zero]
    by_cases cP : andB Y (andB Pm X) = Y
    · rw [ip cP]; exact O.mul_nonneg _ _ (Gn _ _) (O.mul_nonneg _ _ pwn (Gn _ _))
    · rw [ineg cP, DetChain.mul_zero]; exact O.le_refl _

end Ratio

#print axioms Ratio.head_iff
#print axioms Ratio.decomp_iff
#print axioms Ratio.split_pw
#print axioms Ratio.term_union
#print axioms Ratio.cond_iff
#print axioms Ratio.disj_of
#print axioms Ratio.expand_X
#print axioms Ratio.len_bdS
#print axioms Ratio.sub_mono
#print axioms Ratio.ratio
