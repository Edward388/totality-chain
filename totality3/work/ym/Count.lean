/-
  ym/Count — T45, cycle 33 (Lad1, any dimension): the connected-set sum is bounded by (1 + y)^(number of seeds).

  D σ U = Σ_{A ⊆ U, A σ-connected} x^|A|  (masks over the plaquette list P).
    split_at        Σ_A f A = Σ_{A : A_v = false} (f A + f (A ∪ {v}))
    D_rec           D σ U ≤ D σ (U \ v) + x · D σ' (U \ v),   σ' q = σ q ∨ (q touches q_v)        (any v ∈ U)
    D_bound         if every plaquette touches at most Dg plaquettes of P and x (1 + y)^Dg ≤ y, then
                      D σ U ≤ (1 + y)^(number of seeds in U)
  This bound depends only on the number of seeds (plaquettes touching the loop), not on the lattice.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Seeds
import ym.Tail

namespace Count

open YMChain LinkIntegral MaskSum Closure Factor Seeds

variable {R : Type} (K : DetChain.CRing R)

/-! ### Pointwise list facts -/

theorem ext_nth (x y : List Bool) (h : x.length = y.length) (hp : ∀ i, nthB x i = nthB y i) : x = y :=
  leB_antisymm x y (leB_of x y h (fun i hi => (hp i) ▸ hi)) (leB_of y x h.symm (fun i hi => (hp i).symm ▸ hi))

theorem len_andB : ∀ x y : List Bool, x.length = y.length → (andB x y).length = x.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h Nat.noConfusion
  | _ :: x, _ :: y, h => congrArg Nat.succ (len_andB x y (Nat.succ.inj h))

theorem cnt_upd_true : ∀ (A : List Bool) (v : Nat), v < A.length → nthB A v = false → cnt (upd A v true) = cnt A + 1
  | [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | false :: _, 0, _, _ => rfl
  | true :: _, 0, _, h => absurd h Bool.noConfusion
  | true :: A, v + 1, hv, h => by
    show cnt (upd A v true) + 1 = cnt A + 1 + 1
    rw [cnt_upd_true A v (Nat.lt_of_succ_lt_succ hv) h]
  | false :: A, v + 1, hv, h => cnt_upd_true A v (Nat.lt_of_succ_lt_succ hv) h

theorem cnt_upd_false : ∀ (A : List Bool) (v : Nat), v < A.length → nthB A v = true → cnt (upd A v false) + 1 = cnt A
  | [], _, h, _ => absurd h (Nat.not_lt_zero _)
  | true :: _, 0, _, _ => rfl
  | false :: _, 0, _, h => absurd h Bool.noConfusion
  | true :: A, v + 1, hv, h => by
    show cnt (upd A v false) + 1 + 1 = cnt A + 1
    rw [cnt_upd_false A v (Nat.lt_of_succ_lt_succ hv) h]
  | false :: A, v + 1, hv, h => cnt_upd_false A v (Nat.lt_of_succ_lt_succ hv) h

theorem andB_upd : ∀ (U M : List Bool) (v : Nat), U.length = M.length →
    andB (upd U v false) M = upd (andB U M) v false
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => absurd h Nat.noConfusion
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: U, _ :: M, v + 1, h => by
    show _ :: andB (upd U v false) M = _ :: upd (andB U M) v false
    rw [andB_upd U M v (Nat.succ.inj h)]

theorem cnt_andB_or : ∀ U M1 M2 : List Bool, cnt (andB U (orB M1 M2)) ≤ cnt (andB U M1) + cnt M2
  | [], _, _ => Nat.zero_le _
  | _ :: _, [], _ => Nat.zero_le _
  | _ :: _, _ :: _, [] => Nat.zero_le _
  | u :: U, a :: M1, b :: M2 => by
    have ih := cnt_andB_or U M1 M2
    cases u <;> cases a <;> cases b
    · exact ih
    · exact Nat.le_succ_of_le ih
    · exact ih
    · exact Nat.le_succ_of_le ih
    · exact ih
    · show cnt _ + 1 ≤ cnt (andB U M1) + (cnt M2 + 1); exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt (andB U M1) + 1 + cnt M2; rw [Nat.succ_add]; exact Nat.succ_le_succ ih
    · show cnt _ + 1 ≤ cnt (andB U M1) + 1 + (cnt M2 + 1)
      rw [Nat.succ_add]; exact Nat.succ_le_succ (Nat.le_succ_of_le ih)

theorem map_or (σ τ : List Nat → Bool) : ∀ P : List (List Nat),
    P.map (fun q => σ q || τ q) = orB (P.map σ) (P.map τ)
  | [] => rfl
  | q :: P => by
    show (σ q || τ q) :: P.map (fun q => σ q || τ q) = (σ q || τ q) :: orB (P.map σ) (P.map τ)
    rw [map_or σ τ P]

theorem nth_map (σ : List Nat → Bool) : ∀ (P : List (List Nat)) (i : Nat), i < P.length → nthB (P.map σ) i = σ (nthL P i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: P, i + 1, h => nth_map σ P i (Nat.lt_of_succ_lt_succ h)

theorem cnt_pos : ∀ x : List Bool, cnt x ≠ 0 → ∃ v, v < x.length ∧ nthB x v = true
  | [], h => absurd rfl h
  | true :: _, _ => ⟨0, Nat.succ_pos _, rfl⟩
  | false :: x, h => by
    obtain ⟨v, hv, h'⟩ := cnt_pos x h
    exact ⟨v + 1, Nat.succ_lt_succ hv, h'⟩

theorem cnt_of_nth : ∀ (M : List Bool) (i : Nat), nthB M i = true → 1 ≤ cnt M
  | [], _, h => absurd h Bool.noConfusion
  | true :: _, _, _ => Nat.succ_le_succ (Nat.zero_le _)
  | false :: _, 0, h => absurd h Bool.noConfusion
  | false :: M, i + 1, h => cnt_of_nth M i h

theorem len_map (σ : List Nat → Bool) : ∀ P : List (List Nat), (P.map σ).length = P.length
  | [] => rfl
  | _ :: P => congrArg Nat.succ (len_map σ P)

theorem cnt_fz : ∀ L, cnt (fz L) = 0
  | 0 => rfl
  | L + 1 => cnt_fz L

theorem len_fz : ∀ L, (fz L).length = L
  | 0 => rfl
  | L + 1 => congrArg Nat.succ (len_fz L)

/-! ### Splitting a mask sum at one coordinate -/

theorem split_at (f : List Bool → R) : ∀ (N v : Nat), v < N →
    sumK K f (bools N) = sumK K (fun A => if nthB A v = false then K.add (f A) (f (upd A v true)) else K.zero) (bools N)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, 0, _ => by
    show sumK K f ((bools N).map (List.cons true) ++ (bools N).map (List.cons false))
      = sumK K _ ((bools N).map (List.cons true) ++ (bools N).map (List.cons false))
    rw [sumK_app, sumK_app, MaskSum.sumK_map, MaskSum.sumK_map, MaskSum.sumK_map, MaskSum.sumK_map]
    have e1 : sumK K (fun A => if nthB (true :: A) 0 = false then K.add (f (true :: A)) (f (upd (true :: A) 0 true))
        else K.zero) (bools N) = K.zero :=
      (sumK_ext K _ _ (fun A => ineg (fun e => Bool.noConfusion e)) _).trans (sum_zero K _)
    have e2 : sumK K (fun A => if nthB (false :: A) 0 = false then K.add (f (false :: A)) (f (upd (false :: A) 0 true))
        else K.zero) (bools N) = sumK K (fun A => K.add (f (false :: A)) (f (true :: A))) (bools N) :=
      sumK_ext K _ _ (fun A => ip rfl) _
    rw [e1, e2, K.zero_add, sumK_add, K.add_comm]
  | N + 1, v + 1, hv => by
    show sumK K f ((bools N).map (List.cons true) ++ (bools N).map (List.cons false))
      = sumK K _ ((bools N).map (List.cons true) ++ (bools N).map (List.cons false))
    rw [sumK_app, sumK_app, MaskSum.sumK_map, MaskSum.sumK_map, MaskSum.sumK_map, MaskSum.sumK_map,
      split_at (fun A => f (true :: A)) N v (Nat.lt_of_succ_lt_succ hv),
      split_at (fun A => f (false :: A)) N v (Nat.lt_of_succ_lt_succ hv)]
    rfl

/-! ### The recursion -/

def D (x : R) (σ : List Nat → Bool) (P : List (List Nat)) (U : List Bool) : R :=
  sumK K (fun A => if andB A U = A ∧ clS σ P A = A then pwR K x (cnt A) else K.zero) (bools P.length)

variable (O : ORing K)

theorem D_nn (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (σ : List Nat → Bool) (P : List (List Nat))
    (U : List Bool) : O.le K.zero (D K x σ P U) := by
  have := MaskSum.sumK_le K O (fun _ => K.zero)
    (fun A => if andB A U = A ∧ clS σ P A = A then pwR K x (cnt A) else K.zero) (bools P.length) (fun A _ => by
      by_cases e : andB A U = A ∧ clS σ P A = A
      · rw [ip e]; exact AreaLower.pw_nn K O x hx h1 _
      · rw [ineg e]; exact O.le_refl _)
  rw [sum_zero] at this
  exact this

/-- **One step of the recursion**, at any `v ∈ U`. -/
theorem D_rec (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (σ : List Nat → Bool) (P : List (List Nat))
    (U : List Bool) (hU : U.length = P.length) (v : Nat) (hv : v < P.length) :
    O.le (D K x σ P U)
      (K.add (D K x σ P (upd U v false)) (K.mul x (D K x (fun q => σ q || touch q (nthL P v)) P (upd U v false)))) := by
  let σ' : List Nat → Bool := fun q => σ q || touch q (nthL P v)
  let U1 := upd U v false
  have hU1 : U1.length = P.length := (len_upd U v false).trans hU
  let f : List Bool → R := fun A => if andB A U = A ∧ clS σ P A = A then pwR K x (cnt A) else K.zero
  let g1 : List Bool → R := fun A => if andB A U1 = A ∧ clS σ P A = A then pwR K x (cnt A) else K.zero
  let g2 : List Bool → R := fun A => if andB A U1 = A ∧ clS σ' P A = A then pwR K x (cnt A) else K.zero
  have g1nn : ∀ A, O.le K.zero (g1 A) := fun A => by
    show O.le K.zero (if _ then _ else _)
    by_cases e : andB A U1 = A ∧ clS σ P A = A
    · rw [ip e]; exact AreaLower.pw_nn K O x hx h1 _
    · rw [ineg e]; exact O.le_refl _
  have g2nn : ∀ A, O.le K.zero (g2 A) := fun A => by
    show O.le K.zero (if _ then _ else _)
    by_cases e : andB A U1 = A ∧ clS σ' P A = A
    · rw [ip e]; exact AreaLower.pw_nn K O x hx h1 _
    · rw [ineg e]; exact O.le_refl _
  show O.le (sumK K f (bools P.length)) (K.add (sumK K g1 (bools P.length)) (K.mul x (sumK K g2 (bools P.length))))
  rw [split_at K f P.length v hv, mul_sumK, ← sumK_add]
  refine MaskSum.sumK_le K O _ _ (bools P.length) (fun A hA => ?_)
  have hAl := ChangeVar2D.mem_bools_len P.length A hA
  by_cases hAv : nthB A v = false
  · rw [ip hAv]
    -- subset conditions agree off v
    have sub_iff : andB A U = A → andB A U1 = A := fun h => by
      refine ext_nth _ _ ((len_andB A U1 (hAl.trans hU1.symm))) (fun i => ?_)
      rw [nth_andB]
      show (nthB A i && nthB (upd U v false) i) = nthB A i
      rw [nth_upd U v false i (by rw [hU]; exact hv)]
      by_cases e : i = v
      · rw [ip e, e, hAv]; rfl
      · rw [ineg e]
        have := congrArg (fun z => nthB z i) h
        simp only [nth_andB] at this
        exact this
    have t1 : O.le (f A) (g1 A) := by
      show O.le (if _ then _ else _) (if _ then _ else _)
      by_cases e : andB A U = A ∧ clS σ P A = A
      · rw [ip e, ip ⟨sub_iff e.1, e.2⟩]; exact O.le_refl _
      · rw [ineg e]; exact g1nn A
    have t2 : O.le (f (upd A v true)) (K.mul x (g2 A)) := by
      show O.le (if _ then _ else _) (K.mul x (if _ then _ else _))
      by_cases e : andB (upd A v true) U = upd A v true ∧ clS σ P (upd A v true) = upd A v true
      · have hsubU : andB A U = A := by
          refine ext_nth _ _ (len_andB A U (hAl.trans hU.symm)) (fun i => ?_)
          rw [nth_andB]
          have := congrArg (fun z => nthB z i) e.1
          simp only [nth_andB] at this
          rw [nth_upd A v true i (by rw [hAl]; exact hv)] at this
          by_cases ei : i = v
          · rw [ei, hAv]; rfl
          · rw [ineg ei] at this; exact this
        have hcon := remove_seed σ P A hAl v hv hAv e.2
        rw [ip e, ip ⟨sub_iff hsubU, hcon⟩, cnt_upd_true A v (by rw [hAl]; exact hv) hAv]
        show O.le (K.mul (pwR K x (cnt A)) x) (K.mul x (pwR K x (cnt A)))
        rw [K.mul_comm]; exact O.le_refl _
      · rw [ineg e]; exact O.mul_nonneg _ _ hx (g2nn A)
    exact O.add_le_add _ _ _ _ t1 t2
  · rw [ineg hAv]
    have := O.add_le_add _ _ _ _ (g1nn A) (O.mul_nonneg _ _ hx (g2nn A))
    rw [K.zero_add] at this
    exact this

/-! ### The bound -/

theorem pw_mono (h1 : O.le K.zero K.one) (z : R) (hz : O.le K.one z) : ∀ a j, O.le (pwR K z a) (pwR K z (a + j))
  | a, 0 => O.le_refl _
  | a, j + 1 => by
    have ih := pw_mono h1 z hz a j
    have hz0 : O.le K.zero z := O.le_trans _ _ _ h1 hz
    have := O.mul_le_mul_right _ _ _ hz (AreaLower.pw_nn K O z hz0 h1 (a + j))
    rw [K.one_mul, K.mul_comm] at this
    exact O.le_trans _ _ _ ih this

theorem D_base (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) (σ : List Nat → Bool) (P : List (List Nat))
    (U : List Bool) (hU : U.length = P.length) (hs : cnt (andB U (P.map σ)) = 0) : O.le (D K x σ P U) K.one := by
  show O.le (sumK K _ (bools P.length)) K.one
  have hnos : ∀ A, A.length = P.length → andB A U = A → ∀ i, i < P.length → nthB A i = true → σ (nthL P i) = false := by
    intro A _ hsub i hi hAi
    cases e : σ (nthL P i) with
    | false => rfl
    | true =>
      have hUi : nthB U i = true := by
        have := congrArg (fun z => nthB z i) hsub
        simp only [nth_andB] at this
        rw [hAi] at this
        cases eU : nthB U i
        · rw [eU] at this; exact absurd this Bool.noConfusion
        · rfl
      have : nthB (andB U (P.map σ)) i = true := by rw [nth_andB, hUi, nth_map σ P i hi, e]; rfl
      have hle := cnt_of_nth _ i this
      rw [hs] at hle
      exact absurd hle (Nat.not_succ_le_zero 0)
  have hterm : ∀ A, memL A (bools P.length) →
      O.le (if andB A U = A ∧ clS σ P A = A then pwR K x (cnt A) else K.zero)
        (if A = fz P.length then K.one else K.zero) := by
    intro A hA
    have hAl := ChangeVar2D.mem_bools_len P.length A hA
    by_cases e : andB A U = A ∧ clS σ P A = A
    · have hz : A = fz P.length := by
        have := no_seed σ P A hAl (hnos A hAl e.1)
        rw [e.2] at this
        exact this
      rw [ip e, ip hz, hz, cnt_fz]
      exact O.le_refl _
    · rw [ineg e]
      by_cases hz : A = fz P.length
      · rw [ip hz]; exact h1
      · rw [ineg hz]; exact O.le_refl _
  have := MaskSum.sumK_le K O _ _ (bools P.length) hterm
  rw [sel K K.one P.length (fz P.length) (len_fz _)] at this
  exact this

/-- **The connected-set sum is bounded by the number of seeds.** -/
theorem D_bound (h1 : O.le K.zero K.one) (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (P : List (List Nat)) (Dg : Nat)
    (hdeg : ∀ v, v < P.length → cnt (P.map (fun q => touch q (nthL P v))) ≤ Dg)
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y) :
    ∀ (fuel : Nat) (σ : List Nat → Bool) (U : List Bool), U.length = P.length → cnt U ≤ fuel →
      O.le (D K x σ P U) (pwR K (K.add K.one y) (cnt (andB U (P.map σ)))) := by
  have hz1 : O.le K.one (K.add K.one y) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) hy
    rw [DetChain.add_zero'] at this
    exact this
  have hz0 : O.le K.zero (K.add K.one y) := O.le_trans _ _ _ h1 hz1
  intro fuel
  induction fuel with
  | zero =>
    intro σ U hU hc
    have hc0 : cnt U = 0 := Nat.le_zero.mp hc
    have hs : cnt (andB U (P.map σ)) = 0 := by
      have := leB_cnt _ _ (andB_le U (P.map σ) (hU.trans (len_map _ P).symm))
      rw [hc0] at this
      exact Nat.le_zero.mp this
    rw [hs]
    exact D_base K O h1 x hx σ P U hU hs
  | succ fuel ih =>
    intro σ U hU hc
    by_cases hs : cnt (andB U (P.map σ)) = 0
    · rw [hs]; exact D_base K O h1 x hx σ P U hU hs
    · obtain ⟨v, hv, hvt⟩ := cnt_pos _ hs
      have hvl : v < P.length := by
        rw [len_andB U _ (hU.trans (len_map _ P).symm), hU] at hv; exact hv
      have hUv : nthB U v = true := by
        rw [nth_andB] at hvt
        cases e : nthB U v
        · rw [e] at hvt; exact absurd hvt Bool.noConfusion
        · rfl
      let U1 := upd U v false
      have hU1 : U1.length = P.length := (len_upd U v false).trans hU
      have hcU1 : cnt U1 ≤ fuel := by
        have := cnt_upd_false U v (by rw [hU]; exact hvl) hUv
        rw [← this] at hc
        exact Nat.le_of_succ_le_succ hc
      let s := cnt (andB U (P.map σ))
      have hs1 : cnt (andB U1 (P.map σ)) + 1 = s := by
        show cnt (andB (upd U v false) (P.map σ)) + 1 = s
        rw [andB_upd U _ v (hU.trans (len_map _ P).symm)]
        exact cnt_upd_false _ v (by rw [len_andB U _ (hU.trans (len_map _ P).symm), hU]; exact hvl) hvt
      let σ' : List Nat → Bool := fun q => σ q || touch q (nthL P v)
      have hs2 : cnt (andB U1 (P.map σ')) ≤ cnt (andB U1 (P.map σ)) + Dg := by
        have e : P.map σ' = orB (P.map σ) (P.map (fun q => touch q (nthL P v))) := map_or σ _ P
        rw [e]
        exact Nat.le_trans (cnt_andB_or _ _ _) (Nat.add_le_add_left (hdeg v hvl) _)
      have r := D_rec K O h1 x hx σ P U hU v hvl
      have b1 := ih σ U1 hU1 hcU1
      have b2 := ih σ' U1 hU1 hcU1
      let s1 := cnt (andB U1 (P.map σ))
      have b2' : O.le (D K x σ' P U1) (pwR K (K.add K.one y) (s1 + Dg)) := by
        refine O.le_trans _ _ _ b2 ?_
        obtain ⟨j, hj⟩ := Nat.le.dest hs2
        rw [← hj]
        exact pw_mono K O h1 _ hz1 _ j
      -- combine
      have c1 := O.add_le_add _ _ _ _ b1 (O.mul_le_mul_right _ _ _ b2' hx)
      have c1' : O.le (D K x σ P U)
          (K.add (pwR K (K.add K.one y) s1) (K.mul (pwR K (K.add K.one y) (s1 + Dg)) x)) := by
        refine O.le_trans _ _ _ r ?_
        rw [K.mul_comm x (D K x σ' P U1)]
        exact c1
      refine O.le_trans _ _ _ c1' ?_
      have hs1' : cnt (andB U (P.map σ)) = s1 + 1 := hs1.symm
      rw [hs1', GKS.pwR_add, K.mul_assoc]
      let z := K.add K.one y
      let p := pwR K z s1
      let a := K.mul (pwR K z Dg) x
      have hb : O.le (K.add K.one a) z := by
        show O.le (K.add K.one (K.mul (pwR K z Dg) x)) (K.add K.one y)
        rw [K.mul_comm]; exact O.add_le_add _ _ _ _ (O.le_refl _) hxy
      have hm := O.mul_le_mul_right _ _ _ hb (AreaLower.pw_nn K O z hz0 h1 s1)
      have e1 : K.mul (K.add K.one a) p = K.add p (K.mul p a) := by
        rw [K.mul_comm, K.distrib, K.mul_comm p K.one, K.one_mul]
      have e2 : K.mul z p = pwR K z (s1 + 1) := K.mul_comm _ _
      rw [e1, e2] at hm
      exact hm

end Count

#print axioms Count.ext_nth
#print axioms Count.cnt_andB_or
#print axioms Count.split_at
#print axioms Count.D_rec
#print axioms Count.D_base
#print axioms Count.D_bound
