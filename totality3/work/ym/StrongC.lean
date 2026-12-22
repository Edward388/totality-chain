/-
  ym/StrongC — T45C-g5 step g5-9d: the strong-coupling constants exist, uniformly in the truncation order, in the box and
  in the gauge group.  For every u with 0 < u ≤ 1 and 98 u < 1 there is β₀ > 0 such that the data Sm of ym/GapInf hold
  for every 0 ≤ β ≤ β₀ (strong_ex).  With E = β₀/(1 − β₀) all truncated sums satisfy Σ_{1≤k≤N} β^k/k! ≤ E, so
  m_N = 1 − Σ ≥ 1 − E ≥ 1/2, κ_N = 1/m_N ≤ 2; y = 1 and x = 2^{-96} satisfy x (1 + y)^96 ≤ y, and E is chosen with
  3 E 4^97 = u x.  Consequence (strong_gap): for rationals 0 ≤ ρ ≤ 1 and u ≤ ρ² as above there
  is β₀ > 0 such that for every gauge group with a Haar integral, every 0 ≤ β ≤ β₀, every local observable F₀, every
  time a ≥ 2 and every step st, the infinite-volume correlations satisfy
  ρ^st C(O_a, O*_a) ≥ C(O_a, O*_{a + st}).  The hypotheses on u, ρ hold for instance for ρ = 1/8, u = 1/128.
    cf_le1       1/k! ≤ 1
    eA_le        Σ_{1≤k≤N} β^k/k! + E β^N ≤ E
    strong_ex    the constants
    strong_gap   the gap at strong coupling
  Lean 4 core only, no axioms.
-/
import ym.LocInf
import ym.PwExp

namespace StrongC

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP LinkIntegral
  Indep BoxComp BoxConv GapInf GapWilsonLim LinkShift LocFam LocInf

/-- a ≤ b from b − a = c ≥ 0 -/
theorem le_of (a b c : Q) (e : c = ratR.add b (ratR.neg a)) (h : ratO.le ratR.zero c) : ratO.le a b :=
  RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ e h)

theorem sub0 {a b : Q} (h : ratO.le a b) : ratO.le ratR.zero (ratR.add b (ratR.neg a)) := TMZ.nn_sub_of_le ratR ratO _ _ h

theorem cast_nn : ∀ n, ratO.le ratR.zero (castN ratR n)
  | 0 => ratO.le_refl _
  | n + 1 => TMZ.nn_add ratR ratO _ _ one_nn (cast_nn n)

/-- 1/k! ≤ 1 -/
theorem cf_le1 : ∀ k, ratO.le (ExpRat.cfQ k) ratR.one
  | 0 => ratO.le_refl _
  | k + 1 => by
    have ih := cf_le1 k
    have hc := LibExpCauchy.cast_succ_pos ratR ratPos ratOF ExpRat.one_ne k
    have hi := ratOF.mul_inv (castN ratR (k + 1)) hc.2
    have hi0 : ratO.le ratR.zero (ratOF.inv (castN ratR (k + 1))) := le0 (LibOF.nn_inv ratR ratPos ratOF _ hc.1 hc.2)
    show ratO.le (ratR.mul (ratR.mul (ExpRat.cfQ k) ratR.one) (ratOF.inv (castN ratR (k + 1)))) ratR.one
    have hi' : ratR.mul (ratR.add ratR.one (castN ratR k)) (ratOF.inv (castN ratR (k + 1))) = ratR.one := hi
    have kn := cast_nn k
    generalize ratOF.inv (castN ratR (k + 1)) = i at hi' hi0 ⊢
    generalize castN ratR k = n at hi' kn
    generalize ExpRat.cfQ k = c at ih ⊢
    refine le_of _ _ (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg c)) i) (ratR.mul n i)) ?_
      (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (sub0 ih) hi0) (ratO.mul_nonneg _ _ kn hi0))
    have t : ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg c)) i) (ratR.mul n i) =
        ratR.add (ratR.mul (ratR.add ratR.one n) i) (ratR.neg (ratR.mul (ratR.mul c ratR.one) i)) := by lib_ring
    rw [t, hi']

/-- **the truncated sums are bounded, uniformly in the order** -/
theorem eA_le (β E : Q) (hβ : ratO.le ratR.zero β) (hE : ratO.le ratR.zero E)
    (h : ratO.le (ratR.mul β (ratR.add ratR.one E)) E) : ∀ N, ratO.le (ratR.add (eA β N) (ratR.mul E (pwR ratR β N))) E
  | 0 => by
    show ratO.le (ratR.add (ratR.add ratR.zero ratR.zero) (ratR.mul E ratR.one)) E
    have e : ratR.add (ratR.add ratR.zero ratR.zero) (ratR.mul E ratR.one) = E := by lib_ring
    rw [e]
    exact ratO.le_refl E
  | N + 1 => by
    have ih := eA_le β E hβ hE h N
    have hp := pw_nnG ratR ratO one_nn β hβ N
    have hc := cf_le1 (N + 1)
    show ratO.le (ratR.add (ratR.add (eA β N) (ratR.mul (ExpRat.cfQ (N + 1)) (ratR.mul (pwR ratR β N) β)))
      (ratR.mul E (ratR.mul (pwR ratR β N) β))) E
    generalize ExpRat.cfQ (N + 1) = c at hc ⊢
    generalize eA β N = s at ih ⊢
    generalize pwR ratR β N = p at ih hp ⊢
    exact le_of _ _ (ratR.add (ratR.add (ratR.add E (ratR.neg (ratR.add s (ratR.mul E p))))
        (ratR.mul (ratR.add ratR.one (ratR.neg c)) (ratR.mul p β)))
        (ratR.mul p (ratR.add E (ratR.neg (ratR.mul β (ratR.add ratR.one E)))))) (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ (sub0 ih) (ratO.mul_nonneg _ _ (sub0 hc) (ratO.mul_nonneg _ _ hp hβ)))
        (ratO.mul_nonneg _ _ hp (sub0 h)))

/-- x ≠ 0 if x + x ≥ 1 -/
theorem ne_of_half (x : Q) (h : ratO.le ratR.one (ratR.add x x)) : x ≠ ratR.zero := fun e => by
  rw [e, show ratR.add ratR.zero ratR.zero = ratR.zero by lib_ring] at h
  exact HaarGenS.one_ne (ratO.le_antisymm _ _ h one_nn)

/-- the data of one order from the bound ε ≤ E -/
theorem sc_of (β u x y E P : Q) (N : Nat) (hβ : ratO.le ratR.zero β) (hu0 : ratO.le ratR.zero u) (hu1 : ratO.le u ratR.one)
    (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) (hE1 : ratO.le (ratR.add E E) ratR.one)
    (heE : ratO.le (eA β N) E) (eP : P = pwR ratR (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (4 * 24 + 1))
    (hsm : ratO.le (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (ratR.mul E P)) (ratR.mul u x))
    (hxy : ratO.le (ratR.mul x (pwR ratR (ratR.add ratR.one y) (4 * 24))) y) :
    SC β N (ratR.add ratR.one (ratR.neg (eA β N))) (invQ (ratR.add ratR.one (ratR.neg (eA β N)))) u x y ∧
      ratO.le (invQ (ratR.add ratR.one (ratR.neg (eA β N)))) (ratR.add ratR.one ratR.one) := by
  have ε0 := eA_nn β hβ N
  obtain ⟨m, em⟩ : ∃ m : Q, m = ratR.add ratR.one (ratR.neg (eA β N)) := ⟨_, rfl⟩
  rw [← em]
  have hme : ratR.add m (eA β N) = ratR.one := by rw [em]; generalize eA β N = t; lib_ring
  generalize hε : eA β N = ε at ε0 heE hme em
  have hm2 : ratO.le ratR.one (ratR.add m m) := by
    rw [em]
    exact le_of _ _ (ratR.add (ratR.add ratR.one (ratR.neg (ratR.add E E)))
        (ratR.add (ratR.add E (ratR.neg ε)) (ratR.add E (ratR.neg ε)))) (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (sub0 hE1) (TMZ.nn_add ratR ratO _ _ (sub0 heE) (sub0 heE)))
  have hmne := ne_of_half m hm2
  have hε1 : ratO.le ε ratR.one := by
    have hE0 : ratO.le ratR.zero E := ratO.le_trans _ _ _ ε0 heE
    exact le_of _ _ (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg (ratR.add E E))) E) (ratR.add E (ratR.neg ε))) (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ (sub0 hE1) hE0) (sub0 heE))
  have hm0 : ratO.le ratR.zero m := by rw [em]; exact sub0 hε1
  have hm1 : ratO.le m ratR.one := by rw [em]; exact le_of _ _ ε (by lib_ring) ε0
  have hκ0 := PlaqW.inv_nn m hm0 hmne
  have hκm : ratR.mul m (invQ m) = ratR.one := mul_invQ m hmne
  generalize invQ m = κ at hκ0 hκm ⊢
  have hκ1 : ratO.le ratR.one κ := by
    refine le_of _ _ (ratR.mul κ (ratR.add ratR.one (ratR.neg m))) ?_ (ratO.mul_nonneg _ _ hκ0 (sub0 hm1))
    have t : ratR.mul κ (ratR.add ratR.one (ratR.neg m)) = ratR.add κ (ratR.neg (ratR.mul m κ)) := by lib_ring
    rw [t, hκm]
  have hκ2 : ratO.le κ (ratR.add ratR.one ratR.one) := by
    refine le_of _ _ (ratR.mul κ (ratR.add (ratR.add m m) (ratR.neg ratR.one))) ?_ (ratO.mul_nonneg _ _ hκ0 (sub0 hm2))
    have t : ratR.mul κ (ratR.add (ratR.add m m) (ratR.neg ratR.one)) =
        ratR.add (ratR.add (ratR.mul m κ) (ratR.mul m κ)) (ratR.neg κ) := by lib_ring
    rw [t, hκm]
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have hpw : ratO.le (pwR ratR (ratR.mul κ κ) (4 * 24 + 1)) P := by
    rw [eP]
    exact pw_mono' ratR ratO one_nn _ _ (ratO.mul_nonneg _ _ hκ0 hκ0) (mul_mono ratR ratO _ _ _ _ hκ0 hκ2 hκ0 hκ2) _
  have hpw0 : ratO.le ratR.zero (pwR ratR (ratR.mul κ κ) (4 * 24 + 1)) :=
    pw_nnG ratR ratO one_nn _ (ratO.mul_nonneg _ _ hκ0 hκ0) _
  have hs1 : ratO.le (ratR.add (ratR.add ε ε) (ratR.mul ε ε)) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) E) :=
    le_of _ _ (ratR.add (ratR.mul ε (ratR.add ratR.one (ratR.neg ε)))
      (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (ratR.add E (ratR.neg ε)))) (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ ε0 (sub0 hε1))
        (ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ one_nn h2) (sub0 heE)))
  have hs0 : ratO.le ratR.zero (ratR.add (ratR.add ε ε) (ratR.mul ε ε)) :=
    TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ ε0 ε0) (ratO.mul_nonneg _ _ ε0 ε0)
  have hs2 := mul_mono ratR ratO _ _ _ _ hs0 hs1 hpw0 hpw
  have ea : ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) E) P =
      ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (ratR.mul E P) := by lib_ring
  rw [ea] at hs2
  exact ⟨{
    hβ := hβ
    hmε := by rw [hε]; exact hme
    hm := hm0
    hmne := hmne
    hm1 := hm1
    hκ1 := hκ1
    hκm := (ratR.mul_comm κ m).trans hκm
    hu0 := hu0
    hu1 := hu1
    hx := hx
    hy := hy
    hsmall := by rw [hε]; exact ratO.le_trans _ _ _ hs2 hsm
    hxy := hxy }, hκ2⟩

/-- **the strong-coupling constants exist** -/
theorem strong_ex (u : Q) (hu : qpos u) (hu1 : ratO.le u ratR.one)
    (h98 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR (4 * 24 + 2))))) :
    ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 →
      ∃ (mf κf : Nat → Q) (ms κs x y : Q), Sm β mf κf ms κs u x y := by
  have hu0 := le0 hu.1
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have h12 : ratO.le ratR.one (ratR.add ratR.one ratR.one) := le_of _ _ ratR.one (by lib_ring) one_nn
  have h14 : ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) :=
    le_of _ _ (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (by lib_ring) (TMZ.nn_add ratR ratO _ _ one_nn h2)
  have pos1 : ∀ z : Q, ratO.le ratR.one z → ratO.le ratR.zero z ∧ z ≠ ratR.zero := fun z hz =>
    ⟨ratO.le_trans _ _ _ one_nn hz, fun e => by
      rw [e] at hz
      exact HaarGenS.one_ne (ratO.le_antisymm _ _ hz one_nn)⟩
  -- x = 2^{-96}
  obtain ⟨Y, eY⟩ : ∃ Y : Q, Y = pwR ratR (ratR.add ratR.one ratR.one) (4 * 24) := ⟨_, rfl⟩
  have hY1 : ratO.le ratR.one Y := by rw [eY]; exact PwExp.pw_ge1 ratR ratO one_nn _ h12 _
  have hYx : ratR.mul Y (invQ Y) = ratR.one := mul_invQ Y (pos1 Y hY1).2
  have hx0 := PlaqW.inv_nn Y (pos1 Y hY1).1 (pos1 Y hY1).2
  generalize invQ Y = x at hYx hx0
  have hx1 : ratO.le x ratR.one := by
    refine le_of _ _ (ratR.mul (ratR.add Y (ratR.neg ratR.one)) x) ?_ (ratO.mul_nonneg _ _ (sub0 hY1) hx0)
    have t : ratR.mul (ratR.add Y (ratR.neg ratR.one)) x = ratR.add (ratR.mul Y x) (ratR.neg x) := by lib_ring
    rw [t, hYx]
  -- E with 3 E P = u x
  obtain ⟨P, eP⟩ : ∃ P : Q, P = pwR ratR (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (4 * 24 + 1) := ⟨_, rfl⟩
  have hP1 : ratO.le ratR.one P := by rw [eP]; exact PwExp.pw_ge1 ratR ratO one_nn _ h14 _
  obtain ⟨A, eA'⟩ : ∃ A : Q, A = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) P := ⟨_, rfl⟩
  have hA3 : ratO.le ratR.zero (ratR.add A (ratR.neg (ratR.add ratR.one ratR.one))) := by
    rw [eA']
    exact TMZ.nn_eq ratR ratO _ _ (by lib_ring) (TMZ.nn_add ratR ratO _ _
      (ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ one_nn h2) (sub0 hP1)) one_nn)
  have hA1 : ratO.le ratR.one A := le_of _ _ (ratR.add (ratR.add A (ratR.neg (ratR.add ratR.one ratR.one))) ratR.one) (by lib_ring)
    (TMZ.nn_add ratR ratO _ _ hA3 one_nn)
  have hAj : ratR.mul A (invQ A) = ratR.one := mul_invQ A (pos1 A hA1).2
  have hj0 := PlaqW.inv_nn A (pos1 A hA1).1 (pos1 A hA1).2
  generalize invQ A = j at hAj hj0
  have hux0 := ratO.mul_nonneg _ _ hu0 hx0
  obtain ⟨E, eE⟩ : ∃ E : Q, E = ratR.mul (ratR.mul u x) j := ⟨_, rfl⟩
  have hE0 : ratO.le ratR.zero E := by rw [eE]; exact ratO.mul_nonneg _ _ hux0 hj0
  have hAE : ratR.mul A E = ratR.mul u x := by
    have t : ratR.mul A E = ratR.mul (ratR.mul A j) (ratR.mul u x) := by rw [eE]; lib_ring
    rw [t, hAj]
    exact ratR.one_mul _
  have hux1 : ratO.le (ratR.mul u x) ratR.one := by
    have t := mul_mono ratR ratO _ _ _ _ hu0 hu1 hx0 hx1
    rw [ratR.one_mul] at t
    exact t
  have hE2 : ratO.le (ratR.add E E) ratR.one := by
    refine ratO.le_trans _ _ _ ?_ hux1
    rw [← hAE]
    exact le_of _ _ (ratR.mul (ratR.add A (ratR.neg (ratR.add ratR.one ratR.one))) E) (by lib_ring)
      (ratO.mul_nonneg _ _ hA3 hE0)
  have hEne : E ≠ ratR.zero := fun e => hu.2 (by
    rw [e] at hAE
    have t : u = ratR.mul (ratR.mul u x) Y := by
      have t' : ratR.mul (ratR.mul u x) Y = ratR.mul u (ratR.mul Y x) := by lib_ring
      rw [t', hYx]
      lib_ring
    rw [t, ← hAE]
    lib_ring)
  have hsm : ratO.le (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (ratR.mul E P)) (ratR.mul u x) := by
    have t : ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.one)) (ratR.mul E P) = ratR.mul A E := by rw [eA']; lib_ring
    rw [t, hAE]
    exact ratO.le_refl _
  have hxy : ratO.le (ratR.mul x (pwR ratR (ratR.add ratR.one ratR.one) (4 * 24))) ratR.one := by
    rw [← eY, ratR.mul_comm x Y, hYx]
    exact ratO.le_refl _
  -- β₀ = E / (1 + E)
  have hB1 : ratO.le ratR.one (ratR.add ratR.one E) := le_of _ _ E (by lib_ring) hE0
  have hBi : ratR.mul (ratR.add ratR.one E) (invQ (ratR.add ratR.one E)) = ratR.one := mul_invQ (ratR.add ratR.one E) (pos1 _ hB1).2
  have hi0 := PlaqW.inv_nn (ratR.add ratR.one E) (pos1 _ hB1).1 (pos1 _ hB1).2
  generalize invQ (ratR.add ratR.one E) = i at hBi hi0
  have hβE : ratR.mul (ratR.mul E i) (ratR.add ratR.one E) = E := by
    have t : ratR.mul (ratR.mul E i) (ratR.add ratR.one E) = ratR.mul E (ratR.mul (ratR.add ratR.one E) i) := by
      generalize ratR.add ratR.one E = z
      lib_ring
    rw [t, hBi]
    lib_ring
  refine ⟨ratR.mul E i, ⟨nn0 (ratO.mul_nonneg _ _ hE0 hi0), fun e => hEne ?_⟩, fun β hβ hββ => ?_⟩
  · rw [← hβE, e]
    lib_ring
  have hb : ratO.le (ratR.mul β (ratR.add ratR.one E)) E := by
    have t := mul_mono ratR ratO _ _ _ _ hβ hββ (pos1 _ hB1).1 (ratO.le_refl _)
    rw [hβE] at t
    exact t
  have he : ∀ N, ratO.le (eA β N) E := fun N => by
    have a := eA_le β E hβ hE0 hb N
    have p := ratO.mul_nonneg _ _ hE0 (pw_nnG ratR ratO one_nn β hβ N)
    generalize ratR.mul E (pwR ratR β N) = q at a p
    generalize eA β N = s at a ⊢
    exact le_of _ _ (ratR.add (ratR.add E (ratR.neg (ratR.add s q))) q) (by lib_ring) (TMZ.nn_add ratR ratO _ _ (sub0 a) p)
  have all := fun N => sc_of β u x ratR.one E P N hβ hu0 hu1 hx0 one_nn hE2 (he N) eP hsm hxy
  have hms2 : ratO.le ratR.one (ratR.add (ratR.add ratR.one (ratR.neg E)) (ratR.add ratR.one (ratR.neg E))) :=
    le_of _ _ (ratR.add ratR.one (ratR.neg (ratR.add E E))) (by lib_ring) (sub0 hE2)
  exact ⟨fun N => ratR.add ratR.one (ratR.neg (eA β N)), fun N => invQ (ratR.add ratR.one (ratR.neg (eA β N))),
    ratR.add ratR.one (ratR.neg E), ratR.add ratR.one ratR.one, x, ratR.one, {
      sc := fun N => (all N).1
      hκs := fun N => (all N).2
      hms := sub0 (le_of _ _ (ratR.add (ratR.add ratR.one (ratR.neg (ratR.add E E))) E) (by lib_ring)
        (TMZ.nn_add ratR ratO _ _ (sub0 hE2) hE0))
      hms0 := ne_of_half _ hms2
      hmsN := fun N => by
        have p := sub0 (he N)
        generalize eA β N = s at p ⊢
        exact le_of _ _ (ratR.add E (ratR.neg s)) (by lib_ring) p
      h98 := h98 }⟩

/-- **the mass gap at strong coupling in infinite volume, for every gauge group and every local observable** -/
theorem strong_gap (u ρ : Q) (hu : qpos u) (hu1 : ratO.le u ratR.one)
    (h98 : qpos (sub ratR ratR.one (ratR.mul u (natR ratR (4 * 24 + 2))))) (hρ0 : ratO.le ratR.zero ρ)
    (hρ1 : ratO.le ρ ratR.one) (huρ : ratO.le u (ratR.mul ρ ρ)) :
    ∃ β0, qpos β0 ∧ ∀ β, ratO.le ratR.zero β → ratO.le β β0 → ∀ (G : GG) (h : MP → Q) (hh : HaarOK G h),
      IsGroup G → (∀ f, f ∈ G.all → OnlyX G.N f) → 0 < G.N → 0 < 2 * G.N * G.N →
      ∀ (w m : Nat) (l0 : Lnk) (Lk0 : List Lnk) (F0 : Nat → MP), 0 < w → Loc G h hh w m (l0 :: Lk0) F0 → ∀ a0 st : Nat,
        RNonneg (rSub (rScale (pwR ratR ρ st)
            (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2))))
          (Cpc G h hh β (w + m + (a0 + 2) + st + 2) (lo G F0 (a0 + 2)) (mir G F0 (a0 + 2 + st)))) := by
  obtain ⟨β0, hβ0, H⟩ := strong_ex u hu hu1 h98
  refine ⟨β0, hβ0, fun β hβ hββ G h hh hgrp hOX hN hB w m l0 Lk0 F0 hw lc a0 st => ?_⟩
  obtain ⟨mf, κf, ms, κs, x, y, sm⟩ := H β hβ hββ
  exact loc_inf G h hh hgrp hOX hN hB β mf κf ms κs u x y sm w m hw l0 Lk0 F0 lc a0 st (pwR ratR ρ st)
    (pw_nnG ratR ratO one_nn ρ hρ0 st) (pw_le1 ratR ratO one_nn ρ hρ0 hρ1 st) (FamLim.hur_pow u ρ (le0 hu.1) huρ st)

end StrongC

#print axioms StrongC.cf_le1
#print axioms StrongC.eA_le
#print axioms StrongC.sc_of
#print axioms StrongC.strong_ex
#print axioms StrongC.strong_gap
