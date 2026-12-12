/-
  ym/Gap — T45, cycle 41 (Lad1, ℤ₂, every dimension): exponential clustering uniform in the volume.

  Two observables U_p, U_q (link vectors p, q), balls B_p, B_q (masks) that are disjoint and share no link with each
  other or with the other observable. Pm ⊇ B_p ∪ B_q is the volume.
    G_shift'        G (a + b) Q = [a even] · G b Q        when a shares no link with b or with any plaquette of Q
    bd_disj         ∂Y shares no link with r if no plaquette of Y does
    decouple_mask   G_{p+q}(B_p ∪ B_q) = G_p(B_p) · G_q(B_q)
    gap_upper       G_{p+q}(Pm) G_0(Pm) ≤ G_p(Pm) G_q(Pm) + T · G_0(Pm)²,
                    i.e.  ⟨U_p U_q⟩ − ⟨U_p⟩⟨U_q⟩ ≤ T ≤ u^R (1 + y)^s      (Reach.T_tail, ball R ⊆ B_p ∪ B_q)
  Together with GKS II (⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩ ≥ 0, ym/GKS2) this is the strong-coupling clustering with a
  rate −ln u per closure step, uniform in the volume: the "gap" half of rung Lad1.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Reach

namespace Gap

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Count GPerm MaskMono Tail Ratio Cluster Approx
  AreaUpper Reach

variable {R : Type} (K : DetChain.CRing R)

theorem G_shift' (t : R) : ∀ (Q : List (List Nat)) (a b : List Nat), disjN a b → (∀ r, memL r Q → disjN a r) →
    G K t (zadd a b) Q = (if evenAll a = true then G K t b Q else K.zero)
  | [], a, b, hab, _ => by
    show (if evenAll (zadd a b) = true then K.one else K.zero)
      = (if evenAll a = true then (if evenAll b = true then K.one else K.zero) else K.zero)
    rw [even_split a b hab]
    cases evenAll a <;> cases evenAll b <;> rfl
  | r :: Q, a, b, hab, hQ => by
    show K.add (G K t (zadd a b) Q) (K.mul t (G K t (zadd (zadd a b) r) Q))
      = (if evenAll a = true then K.add (G K t b Q) (K.mul t (G K t (zadd b r) Q)) else K.zero)
    rw [Decouple.zadd_assoc, G_shift' t Q a b hab (fun r' hr => hQ r' (Or.inr hr)),
      G_shift' t Q a (zadd b r) (disj_zadd_right a b r hab (hQ r (Or.inl rfl))) (fun r' hr => hQ r' (Or.inr hr))]
    cases evenAll a
    · show K.add K.zero (K.mul t K.zero) = K.zero; rw [DetChain.mul_zero, K.zero_add]
    · rfl

theorem bd_disj (r : List Nat) : ∀ (P : List (List Nat)) (Y : List Bool),
    (∀ i, i < P.length → nthB Y i = true → disjN (nthL P i) r) → disjN (bdS P Y) r
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | q :: P, true :: Y, h => disj_zadd_left q (bdS P Y) r (h 0 (Nat.succ_pos _) rfl)
      (bd_disj r P Y (fun i hi hY => h (i + 1) (Nat.succ_lt_succ hi) hY))
  | _ :: P, false :: Y, h => bd_disj r P Y (fun i hi hY => h (i + 1) (Nat.succ_lt_succ hi) hY)

theorem or_and_self : ∀ A D : List Bool, A.length = D.length → andB (orB A D) A = A
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Nat.noConfusion
  | _ :: _, [], h => absurd h Nat.noConfusion
  | a :: A, d :: D, h => by
    show ((a || d) && a) :: andB (orB A D) A = a :: A
    rw [or_and_self A D (Nat.succ.inj h)]
    cases a <;> cases d <;> rfl

/-- **Two detached balls decouple.** -/
theorem decouple_mask (t : R) (P : List (List Nat)) (Bp Bq : List Bool) (hp : Bp.length = P.length)
    (hq : Bq.length = P.length) (hd : disjM Bp Bq) (p q : List Nat) (hpq : disjN p q)
    (hBp : ∀ i, i < P.length → nthB Bp i = true → disjN (nthL P i) q)
    (hBq : ∀ j, j < P.length → nthB Bq j = true → disjN p (nthL P j))
    (hBB : ∀ i j, i < P.length → j < P.length → nthB Bp i = true → nthB Bq j = true → disjN (nthL P i) (nthL P j)) :
    G K t (zadd p q) (selL P (orB Bp Bq)) = K.mul (G K t p (selL P Bp)) (G K t q (selL P Bq)) := by
  have hM : (orB Bp Bq).length = P.length := len_orB _ _ _ hp hq
  rw [expand_X K t P (orB Bp Bq) Bp hM hp, or_and_self Bp Bq (hp.trans hq.symm),
    rest_eq Bp Bq (hp.trans hq.symm) hd, G_sel K t P Bp p hp, sumK_mul]
  refine sumK_ext_mem K _ _ (bools P.length) (fun Y hY => ?_)
  have hYl := ChangeVar2D.mem_bools_len P.length Y hY
  by_cases cY : andB Y Bp = Y
  · rw [ip cY, ip cY, term_eq K t P p Y hYl]
    have hYi : ∀ i, i < P.length → nthB Y i = true → nthB Bp i = true := fun i _ hi => by
      have := congrArg (fun z => nthB z i) cY
      simp only [nth_andB] at this
      rw [hi] at this
      cases e : nthB Bp i
      · rw [e] at this; exact absurd this Bool.noConfusion
      · rfl
    have e1 : zadd (zadd p q) (bdS P Y) = zadd (zadd p (bdS P Y)) q := by
      rw [Decouple.zadd_assoc, AreaLower.zadd_comm q, ← Decouple.zadd_assoc]
    have hab : disjN (zadd p (bdS P Y)) q :=
      disj_zadd_left p _ q hpq (bd_disj q P Y (fun i hi hy => hBp i hi (hYi i hi hy)))
    have hQ : ∀ r, memL r (selL P Bq) → disjN (zadd p (bdS P Y)) r := fun r hr => by
      obtain ⟨j, hj, hj1, hj2⟩ := sel_nth P Bq r hr
      rw [hj2]
      exact disj_zadd_left p _ _ (hBq j hj hj1) (bd_disj _ P Y (fun i hi hy => hBB i j hi hj (hYi i hi hy) hj1))
    rw [e1, G_shift' K t _ _ q hab hQ]
    cases evenAll (zadd p (bdS P Y))
    · show K.mul (pwR K t (cnt Y)) K.zero = K.mul K.zero (G K t q (selL P Bq))
      rw [DetChain.mul_zero, DetChain.zero_mul']
    · rfl
  · rw [ineg cY, ineg cY, DetChain.zero_mul']

variable (O : ORing K)

theorem mul_le_mul4 (a a' b b' : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (hb' : O.le K.zero b')
    (h1 : O.le a a') (h2 : O.le b b') : O.le (K.mul a b) (K.mul a' b') := by
  have x := O.mul_le_mul_right _ _ _ h1 hb
  have y := O.mul_le_mul_right _ _ _ h2 (O.le_trans _ _ _ ha h1)
  rw [K.mul_comm b a', K.mul_comm b' a'] at y
  exact O.le_trans _ _ _ x y

/-- **Clustering, upper half**: `⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩ ≤ T`, in cross-multiplied form. -/
theorem gap_upper (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L)
    (Bp Bq Pm : List Bool) (hp : Bp.length = P.length) (hq : Bq.length = P.length) (hPm : Pm.length = P.length)
    (hd : disjM Bp Bq) (hpq : disjN p q)
    (hBp : ∀ i, i < P.length → nthB Bp i = true → disjN (nthL P i) q)
    (hBq : ∀ j, j < P.length → nthB Bq j = true → disjN p (nthL P j))
    (hBB : ∀ i j, i < P.length → j < P.length → nthB Bp i = true → nthB Bq j = true → disjN (nthL P i) (nthL P j))
    (hsub : leB (orB Bp Bq) Pm) :
    O.le (K.mul (G K t (zadd p q) (selL P Pm)) (G K t (zl L) (selL P Pm)))
      (K.add (K.mul (G K t p (selL P Pm)) (G K t q (selL P Pm)))
        (K.mul (T K t (zadd p q) P (orB Bp Bq) Pm) (K.mul (G K t (zl L) (selL P Pm)) (G K t (zl L) (selL P Pm))))) := by
  let G0 : List Bool → R := fun M => G K t (zl L) (selL P M)
  have G0p : ∀ M, O.le K.one (G0 M) := fun M => G0_ge_one K O h1 t ht0 L _
  have G0n : ∀ M, O.le K.zero (G0 M) := fun M => O.le_trans _ _ _ h1 (G0p M)
  have Gn : ∀ n M, O.le K.zero (G K t n (selL P M)) := fun n M => G_nn K O h1 t ht0 _ n
  have hM : (orB Bp Bq).length = P.length := len_orB _ _ _ hp hq
  have hpqL : (zadd p q).length = L := (AreaLower.len_zadd_le p q (by rw [hpL, hqL]; exact Nat.le_refl _)).trans hpL
  -- (1) finite-volume comparison
  have a := approx K O h1 h10 t ht0 ht1 L (zadd p q) hpqL P hP (orB Bp Bq) Pm hM hPm hsub
  -- (2) decoupling
  have dW := decouple_mask K t P Bp Bq hp hq hd p q hpq hBp hBq hBB
  have d0 := decouple_mask K t P Bp Bq hp hq hd (zl L) (zl L) (disj_zl _ _)
    (fun i _ _ => disj_zl _ _) (fun j hj _ => disj_comm _ _ (disj_zl _ _)) hBB
  have ezz : zadd (zl L) (zl L) = zl L := by
    have := Decouple.zadd_zl (zl L); rw [len_zl] at this; exact this
  rw [ezz] at d0
  rw [dW, d0] at a
  -- (3) monotonicity of each factor
  have leBp : leB Bp Pm := leB_trans _ _ _ (leB_of _ _ (hp.trans hM.symm) (fun i hi => by
    rw [nth_orB Bp Bq i (hp.trans hq.symm), hi]; rfl)) hsub
  have leBq : leB Bq Pm := leB_trans _ _ _ (leB_of _ _ (hq.trans hM.symm) (fun i hi => by
    rw [nth_orB Bp Bq i (hp.trans hq.symm), hi, Bool.or_true])) hsub
  have mp := mask_mono K O h1 h10 t ht0 ht1 L p hpL P hP Pm hPm (cnt Pm) Bp hp leBp (Nat.le_add_left _ _)
  have mq := mask_mono K O h1 h10 t ht0 ht1 L q hqL P hP Pm hPm (cnt Pm) Bq hq leBq (Nat.le_add_left _ _)
  -- names
  let W := G K t (zadd p q) (selL P Pm)
  let gp := G K t p (selL P Bp)
  let gq := G K t q (selL P Bq)
  let Gp := G K t p (selL P Pm)
  let Gq := G K t q (selL P Pm)
  let z := G0 Pm
  let zp := G0 Bp
  let zq := G0 Bq
  let Tt := T K t (zadd p q) P (orB Bp Bq) Pm
  -- a : W (zp zq) ≤ (gp gq) z + Tt (z (zp zq))
  -- mp : gp z ≤ Gp zp ; mq : gq z ≤ Gq zq
  have a' := O.mul_le_mul_right _ _ _ a (G0n Pm)
  have prod := mul_le_mul4 K O (K.mul gp z) (K.mul Gp zp) (K.mul gq z) (K.mul Gq zq)
    (O.mul_nonneg _ _ (Gn _ _) (G0n _)) (O.mul_nonneg _ _ (Gn _ _) (G0n _)) (O.mul_nonneg _ _ (Gn _ _) (G0n _)) mp mq
  -- rewrite both sides as (…) · (zp zq)
  have eL : K.mul (K.mul W (K.mul zp zq)) z = K.mul (K.mul W z) (K.mul zp zq) := by
    rw [K.mul_assoc, K.mul_comm (K.mul zp zq) z, ← K.mul_assoc]
  have mul4 : ∀ a b c d : R, K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := fun a b c d => by
    rw [K.mul_assoc, ← K.mul_assoc b c d, K.mul_comm b c, K.mul_assoc c b d, ← K.mul_assoc]
  have eR1 : K.mul (K.mul (K.mul gp gq) z) z = K.mul (K.mul gp z) (K.mul gq z) := by
    rw [K.mul_assoc, mul4]
  have eR2 : K.mul (K.mul Gp zp) (K.mul Gq zq) = K.mul (K.mul Gp Gq) (K.mul zp zq) := mul4 _ _ _ _
  have eR3 : K.mul (K.mul Tt (K.mul z (K.mul zp zq))) z = K.mul (K.mul Tt (K.mul z z)) (K.mul zp zq) := by
    rw [K.mul_assoc Tt, K.mul_assoc Tt]
    congr 1
    rw [K.mul_assoc, K.mul_comm (K.mul zp zq) z, ← K.mul_assoc]
  rw [eL, DetChain.right_distrib, eR1, eR3] at a'
  have c := O.le_trans _ _ _ a' (O.add_le_add _ _ _ _ prod (O.le_refl _))
  rw [eR2, ← DetChain.right_distrib] at c
  have zz1 : O.le K.one (K.mul zp zq) := one_le_mul K O zp zq (G0p Bp) (G0p Bq) h1
  have zzn : O.le K.zero (K.mul zp zq) := O.le_trans _ _ _ h1 zz1
  have zzne : K.mul zp zq ≠ K.zero := fun hz => by rw [hz] at zz1; exact h10 (O.le_antisymm _ _ zz1 h1)
  exact O.pos_cancel _ _ _ zzn zzne c

end Gap

#print axioms Gap.G_shift'
#print axioms Gap.bd_disj
#print axioms Gap.decouple_mask
#print axioms Gap.gap_upper
