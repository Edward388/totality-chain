/-
  T193 (topological), part 13. found/Top13 — the swap of two boxes is an
  interchange (case: the lower box P is on the left at the meeting time):
  the layers of P and Q before the swap are
    ⟨X, gP, M ++ dom gQ ++ Y⟩ and ⟨X ++ cod gP ++ M, gQ, Y⟩,
  and after the swap Q and P read
    ⟨X ++ dom gP ++ M, gQ, Y⟩ and ⟨X, gP, M ++ cod gQ ++ Y⟩,
  where X, M, Y are the passing wires left of P, between, right of Q.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top12

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

theorem ndG_app {α : Type} : (a b : List α) → NdG a → NdG b → (∀ x, x ∈ a → ¬ x ∈ b) → NdG (a ++ b)
  | [], _, _, hb, _ => hb
  | y :: a, b, ha, hb, hd => ⟨fun m => (mem_appG.1 m).elim ha.1 (hd y (.head _)),
      ndG_app a b ha.2 hb (fun x m => hd x (.tail _ m))⟩

theorem map_app' {α β : Type} (f : α → β) : (a b : List α) → (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (map_app' f a b)

theorem labs_eq {G G' : Drw F S} (h : G'.kind = G.kind) (l : List (Nat × Nat)) : labs G' l = labs G l := by
  unfold labs lab; rw [h]

section Y

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q) {ts : F.K}
  (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q)
  (hA : F.lt (xr G0 P) (G0.px Q)) (hv0 : Valid G0) (hv1 : Valid G1)
include sw t0 t1 hmt hA hv0 hv1

/-- the swap of the two boxes is an interchange -/
theorem swap_layers {lyP lyQ : Ly S} (hP0 : LayerOf G0 P lyP) (hQ0 : LayerOf G0 Q lyQ) :
    ∃ lyQ' lyP', LayerOf G1 Q lyQ' ∧ LayerOf G1 P lyP' ∧
      ∀ tl : List (Ly S), IStep (lyP :: lyQ :: tl) (lyQ' :: lyP' :: tl) := by
  match hP0, hQ0 with
  | ⟨gP, LsP, RsP, hkP, eLP, iLP, eRP, iRP, eP⟩, ⟨gQ, LsQ, RsQ, hkQ, eLQ, iLQ, eRQ, iRQ, eQ⟩ =>
  -- classes
  have pass_ne : ∀ a b : Nat × Nat, F.lt (vst G0 G1 P ts a) (vst G0 G1 P ts b) → a ≠ b :=
    fun a b h e => F.irr _ (by rw [e] at h; exact h)
  have tr : ∀ (l : List (Nat × Nat)), (∀ e, e ∈ l → Pass G0 P Q e) → ∀ (k1 k2 : Nat × Nat → F.K),
      (∀ a b, Pass G0 P Q a → Pass G0 P Q b → a ≠ b → (F.lt (k1 a) (k1 b) ↔ F.lt (vst G0 G1 P ts a) (vst G0 G1 P ts b))) →
      (∀ a b, Pass G0 P Q a → Pass G0 P Q b → a ≠ b → (F.lt (k2 a) (k2 b) ↔ F.lt (vst G0 G1 P ts a) (vst G0 G1 P ts b))) →
      Incr F k1 l → Incr F k2 l := fun l hl k1 k2 h1 h2 hi =>
    incr_transfer k1 k2 l (fun a b ma mb hab =>
      have hne : a ≠ b := fun e => F.irr _ (by rw [e] at hab; exact hab)
      (h2 a b (hl a ma) (hl b mb) hne).2 ((h1 a b (hl a ma) (hl b mb) hne).1 hab)) hi
  have kP0 := fun a b (ha : Pass G0 P Q a) (hb : Pass G0 P Q b) (hne : a ≠ b) => (pord sw t0 t1 hmt ha hb hne).1
  have kQ0 := fun a b (ha : Pass G0 P Q a) (hb : Pass G0 P Q b) (hne : a ≠ b) => (pord sw t0 t1 hmt ha hb hne).2.1
  have kP1 := fun a b (ha : Pass G0 P Q a) (hb : Pass G0 P Q b) (hne : a ≠ b) => (pord sw t0 t1 hmt ha hb hne).2.2.1
  have kQ1 := fun a b (ha : Pass G0 P Q a) (hb : Pass G0 P Q b) (hne : a ≠ b) => (pord sw t0 t1 hmt ha hb hne).2.2.2
  -- P's left list is X
  have eX : Enum (CX G0 G1 P Q ts) LsP := ⟨eLP.1, fun x => (eLP.2 x).trans (L0P sw t0 t1 hmt hA x)⟩
  -- split P's right list
  have eR : Enum (fun e => CM G0 G1 P Q ts e ∨ (InN G0 Q e ∨ CY G0 G1 P Q ts e)) RsP :=
    ⟨eRP.1, fun x => (eRP.2 x).trans (R0P sw t0 t1 hmt hA x)⟩
  match blocks2 (fun e => X G0 e (G0.py P)) RsP
      (fun a b ha hb => hb.elim (fun hq => c1 sw t0 t1 hmt ha hq)
        (fun hy => (kP0 a b ha.1 hy.1 (pass_ne a b (lt_le_lt ha.2.2 (pxleQ sw) hy.2))).2 (lt_le_lt ha.2.2 (pxleQ sw) hy.2))) eR iRP with
  | ⟨Ms, Rest, eR1, eMs, iMs, eRest, iRest⟩ =>
  match blocks2 (fun e => X G0 e (G0.py P)) Rest (fun a b ha hb => c2 sw t0 t1 hmt ha hb) eRest iRest with
  | ⟨Is, Ys, eR2, eIs, iIs, eYs, iYs⟩ =>
  -- the inputs of Q in port order
  have hIs : Is = inList G0 Q := enum_uniq F (fun e => X G0 e (G0.py P)) Is (inList G0 Q) _ eIs iIs (enum_in hv0 sw.hQ)
    (incr_in hv0 sw.hQ _ (fun q hq => ((atP0 sw _).2 (.inl ((enum_in hv0 sw.hQ).2 _ |>.1
      ((mem_mapG _ _).2 ⟨q, (mem_rng 0 _ q).2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hq⟩, rfl⟩)))).2))
  -- split Q's left list
  have eL : Enum (fun e => CX G0 G1 P Q ts e ∨ (OutN G0 P e ∨ CM G0 G1 P Q ts e)) LsQ :=
    ⟨eLQ.1, fun x => (eLQ.2 x).trans (L0Q sw t0 t1 hmt hA x)⟩
  match blocks2 (fun e => X G0 e (G0.py Q)) LsQ
      (fun a b ha hb => hb.elim (fun ho => c3 sw t0 t1 ha ho)
        (fun hm => (kQ0 a b ha.1 hm.1 (pass_ne a b (lt_le_lt ha.2 (pxleP sw) hm.2.1))).2 (lt_le_lt ha.2 (pxleP sw) hm.2.1))) eL iLQ with
  | ⟨Xs', Rest', eL1, eXs', iXs', eRest', iRest'⟩ =>
  match blocks2 (fun e => X G0 e (G0.py Q)) Rest' (fun a b ha hb => c4 sw t0 t1 ha hb) eRest' iRest' with
  | ⟨Os, Ms', eL2, eOs, iOs, eMs', iMs'⟩ =>
  have hOs : Os = outList G0 P := enum_uniq F (fun e => X G0 e (G0.py Q)) Os (outList G0 P) _ eOs iOs (enum_out sw.hP)
    (incr_out hv0 sw.hP _ (fun p hp => ((atQ0 sw _).2 (.inl ⟨⟨sw.hP, hp⟩, rfl⟩)).2))
  have pX : ∀ e, e ∈ LsP → Pass G0 P Q e := fun e m => ((eX.2 e).1 m).1
  have pM : ∀ e, e ∈ Ms → Pass G0 P Q e := fun e m => ((eMs.2 e).1 m).1
  have pY : ∀ e, e ∈ Ys → Pass G0 P Q e := fun e m => ((eYs.2 e).1 m).1
  have hXs' : Xs' = LsP := enum_uniq F (fun e => X G0 e (G0.py Q)) Xs' LsP _ eXs' iXs' eX
    (tr LsP pX _ _ kP0 kQ0 iLP)
  have hMs' : Ms' = Ms := enum_uniq F (fun e => X G0 e (G0.py Q)) Ms' Ms _ eMs' iMs' eMs (tr Ms pM _ _ kP0 kQ0 iMs)
  have hYs : RsQ = Ys := enum_uniq F (fun e => X G0 e (G0.py Q)) RsQ Ys _
    ⟨eRQ.1, fun x => (eRQ.2 x).trans (R0Q sw t0 t1 hmt hA x)⟩ iRQ eYs (tr Ys pY _ _ kP0 kQ0 iYs)
  -- the new lists after the swap
  have hkQ1 : G1.kind Q = .box gQ := by rw [sw.fam.kind1]; exact hkQ
  have hkP1 : G1.kind P = .box gP := by rw [sw.fam.kind1]; exact hkP
  have hP1 : P < G1.nn := by rw [sw.fam.nn1]; exact sw.hP
  have hQ1 : Q < G1.nn := by rw [sw.fam.nn1]; exact sw.hQ
  have eI := enum_in hv1 hP1
  have eO := enum_out (G := G1) hQ1
  have inI : ∀ e, e ∈ inList G1 P → hiN G0 e = P := fun e m => by rw [← hiN1 sw]; exact ((eI.2 e).1 m).2
  have inO : ∀ e, e ∈ outList G1 Q → e.1 = Q := fun e m => ((eO.2 e).1 m).2
  -- Q's left list after the swap
  have nd1 : NdG (LsP ++ (inList G1 P ++ Ms)) :=
    ndG_app _ _ eX.1 (ndG_app _ _ eI.1 eMs.1 (fun x hx hm => (pM x hm).2.2.2.1 (inI x hx)))
      (fun x hx hm => (mem_appG.1 hm).elim (fun hi => (pX x hx).2.2.2.1 (inI x hi))
        (fun hm' => lt_asymm F ((eX.2 x).1 hx).2 (lt_of_le_of_lt F (pxleP sw) ((eMs.2 x).1 hm').2.1)))
  have lQ' : LayerOf G1 Q ⟨labs G1 (LsP ++ (inList G1 P ++ Ms)), gQ, labs G1 Ys⟩ :=
    ⟨gQ, LsP ++ (inList G1 P ++ Ms), Ys, hkQ1,
     ⟨nd1, fun x => Iff.trans (by
        exact ⟨fun m => (mem_appG.1 m).elim (fun h => .inl ((eX.2 x).1 h))
            (fun h => (mem_appG.1 h).elim (fun h' => .inr (.inl ((eI.2 x).1 h'))) (fun h' => .inr (.inr ((eMs.2 x).1 h')))),
          fun h => h.elim (fun h' => mem_appG.2 (.inl ((eX.2 x).2 h')))
            (fun h' => h'.elim (fun h'' => mem_appG.2 (.inr (mem_appG.2 (.inl ((eI.2 x).2 h'')))))
              (fun h'' => mem_appG.2 (.inr (mem_appG.2 (.inr ((eMs.2 x).2 h''))))))⟩) (L1Q sw t0 t1 hmt hA x).symm⟩,
     incr_app _ _ _ (tr LsP pX _ _ kP0 kQ1 iLP)
      (incr_app _ _ _ (incr_in hv1 hP1 _ (fun q hq => ((atQ1 sw _).2 (.inl ((eI.2 _).1
          ((mem_mapG _ _).2 ⟨q, (mem_rng 0 _ q).2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hq⟩, rfl⟩)))).2))
        (tr Ms pM _ _ kP0 kQ1 iMs)
        (fun a b ma mb => c6 sw t0 t1 ((eI.2 a).1 ma) ((eMs.2 b).1 mb)))
      (fun a b ma mb => (mem_appG.1 mb).elim (fun hi => c5 sw t0 t1 ((eX.2 a).1 ma) ((eI.2 b).1 hi))
        (fun hm => (kQ1 a b (pX a ma) (pM b hm) (pass_ne a b (lt_le_lt ((eX.2 a).1 ma).2 (pxleP sw) ((eMs.2 b).1 hm).2.1))).2
          (lt_le_lt ((eX.2 a).1 ma).2 (pxleP sw) ((eMs.2 b).1 hm).2.1))),
     ⟨eYs.1, fun x => (eYs.2 x).trans (R1Q sw t0 t1 hmt hA x).symm⟩,
     tr Ys pY _ _ kP0 kQ1 iYs, rfl⟩
  -- P's lists after the swap
  have nd2 : NdG (Ms ++ (outList G1 Q ++ Ys)) :=
    ndG_app _ _ eMs.1 (ndG_app _ _ eO.1 eYs.1 (fun x hx hy => (pY x hy).2.2.1 (inO x hx)))
      (fun x hm hr => (mem_appG.1 hr).elim (fun ho => (pM x hm).2.2.1 (inO x ho))
        (fun hy => lt_asymm F ((eMs.2 x).1 hm).2.2 (lt_of_le_of_lt F (pxleQ sw) ((eYs.2 x).1 hy).2)))
  have lP' : LayerOf G1 P ⟨labs G1 LsP, gP, labs G1 (Ms ++ (outList G1 Q ++ Ys))⟩ :=
    ⟨gP, LsP, Ms ++ (outList G1 Q ++ Ys), hkP1,
     ⟨eX.1, fun x => (eX.2 x).trans (L1P sw t0 t1 hmt hA x).symm⟩, tr LsP pX _ _ kP0 kP1 iLP,
     ⟨nd2, fun x => Iff.trans (by
        exact ⟨fun m => (mem_appG.1 m).elim (fun h => .inl ((eMs.2 x).1 h))
            (fun h => (mem_appG.1 h).elim (fun h' => .inr (.inl ((eO.2 x).1 h'))) (fun h' => .inr (.inr ((eYs.2 x).1 h')))),
          fun h => h.elim (fun h' => mem_appG.2 (.inl ((eMs.2 x).2 h')))
            (fun h' => h'.elim (fun h'' => mem_appG.2 (.inr (mem_appG.2 (.inl ((eO.2 x).2 h'')))))
              (fun h'' => mem_appG.2 (.inr (mem_appG.2 (.inr ((eYs.2 x).2 h''))))))⟩) (R1P sw t0 t1 hmt hA x).symm⟩,
     incr_app _ _ _ (tr Ms pM _ _ kP0 kP1 iMs)
      (incr_app _ _ _ (incr_out hv1 hQ1 _ (fun p hp => ((atP1 sw _).2 (.inl ⟨⟨hQ1, hp⟩, rfl⟩)).2))
        (tr Ys pY _ _ kP0 kP1 iYs)
        (fun a b ma mb => c8 sw t0 t1 hmt ((eO.2 a).1 ma) ((eYs.2 b).1 mb)))
      (fun a b ma mb => (mem_appG.1 mb).elim (fun ho => c7 sw t0 t1 hmt ((eMs.2 a).1 ma) ((eO.2 b).1 ho))
        (fun hy => (kP1 a b (pM a ma) (pY b hy) (pass_ne a b (lt_le_lt ((eMs.2 a).1 ma).2.2 (pxleQ sw) ((eYs.2 b).1 hy).2))).2
          (lt_le_lt ((eMs.2 a).1 ma).2.2 (pxleQ sw) ((eYs.2 b).1 hy).2))),
     rfl⟩
  refine ⟨_, _, lQ', lP', fun tl => ?_⟩
  rw [eP, eQ, eR1, eR2, hIs, eL1, eL2, hXs', hMs', hOs, hYs]
  have hlab : lab G1 = lab G0 := by unfold lab; rw [sw.fam.kind1]
  have d1 := labs_in hv0 sw.hQ hkQ
  have c1' := labs_out (G := G0) hkP
  have d2 := labs_in hv1 hP1 hkP1
  have c2' := labs_out (G := G1) hkQ1
  unfold labs at d1 c1' d2 c2' ⊢
  rw [hlab] at d2 c2' ⊢
  rw [map_app', map_app', map_app', map_app', map_app', map_app', map_app', map_app', d1, c1', d2, c2']
  exact .here (app_assoc _ _ _).symm (app_assoc _ _ _).symm (app_assoc _ _ _).symm (app_assoc _ _ _).symm

end Y

end TP

end Found

#print axioms Found.TP.swap_layers
#print axioms Found.TP.ndG_app
#print axioms Found.TP.map_app'
#print axioms Found.TP.labs_eq
