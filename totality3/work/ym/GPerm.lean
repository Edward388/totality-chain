/-
  ym/GPerm — T45, cycle 35 (Lad1, ℤ₂, any dimension): surface sums under reordering and restriction, and GKS II
  in the surface-sum form. Tools for the volume-uniform gap.

    G_swap          G n (a :: b :: P) = G n (b :: a :: P)
    G_front         G n (P₁ ++ q :: P₂) = G n (q :: (P₁ ++ P₂))      (the plaquette order does not matter)
    G_sel           G n (selL P M) = Σ_{S ⊆ M} term n P S             (restriction to a sub-mask M)
    sel_upd         adding one plaquette v to a mask inserts q_v somewhere into the selected list
    gksG            G_W(P) G_0(q :: P) ≤ G_W(q :: P) G_0(P)            (GKS II, from VolumeMono.gks_step)
    gksG_mask       G_W(M) G_0(M ∪ {v}) ≤ G_W(M ∪ {v}) G_0(M)          (the same for masks)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Count
import ym.VolumeMono

namespace GPerm

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure Factor Seeds Count

variable {R : Type} (K : DetChain.CRing R)

theorem G_swap (t : R) (a b : List Nat) (P : List (List Nat)) (n : List Nat) :
    G K t n (a :: b :: P) = G K t n (b :: a :: P) := by
  show K.add (K.add (G K t n P) (K.mul t (G K t (zadd n b) P)))
      (K.mul t (K.add (G K t (zadd n a) P) (K.mul t (G K t (zadd (zadd n a) b) P))))
    = K.add (K.add (G K t n P) (K.mul t (G K t (zadd n a) P)))
      (K.mul t (K.add (G K t (zadd n b) P) (K.mul t (G K t (zadd (zadd n b) a) P))))
  have e : zadd (zadd n a) b = zadd (zadd n b) a := by
    rw [Decouple.zadd_assoc, AreaLower.zadd_comm a b, ← Decouple.zadd_assoc]
  rw [e, K.distrib, K.distrib, K.add_assoc, K.add_assoc, ← K.add_assoc (K.mul t (G K t (zadd n b) P)),
    K.add_comm (K.mul t (G K t (zadd n b) P)) (K.mul t (G K t (zadd n a) P)), K.add_assoc]

theorem G_front (t : R) (q : List Nat) (P2 : List (List Nat)) :
    ∀ (P1 : List (List Nat)) (n : List Nat), G K t n (P1 ++ q :: P2) = G K t n (q :: (P1 ++ P2))
  | [], _ => rfl
  | p :: P1, n => by
    show K.add (G K t n (P1 ++ q :: P2)) (K.mul t (G K t (zadd n p) (P1 ++ q :: P2))) = G K t n (q :: p :: (P1 ++ P2))
    rw [G_front t q P2 P1 n, G_front t q P2 P1 (zadd n p), ← G_swap]
    rfl

theorem if_cons {α : Type} (b : Bool) (x y : List Bool) (u v : α) :
    (if b :: x = b :: y then u else v) = (if x = y then u else v) := by
  by_cases e : x = y
  · rw [ip e, ip (by rw [e])]
  · rw [ineg e, ineg (fun h => e (List.tail_eq_of_cons_eq h))]

theorem G_sel (t : R) : ∀ (P : List (List Nat)) (M : List Bool) (n : List Nat), M.length = P.length →
    G K t n (selL P M) = sumK K (fun S => if andB S M = S then MaskSum.term K t n P S else K.zero) (bools P.length)
  | [], _, n, _ => by
    show (if evenAll n = true then K.one else K.zero)
      = K.add (if ([] : List Bool) = [] then MaskSum.term K t n [] [] else K.zero) K.zero
    rw [DetChain.add_zero', ip rfl]; rfl
  | _ :: _, [], _, h => absurd h Nat.noConfusion
  | q :: P, true :: M, n, h => by
    show K.add (G K t n (selL P M)) (K.mul t (G K t (zadd n q) (selL P M))) = sumK K _
      ((bools P.length).map (List.cons true) ++ (bools P.length).map (List.cons false))
    rw [sumK_app, MaskSum.sumK_map, MaskSum.sumK_map, G_sel t P M n (Nat.succ.inj h),
      G_sel t P M (zadd n q) (Nat.succ.inj h), mul_sumK, K.add_comm]
    congr 1
    · exact sumK_ext K _ _ (fun S => by
        show _ = (if true :: andB S M = true :: S then K.mul t (MaskSum.term K t (zadd n q) P S) else K.zero)
        rw [if_cons]
        by_cases e : andB S M = S
        · rw [ip e, ip e]
        · rw [ineg e, ineg e, DetChain.mul_zero]) _
    · exact sumK_ext K _ _ (fun S => by
        show _ = (if false :: andB S M = false :: S then MaskSum.term K t n P S else K.zero)
        rw [if_cons]) _
  | q :: P, false :: M, n, h => by
    show G K t n (selL P M) = sumK K _
      ((bools P.length).map (List.cons true) ++ (bools P.length).map (List.cons false))
    rw [sumK_app, MaskSum.sumK_map, MaskSum.sumK_map, G_sel t P M n (Nat.succ.inj h)]
    have e1 : sumK K (fun S => if andB (true :: S) (false :: M) = true :: S then MaskSum.term K t n (q :: P) (true :: S)
        else K.zero) (bools P.length) = K.zero :=
      (sumK_ext K _ _ (fun S => ineg (fun e => Bool.noConfusion (List.head_eq_of_cons_eq e))) _).trans (sum_zero K _)
    rw [e1, K.zero_add]
    exact sumK_ext K _ _ (fun S => by
      show _ = (if false :: andB S M = false :: S then MaskSum.term K t n P S else K.zero)
      rw [if_cons]) _

theorem sel_upd : ∀ (P : List (List Nat)) (M : List Bool) (v : Nat), M.length = P.length → v < P.length →
    nthB M v = false → ∃ P1 P2, selL P M = P1 ++ P2 ∧ selL P (upd M v true) = P1 ++ nthL P v :: P2
  | [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _, _ => absurd h Nat.noConfusion
  | q :: P, false :: M, 0, _, _, _ => ⟨[], selL P M, rfl, rfl⟩
  | _ :: _, true :: _, 0, _, _, h => absurd h Bool.noConfusion
  | q :: P, true :: M, v + 1, h, hv, hM => by
    obtain ⟨P1, P2, e1, e2⟩ := sel_upd P M v (Nat.succ.inj h) (Nat.lt_of_succ_lt_succ hv) hM
    exact ⟨q :: P1, P2, by show q :: selL P M = _; rw [e1]; rfl, by show q :: selL P (upd M v true) = _; rw [e2]; rfl⟩
  | q :: P, false :: M, v + 1, h, hv, hM => by
    obtain ⟨P1, P2, e1, e2⟩ := sel_upd P M v (Nat.succ.inj h) (Nat.lt_of_succ_lt_succ hv) hM
    exact ⟨P1, P2, e1, e2⟩

theorem memL_app {A : Type} (r : A) : ∀ P1 P2 : List A, memL r (P1 ++ P2) → memL r P1 ∨ memL r P2
  | [], _, h => Or.inr h
  | _ :: P1, P2, h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h => cases memL_app r P1 P2 h with
      | inl h' => exact Or.inl (Or.inr h')
      | inr h' => exact Or.inr h'

theorem memL_sel : ∀ (P : List (List Nat)) (M : List Bool) (r : List Nat), memL r (selL P M) → memL r P
  | [], _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: P, true :: M, r, h => by
    cases h with
    | inl e => exact Or.inl e
    | inr h => exact Or.inr (memL_sel P M r h)
  | _ :: P, false :: M, r, h => Or.inr (memL_sel P M r h)

theorem memL_nthL : ∀ (P : List (List Nat)) (v : Nat), v < P.length → memL (nthL P v) P
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => Or.inl rfl
  | _ :: P, v + 1, h => Or.inr (memL_nthL P v (Nat.lt_of_succ_lt_succ h))

variable (O : ORing K)

theorem one_le_mul (a b : R) (ha : O.le K.one a) (hb : O.le K.one b) (h1 : O.le K.zero K.one) : O.le K.one (K.mul a b) := by
  have := O.mul_le_mul_right _ _ _ ha (O.le_trans _ _ _ h1 hb)
  rw [K.one_mul] at this
  exact O.le_trans _ _ _ hb this

/-- **GKS II, surface-sum form.** -/
theorem gksG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (n q : List Nat) (hn : n.length = L) (hq : q.length = L) (P : List (List Nat))
    (hP : ∀ r, memL r P → r.length = L) :
    O.le (K.mul (G K t n P) (G K t (zl L) (q :: P))) (K.mul (G K t n (q :: P)) (G K t (zl L) P)) := by
  have st := VolumeMono.gks_step K O h1 t ht0 ht1 L n q hn hq P hP
  have hqP : ∀ r, memL r (q :: P) → r.length = L := fun r hr => by
    cases hr with
    | inl e => rw [e]; exact hq
    | inr e => exact hP r e
  have eW := N_eq K t P n (fun r hr => (hP r hr).trans hn.symm)
  have eW' := N_eq K t (q :: P) n (fun r hr => (hqP r hr).trans hn.symm)
  have e0 := N_eq K t P (zl L) (fun r hr => (hP r hr).trans (len_zl L).symm)
  have e0' := N_eq K t (q :: P) (zl L) (fun r hr => (hqP r hr).trans (len_zl L).symm)
  rw [hn] at eW eW'
  rw [len_zl] at e0 e0'
  rw [eW, eW', e0, e0'] at st
  let c := pwR K (two K) L
  have hc1 : O.le K.one c := PlaqLower.one_le_two_pow K O h1 L
  have hcc : O.le K.one (K.mul c c) := one_le_mul K O c c hc1 hc1 h1
  have hcc0 : O.le K.zero (K.mul c c) := O.le_trans _ _ _ h1 hcc
  have hccne : K.mul c c ≠ K.zero := fun hz => by
    rw [hz] at hcc; exact h10 (O.le_antisymm _ _ hcc h1)
  have r1 : ∀ a b : R, K.mul (K.mul c a) (K.mul c b) = K.mul (K.mul a b) (K.mul c c) := fun a b => by
    rw [K.mul_assoc, ← K.mul_assoc a c b, K.mul_comm a c, K.mul_assoc c a b, ← K.mul_assoc c c, K.mul_comm (K.mul c c)]
  rw [r1, r1] at st
  exact O.pos_cancel _ _ _ hcc0 hccne st

/-- **GKS II for masks**: switching plaquette `v` on does not decrease `⟨W⟩`. -/
theorem gksG_mask (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one)
    (L : Nat) (n : List Nat) (hn : n.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L)
    (M : List Bool) (hM : M.length = P.length) (v : Nat) (hv : v < P.length) (hMv : nthB M v = false) :
    O.le (K.mul (G K t n (selL P M)) (G K t (zl L) (selL P (upd M v true))))
      (K.mul (G K t n (selL P (upd M v true))) (G K t (zl L) (selL P M))) := by
  obtain ⟨P1, P2, e1, e2⟩ := sel_upd P M v hM hv hMv
  rw [e1, e2, G_front, G_front]
  refine gksG K O h1 h10 t ht0 ht1 L n (nthL P v) hn (hP _ (memL_nthL P v hv)) (P1 ++ P2) (fun r hr => ?_)
  rw [← e1] at hr
  exact hP r (memL_sel P M r hr)

end GPerm

#print axioms GPerm.G_swap
#print axioms GPerm.G_front
#print axioms GPerm.G_sel
#print axioms GPerm.sel_upd
#print axioms GPerm.gksG
#print axioms GPerm.gksG_mask
