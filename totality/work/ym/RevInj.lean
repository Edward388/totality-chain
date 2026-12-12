/-
  ym/RevInj — T27, cycle 83 (correlation decay, step 4): the reverse injection.
    allow P C sp       plaquettes outside C missing the support sp
    diffB_orB          (C ∪ R) \ C = R for R disjoint from C
    pairs              (C, R₀): C connected from p, R₀ ≤ allow(C)
    rev_le             Σ_{C connected from p} GM_p(C) · Σ_{R₀ ≤ allow(C)} GM_0(R₀) ≤ G_p
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CompUnion

namespace RevInj

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cCov S2cSplit S2cDec S2cIdem S2cFinal AnimalSum MaskRestr CompUnion

def allow : List (List Nat) → List Bool → List Nat → List Bool
  | [], _, _ => []
  | _ :: _, [], _ => []
  | q :: P, c :: C, sp => (!c && !touch q sp) :: allow P C sp

theorem len_allow : ∀ (P : List (List Nat)) (C : List Bool) (sp : List Nat), P.length = C.length → (allow P C sp).length = P.length
  | [], [], _, _ => rfl
  | _ :: P, _ :: C, sp, h => congrArg Nat.succ (len_allow P C sp (Nat.succ.inj h))

theorem allow_avT : ∀ (P : List (List Nat)) (C R : List Bool) (sp : List Nat), leBb R (allow P C sp) = true → avT P R sp
  | [], _, _, _, _ => trivial
  | _ :: _, [], [], _, _ => trivial
  | _ :: _, [], _ :: _, _, h => absurd h (fun c => Bool.noConfusion c)
  | _ :: _, _ :: _, [], _, h => absurd h (fun c => Bool.noConfusion c)
  | q :: P, c :: C, r :: R, sp, h => by
    have h' : ((!r || (!c && !touch q sp)) && leBb R (allow P C sp)) = true := h
    refine ⟨fun hr => ?_, allow_avT P C R sp (AnimalTouch.and_r _ _ h')⟩
    have a := AnimalTouch.and_l _ _ h'
    rw [hr] at a
    cases ht : touch q sp
    · rfl
    · rw [ht] at a; cases c <;> exact absurd a (fun c => Bool.noConfusion c)

theorem allow_disj : ∀ (P : List (List Nat)) (C R : List Bool) (sp : List Nat), P.length = C.length → C.length = R.length →
    leBb R (allow P C sp) = true → diffB (orB C R) C = R ∧ leB C (orB C R)
  | [], [], [], _, _, _, _ => ⟨rfl, trivial⟩
  | q :: P, c :: C, r :: R, sp, h1, h2, h => by
    have h' : ((!r || (!c && !touch q sp)) && leBb R (allow P C sp)) = true := h
    obtain ⟨ih1, ih2⟩ := allow_disj P C R sp (Nat.succ.inj h1) (Nat.succ.inj h2) (AnimalTouch.and_r _ _ h')
    have a := AnimalTouch.and_l _ _ h'
    refine ⟨?_, ⟨fun hc => by show (c || r) = true; rw [hc]; rfl, ih2⟩⟩
    show ((c || r) && !c) :: diffB (orB C R) C = r :: R
    rw [ih1]
    cases c <;> cases r <;> first | rfl | exact absurd a (fun x => Bool.noConfusion x)

def spf (P : List (List Nat)) (p : List Nat) (C : List Bool) : List Nat := (iter P C p P.length).2

def pairs (P : List (List Nat)) (p : List Nat) : List (List Bool × List Bool) :=
  bindL (filt (conn P p) (masks P.length)) (fun C => (filt (fun R => leBb R (allow P C (spf P p C))) (masks P.length)).map (fun R => (C, R)))

theorem distinct_bind_tag {A B : Type} (F : A → List B) : ∀ l : List A, distinctL l → (∀ a, distinctL (F a)) →
    distinctL (bindL l (fun a => (F a).map (fun b => (a, b))))
  | [], _, _ => trivial
  | a :: l, hl, hF => by
    show distinctL ((F a).map (fun b => (a, b)) ++ bindL l (fun a => (F a).map (fun b => (a, b))))
    refine distinct_append _ _ (distinct_map _ (fun x y e => congrArg Prod.snd e) _ (hF a)) (distinct_bind_tag F l hl.2 hF) ?_
    intro x hx hx'
    obtain ⟨b, _, eb⟩ := mem_map_inv _ x _ hx
    obtain ⟨a', ha', hx''⟩ := LatList.mem_bindL_inv _ x _ hx'
    obtain ⟨b', _, eb'⟩ := mem_map_inv _ x _ hx''
    have : a' = a := (congrArg Prod.fst eb').trans (congrArg Prod.fst eb).symm
    rw [this] at ha'
    exact hl.1 ha'

section Main
variable {R' : Type} (K : DetChain.CRing R') (O : ORing K)

theorem sumK_filt {A : Type} (p : A → Bool) (f : A → R') : ∀ l : List A,
    sumK K f (filt p l) = sumK K (fun a => if p a = true then f a else K.zero) l
  | [] => rfl
  | a :: l => by
    show sumK K f (if p a = true then a :: filt p l else filt p l) = K.add (if p a = true then f a else K.zero) _
    by_cases h : p a = true
    · rw [FiniteRecChain.ite_pos' _ _ h, FiniteRecChain.ite_pos' _ _ h]
      show K.add (f a) (sumK K f (filt p l)) = _
      rw [sumK_filt p f l]
    · rw [FiniteRecChain.ite_neg' _ _ h, FiniteRecChain.ite_neg' _ _ h, K.zero_add, sumK_filt p f l]

theorem sum_pairs (t : R') (P : List (List Nat)) (p : List Nat) :
    sumK K (fun x => K.mul (GM K t p P x.1) (GM K t [] P x.2)) (pairs P p) =
      sumK K (fun C => K.mul (GM K t p P C) (GA K t [] P (allow P C (spf P p C)))) (filt (conn P p) (masks P.length)) := by
  show sumK K _ (bindL (filt (conn P p) (masks P.length)) _) = _
  generalize filt (conn P p) (masks P.length) = Cs
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
    show sumK K _ (_ ++ _) = K.add _ _
    rw [sumK_append, ih, sumK_map]
    congr 1
    show sumK K (fun R => K.mul (GM K t p P C) (GM K t [] P R)) (filt _ (masks P.length)) =
      K.mul (GM K t p P C) (sumK K (fun m => if leBb m (allow P C (spf P p C)) = true then GM K t [] P m else K.zero) (masks P.length))
    rw [mul_sumK, sumK_filt]
    apply sumK_ext; intro m
    cases leBb m (allow P C (spf P p C))
    · exact (DetChain.mul_zero K _).symm
    · rfl

/-- **Reverse injection: Σ_{C connected from p} GM_p(C) · G_0(allow C) ≤ G_p.** -/
theorem rev_le (h1 : O.le K.zero K.one) (t : R') (ht : O.le K.zero t) (P : List (List Nat)) (p : List Nat) :
    O.le (sumK K (fun C => K.mul (GM K t p P C) (GA K t [] P (allow P C (spf P p C)))) (filt (conn P p) (masks P.length)))
      (G K t p P) := by
  rw [← sum_pairs, G_eq K t P p]
  have hmem : ∀ x, memL x (pairs P p) → memL x.1 (filt (conn P p) (masks P.length)) ∧
      memL x.2 (filt (fun R => leBb R (allow P x.1 (spf P p x.1))) (masks P.length)) := by
    intro x hx
    obtain ⟨C, hC, hx'⟩ := LatList.mem_bindL_inv _ x _ hx
    obtain ⟨R, hR, e⟩ := mem_map_inv _ x _ hx'
    rw [← e]; exact ⟨hC, hR⟩
  have info : ∀ x, memL x (pairs P p) →
      P.length = x.1.length ∧ x.1.length = x.2.length ∧ (iter P x.1 p P.length).1 = x.1 ∧ leBb x.2 (allow P x.1 (spf P p x.1)) = true := by
    intro x hx
    obtain ⟨hC, hR⟩ := hmem x hx
    have rC := mem_filt_inv _ _ _ hC
    have rR := mem_filt_inv _ _ _ hR
    have l1 := (len_masks _ _ rC.1).symm
    have l2 := (len_masks _ _ rR.1).symm
    exact ⟨l1, l1.symm.trans l2, of_decide_eq_true rC.2, rR.2⟩
  have fact : ∀ x, memL x (pairs P p) → GM K t p P (orB x.1 x.2) = K.mul (GM K t p P x.1) (GM K t [] P x.2) := by
    intro x hx
    obtain ⟨l1, l2, hc, hl⟩ := info x hx
    have hS : P.length = (orB x.1 x.2).length := by rw [len_orB _ _ l2, l1]
    have cu := comp_union P x.1 x.2 p l1 l2 hc (allow_avT P x.1 x.2 _ hl) P.length (Nat.le_refl _)
    obtain ⟨dd, _⟩ := allow_disj P x.1 x.2 _ l1 l2 hl
    rw [GM_fact K t p P (orB x.1 x.2) hS, cu, hc, dd]
  rw [sumK_ext_mem K _ (fun x : List Bool × List Bool => GM K t p P (orB x.1 x.2)) _ (fun x hx => (fact x hx).symm)]
  refine InjSum.inj_le K O (GM K t p P) (fun m => GM_nn' K O h1 t ht p P m) (fun x : List Bool × List Bool => orB x.1 x.2) _ _ ?_ ?_ ?_
  · exact distinct_bind_tag _ _ (distinct_filt _ _ (distinct_masks _)) (fun C => distinct_filt _ _ (distinct_masks _))
  · intro x hx
    obtain ⟨l1, l2, _, _⟩ := info x hx
    have := mem_masks (orB x.1 x.2)
    rw [len_orB _ _ l2, ← l1] at this; exact this
  · intro x y hx hy e
    obtain ⟨lx1, lx2, hcx, hlx⟩ := info x hx
    obtain ⟨ly1, ly2, hcy, hly⟩ := info y hy
    have cx := comp_union P x.1 x.2 p lx1 lx2 hcx (allow_avT P x.1 x.2 _ hlx) P.length (Nat.le_refl _)
    have cy := comp_union P y.1 y.2 p ly1 ly2 hcy (allow_avT P y.1 y.2 _ hly) P.length (Nat.le_refl _)
    have e1 : x.1 = y.1 := by
      calc x.1 = (iter P x.1 p P.length).1 := hcx.symm
        _ = (iter P (orB x.1 x.2) p P.length).1 := by rw [cx]
        _ = (iter P (orB y.1 y.2) p P.length).1 := by rw [e]
        _ = (iter P y.1 p P.length).1 := by rw [cy]
        _ = y.1 := hcy
    have e2 : x.2 = y.2 := by
      rw [← (allow_disj P x.1 x.2 _ lx1 lx2 hlx).1, ← (allow_disj P y.1 y.2 _ ly1 ly2 hly).1]
      show diffB (orB x.1 x.2) x.1 = diffB (orB y.1 y.2) y.1
      rw [e, e1]
    cases x with
    | mk a b =>
      cases y with
      | mk c d =>
        have e1' : a = c := e1
        have e2' : b = d := e2
        rw [e1', e2']

end Main

end RevInj

#print axioms RevInj.allow
#print axioms RevInj.len_allow
#print axioms RevInj.allow_avT
#print axioms RevInj.allow_disj
#print axioms RevInj.spf
#print axioms RevInj.pairs
#print axioms RevInj.distinct_bind_tag
#print axioms RevInj.sumK_filt
#print axioms RevInj.sum_pairs
#print axioms RevInj.rev_le
