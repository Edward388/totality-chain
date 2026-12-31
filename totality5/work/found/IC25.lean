/-
  T153 ((infinity,1)-categories), part 25. found/IC25 — the prism
  Delta^2 x Delta^n, III: the second half of the filtration.  After all
  sgm a b, the simplices tau a b (a <= b <= n) are attached in the order
  (b, a), each along its inner horn at the vertex (1,a): the faces other
  than (1,a) lie in A0, in an earlier tau (the face at (0,a)), in
  sgm a (b-1) (the face at (1,b)) or in sgm a b (the face at (2,b)).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC24

namespace Found

namespace IC

open Simp

universe w

/-- the stage before tau a b: A0, every sgm, and the earlier tau -/
def PreT (n a b : Nat) : Sub (Pr.{w} n) :=
  sOr A0 (sOr (sEx (ι := Nat × Nat) (fun p => p.1 ≤ p.2 ∧ p.2 < n) (fun p => SubV (memS p.1 p.2)))
    (sEx (ι := Nat × Nat) (fun p => p.1 ≤ p.2 ∧ p.2 ≤ n ∧ earlier p.1 p.2 a b) (fun p => SubV (memT p.1 p.2))))

/-! ## vertices not on a staircase -/

theorem nS0 {a' b' a : Nat} (h : a' < a) : ¬ memS a' b' 0 a := fun hm => match hm with
  | .inl ⟨_, h'⟩ => Nat.lt_irrefl a (Nat.lt_of_le_of_lt h' h)
  | .inr (.inl ⟨h', _⟩) => Nat.noConfusion h'
  | .inr (.inr ⟨h', _⟩) => Nat.noConfusion h'

theorem nT0 {a' b' a : Nat} (h : a' < a) : ¬ memT a' b' 0 a := fun hm => match hm with
  | .inl ⟨_, h'⟩ => Nat.lt_irrefl a (Nat.lt_of_le_of_lt h' h)
  | .inr (.inl ⟨h', _⟩) => Nat.noConfusion h'
  | .inr (.inr ⟨h', _⟩) => Nat.noConfusion h'

theorem nS1 {a' b' b : Nat} (h : b' < b) : ¬ memS a' b' 1 b := fun hm => match hm with
  | .inl ⟨h', _⟩ => Nat.noConfusion h'
  | .inr (.inl ⟨_, _, h'⟩) => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h' h)
  | .inr (.inr ⟨h', _⟩) => Nat.noConfusion h' (fun h'' => Nat.noConfusion h'')

theorem nT1 {a' b' b : Nat} (h : b' < b) : ¬ memT a' b' 1 b := fun hm => match hm with
  | .inl ⟨h', _⟩ => Nat.noConfusion h'
  | .inr (.inl ⟨_, _, h'⟩) => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h' h)
  | .inr (.inr ⟨h', _⟩) => Nat.noConfusion h' (fun h'' => Nat.noConfusion h'')

theorem nS2 {a' b' b : Nat} (h : b ≤ b') : ¬ memS a' b' 2 b := fun hm => match hm with
  | .inl ⟨h', _⟩ => Nat.noConfusion h'
  | .inr (.inl ⟨h', _⟩) => Nat.noConfusion h' (fun h'' => Nat.noConfusion h'')
  | .inr (.inr ⟨_, h'⟩) => Nat.not_succ_le_self b' (Nat.le_trans h' h)

theorem uW_ne2 {a b j : Nat} (h : j ≤ b + 1) : uW a b j ≠ 2 := fun e => by
  have h1 : uW a b j ≤ 1 := by
    show stp a j + stp (b + 1) j ≤ 1
    rw [stp_lo h]
    exact stp_le1 a j
  rw [e] at h1
  exact Nat.not_succ_le_self 1 h1

section taustep

variable {n a b : Nat} (hab : a ≤ b) (hb : b ≤ n) (ha : a ≤ n)

include hab in
/-- vT is injective away from a, a+1, b+1, b+2 -/
theorem vT_inj_off {i j : Nat} (h1 : i ≠ a) (h2 : i ≠ a + 1) (h3 : i ≠ b + 1) (h4 : i ≠ b + 2)
    (e : vT a b j = vT a b i) : j = i :=
  have hd : dg (b + 1) i ≠ a ∧ dg (b + 1) i ≠ a + 1 := match Nat.lt_or_ge (b + 1) i with
    | .inr hi => by rw [dg_lt (Nat.lt_succ_of_le hi)]; exact ⟨h1, h2⟩
    | .inl hi => match i, hi, h4 with
      | 0, hi, _ => absurd hi (Nat.not_lt_zero _)
      | s + 1, hi, h4 =>
        have hs : b + 1 < s := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun e' => h4 (congrArg (· + 1) e'.symm))
        by
          rw [dg_1 (Nat.le_of_lt_succ hi)]
          exact ⟨fun e' => Nat.lt_irrefl s (Nat.lt_of_le_of_lt (Nat.le_of_eq e') (Nat.lt_trans
              (Nat.lt_succ_of_le hab) hs)),
            fun e' => Nat.lt_irrefl s (Nat.lt_of_le_of_lt (Nat.le_of_eq e') (Nat.lt_of_le_of_lt
              (Nat.succ_le_succ hab) hs))⟩
  dg_inj_off (b + 1) h3 h4 (dg_inj_off a hd.1 hd.2 e)

include hab hb in
/-- S ∩ <tau a b> lies in the horn at (1,a) -/
theorem tau_hornIn (q : Nat) (g : DHom q (n + 2))
    (h : (PreT.{w} n a b).P q (mp (Pr.{w} n) g (tau ha hb))) :
    ∃ i, i ≤ n + 2 ∧ i ≠ a + 1 ∧ ∀ r, r ≤ q → g.f r ≠ i :=
  match h with
  | .inl (.inl (.inl h0)) => ⟨0, Nat.zero_le _, fun e => Nat.noConfusion e,
      missV (Q := fun x _ => x ≠ 0) (U := uW a b) (V := vT a b) g h0 (fun hne => hne (uW_0 hab (Nat.zero_le a)))⟩
  | .inl (.inl (.inr h2)) => ⟨n + 2, Nat.le_refl _,
      fun e => Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_eq (congrArg Nat.pred e)) ha),
      missV (Q := fun x _ => x ≠ 2) (U := uW a b) (V := vT a b) g h2
        (fun hne => hne (uW_2 hab (Nat.succ_lt_succ (Nat.lt_succ_of_le hb))))⟩
  | .inl (.inr ⟨y, hy, hv⟩) => match Nat.lt_or_ge a y with
    | .inr hya => ⟨y, Nat.le_trans hy (Nat.le_trans (Nat.le_succ n) (Nat.le_succ _)),
        ne_of_lt' (Nat.lt_succ_of_le hya),
        missV (Q := fun _ v => v ≠ y) (U := uW a b) (V := vT a b) g hv (fun hne => hne (vT_0 hab hya))⟩
    | .inl hay => match Nat.lt_or_ge b y with
      | .inr hyb => ⟨y + 1, Nat.le_succ_of_le (Nat.succ_le_succ hy),
          fun e => ne_of_lt' hay (congrArg Nat.pred e).symm,
          missV (Q := fun _ v => v ≠ y) (U := uW a b) (V := vT a b) g hv
            (fun hne => hne (vT_1 (Nat.le_of_lt hay) hyb))⟩
      | .inl hby => ⟨y + 2, Nat.succ_le_succ (Nat.succ_le_succ hy),
          fun e => ne_of_lt' (Nat.lt_trans hay (Nat.lt_succ_self y)) (congrArg Nat.pred e).symm,
          missV (Q := fun _ v => v ≠ y) (U := uW a b) (V := vT a b) g hv
            (fun hne => hne (vT_2 hab (Nat.le_of_lt hby)))⟩
  | .inr (.inl ⟨⟨a', b'⟩, ⟨hc1, _⟩, hm⟩) => match Nat.lt_or_ge b' b with
    | .inl hb' => match Nat.lt_or_ge a b with
      | .inl hab' => ⟨b + 1, Nat.le_succ_of_le (Nat.succ_le_succ hb),
          fun e => ne_of_lt' hab' (congrArg Nat.pred e).symm,
          missV (Q := memS a' b') (U := uW a b) (V := vT a b) g hm
            (by rw [uW_1 hab (Nat.le_refl b), vT_1 hab (Nat.le_refl b)]; exact nS1 hb')⟩
      | .inr hba => ⟨a, Nat.le_trans ha (Nat.le_trans (Nat.le_succ n) (Nat.le_succ _)), ne_succ_self' a,
          missV (Q := memS a' b') (U := uW a b) (V := vT a b) g hm
            (by
              rw [uW_0 hab (Nat.le_refl a), vT_0 hab (Nat.le_refl a)]
              exact nS0 (Nat.lt_of_le_of_lt hc1 (Nat.lt_of_lt_of_le hb' hba)))⟩
    | .inr hbb => ⟨b + 2, Nat.succ_le_succ (Nat.succ_le_succ hb),
        fun e => Nat.not_succ_le_self b (Nat.le_trans (Nat.le_of_eq (congrArg Nat.pred e)) hab),
        missV (Q := memS a' b') (U := uW a b) (V := vT a b) g hm
          (by
            rw [uW_2 hab (Nat.lt_succ_self (b + 1)), vT_2 hab (Nat.le_refl b)]
            exact nS2 hbb)⟩
  | .inr (.inr ⟨⟨a', b'⟩, ⟨hc1, _, hearl⟩, hm⟩) => match Nat.lt_or_ge a' a with
    | .inl ha' => ⟨a, Nat.le_trans ha (Nat.le_trans (Nat.le_succ n) (Nat.le_succ _)), ne_succ_self' a,
        missV (Q := memT a' b') (U := uW a b) (V := vT a b) g hm
          (by rw [uW_0 hab (Nat.le_refl a), vT_0 hab (Nat.le_refl a)]; exact nT0 ha')⟩
    | .inr ha' =>
      have hb' : b' < b := hearl.elim id (fun ⟨_, h'⟩ => absurd h' (Nat.not_lt_of_ge ha'))
      have hab' : a < b := Nat.lt_of_le_of_lt (Nat.le_trans ha' hc1) hb'
      ⟨b + 1, Nat.le_succ_of_le (Nat.succ_le_succ hb),
        fun e => ne_of_lt' hab' (congrArg Nat.pred e).symm,
        missV (Q := memT a' b') (U := uW a b) (V := vT a b) g hm
          (by rw [uW_1 hab (Nat.le_refl b), vT_1 hab (Nat.le_refl b)]; exact nT1 hb')⟩

include hab in
/-- vertices of tau a b other than (0,a) lie on tau (a-1) b -/
theorem memT_pred (hp : 0 < a) {j : Nat} (hj : j ≠ a) : memT (Nat.pred a) b (uW a b j) (vT a b j) :=
  ta_cases (a := a) (b := b) (P := fun j => j ≠ a → memT (Nat.pred a) b (uW a b j) (vT a b j))
    (fun i h hne => .inl ⟨uW_0 hab h, by
      rw [vT_0 hab h]
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne h hne)
        (Nat.le_of_eq (pred_succ_of_pos hp).symm))⟩)
    (fun y h1 h2 _ => .inr (.inl ⟨uW_1 h1 h2, by
      rw [vT_1 h1 h2]; exact ⟨Nat.le_trans (Nat.pred_le a) h1, h2⟩⟩))
    (fun y h _ => .inr (.inr ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_succ_of_le h)),
      by rw [vT_2 hab h]; exact h⟩)) j hj

include hab in
/-- vertices of tau a b other than (1,b) lie on sgm a (b-1) -/
theorem memS_tauB (hlt : a < b) {j : Nat} (hj : j ≠ b + 1) : memS a (Nat.pred b) (uW a b j) (vT a b j) :=
  have hbp : Nat.pred b + 1 = b := pred_succ_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) hlt)
  ta_cases (a := a) (b := b) (P := fun j => j ≠ b + 1 → memS a (Nat.pred b) (uW a b j) (vT a b j))
    (fun i h _ => .inl ⟨uW_0 hab h, by rw [vT_0 hab h]; exact h⟩)
    (fun y h1 h2 hne => .inr (.inl ⟨uW_1 h1 h2, by
      rw [vT_1 h1 h2]
      exact ⟨h1, Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
        (Nat.lt_of_le_of_ne h2 (fun e => hne (congrArg (· + 1) e))) (Nat.le_of_eq hbp.symm))⟩⟩))
    (fun y h _ => .inr (.inr ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_succ_of_le h)),
      by rw [vT_2 hab h]; exact Nat.le_trans (Nat.le_of_eq hbp) h⟩)) j hj

include hab in
/-- vertices of tau a b other than (2,b) lie on sgm a b -/
theorem memS_tauC {j : Nat} (hj : j ≠ b + 2) : memS a b (uW a b j) (vT a b j) :=
  ta_cases (a := a) (b := b) (P := fun j => j ≠ b + 2 → memS a b (uW a b j) (vT a b j))
    (fun i h _ => .inl ⟨uW_0 hab h, by rw [vT_0 hab h]; exact h⟩)
    (fun y h1 h2 _ => .inr (.inl ⟨uW_1 h1 h2, by rw [vT_1 h1 h2]; exact ⟨h1, h2⟩⟩))
    (fun y h hne => .inr (.inr ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_succ_of_le h)), by
      rw [vT_2 hab h]
      exact Nat.lt_of_le_of_ne h (fun e => hne (congrArg (· + 2) e.symm))⟩)) j hj

include hab hb in
/-- the faces of tau a b other than the one at (1,a) lie in the previous stage -/
theorem tau_hornOut (i : Nat) (hi : i ≤ n + 2) (hik : i ≠ a + 1) :
    (PreT.{w} n a b).P (n + 1) (dd (Pr.{w} n) i (tau ha hb)) :=
  match Nat.decEq i a with
  | isTrue he => match Nat.eq_zero_or_pos a with
    | .inl h0 => .inl (.inl (.inl (fun r _ => uW_pos (by rw [he, h0]; exact sk0_pos r))))
    | .inr hp => .inr (.inr ⟨(Nat.pred a, b), ⟨Nat.le_trans (Nat.pred_le a) hab, hb,
        .inr ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (pred_succ_of_pos hp))⟩⟩,
        fun r _ => memT_pred hab hp (fun e => sk_ne i r (e.trans he.symm))⟩)
  | isFalse hna => match Nat.decEq i (b + 1) with
    | isTrue he =>
      have hlt : a < b := Nat.lt_of_le_of_ne hab (fun e => hik (he.trans (congrArg (· + 1) e.symm)))
      have hbp : Nat.pred b + 1 = b := pred_succ_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le a) hlt)
      .inr (.inl ⟨(a, Nat.pred b),
        ⟨Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt (Nat.le_of_eq hbp.symm)),
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq hbp)) hb⟩,
        fun r _ => memS_tauB hab hlt (fun e => sk_ne i r (e.trans he.symm))⟩)
    | isFalse hnb => match Nat.decEq i (b + 2) with
      | isTrue he => match Nat.lt_or_ge b n with
        | .inl hbn => .inr (.inl ⟨(a, b), ⟨hab, hbn⟩,
            fun r _ => memS_tauC hab (fun e => sk_ne i r (e.trans he.symm))⟩)
        | .inr hnb' => .inl (.inl (.inr (fun r hr => uW_ne2 (by
            rw [he]
            show sk (b + 2) r ≤ b + 1
            rw [sk_lt (Nat.lt_succ_of_le (Nat.le_trans hr (Nat.succ_le_succ hnb')))]
            exact Nat.le_trans hr (Nat.succ_le_succ hnb')))))
      | isFalse hnc => .inl (.inr ⟨vT a b i,
          (dComp (degen (n + 1) (b + 1) (Nat.succ_le_succ hb)) (degen n a ha)).bound i hi,
          fun r _ e => sk_ne i r (vT_inj_off hab hna hik hnb hnc e)⟩)

end taustep

/-- the next tau stage lies in the previous one with tau a b attached -/
theorem inclT {n a b a2 b2 : Nat} (hab : a ≤ b) (hb : b ≤ n) (ha : a ≤ n)
    (hnext : ∀ a' b', a' ≤ b' → earlier a' b' a2 b2 → earlier a' b' a b ∨ (a' = a ∧ b' = b)) :
    ∀ q z, (PreT.{w} n a2 b2).P q z → (genSub (PreT.{w} n a b) (tau ha hb)).P q z
  | _, _, .inl h0 => .inl (.inl h0)
  | _, _, .inr (.inl hs) => .inl (.inr (.inl hs))
  | _, z, .inr (.inr ⟨⟨a', b'⟩, ⟨c1, c2, c3⟩, hm⟩) => match hnext a' b' c1 c3 with
    | .inl he => .inl (.inr (.inr ⟨⟨a', b'⟩, ⟨c1, c2, he⟩, hm⟩))
    | .inr ⟨h1, h2⟩ => .inr (tau_gen hab ha hb z (by subst h1; subst h2; exact hm))

/-- one tau step of the filtration -/
theorem stepT (Kw : ClW.{w}) {X : SSet.{w}} (hQ : Quasi X) {n : Nat} (F0 : PMap (A0.{w} (n := n)) X)
    {a b a2 b2 : Nat} (hab : a ≤ b) (hb : b ≤ n)
    (hnext : ∀ a' b', a' ≤ b' → earlier a' b' a2 b2 → earlier a' b' a b ∨ (a' = a ∧ b' = b))
    (hE : Ext A0 F0 (PreT.{w} n a b)) : Ext A0 F0 (PreT.{w} n a2 b2) :=
  have ha : a ≤ n := Nat.le_trans hab hb
  ext_step Kw A0 F0 hE (fun _ _ h => .inl h) (e := n) (k := a + 1) (tau ha hb) (Nat.succ_pos a)
    (Nat.succ_lt_succ (Nat.lt_succ_of_le ha)) hQ (tau_inj.{w} hab ha hb)
    (tau_hornIn.{w} hab hb ha) (tau_hornOut.{w} hab hb ha) (inclT hab hb ha hnext)

end IC

end Found

#print axioms Found.IC.vT_inj_off
#print axioms Found.IC.tau_hornIn
#print axioms Found.IC.tau_hornOut
#print axioms Found.IC.inclT
#print axioms Found.IC.stepT
#print axioms Found.IC.nS0
#print axioms Found.IC.nT0
#print axioms Found.IC.nS1
#print axioms Found.IC.nT1
#print axioms Found.IC.nS2
#print axioms Found.IC.uW_ne2
#print axioms Found.IC.memT_pred
#print axioms Found.IC.memS_tauB
#print axioms Found.IC.memS_tauC
