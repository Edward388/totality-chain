/-
  T153 ((infinity,1)-categories), part 24. found/IC24 — the prism
  Delta^2 x Delta^n, II: one attaching step packaged (a subcomplex S that
  carries an extension of F0 : A0 -> X passes it to S' ⊆ S ∪ <σ> when
  S ∩ <σ> is an inner horn), and the first half of the filtration: the
  simplices sgm a b (a <= b < n), in the order (b, a), each attached along
  its inner horn at the vertex (1,a).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC23

namespace Found

namespace IC

open Simp

universe w

/-! ## one attaching step -/

section gen

variable (Kw : ClW.{w}) {B X : SSet.{w}} (Z0 : Sub B) (F0 : PMap Z0 X)

/-- S carries an extension of F0 -/
def Ext (S : Sub B) : Prop :=
  ∃ G : PMap S X, ∀ q (z : (B.obj (q : Nat)).car) (h0 : Z0.P q z) (hS : S.P q z),
    (X.obj (q : Nat)).eqv (G.app q z hS) (F0.app q z h0)

include Kw in
theorem ext_step {S S' : Sub B} (hE : Ext Z0 F0 S) (hA0 : ∀ q z, Z0.P q z → S.P q z)
    {e k : Nat} (σ : (B.obj (e + 2 : Nat)).car) (hk0 : 0 < k) (hk : k < e + 2) (hQ : Quasi X)
    (inj : ∀ (q : Nat) (g g' : DHom q (e + 2)), (B.obj (q : Nat)).eqv (mp B g σ) (mp B g' σ) →
      ∀ r, r ≤ q → g.f r = g'.f r)
    (hornIn : ∀ (q : Nat) (g : DHom q (e + 2)), S.P q (mp B g σ) →
      ∃ i, i ≤ e + 2 ∧ i ≠ k ∧ ∀ r, r ≤ q → g.f r ≠ i)
    (hornOut : ∀ i, i ≤ e + 2 → i ≠ k → S.P (e + 1) (dd B i σ))
    (hincl : ∀ q z, S'.P q z → (genSub S σ).P q z) : Ext Z0 F0 S' :=
  match hE with
  | ⟨G, hG⟩ => match attach Kw G σ hk0 hk hQ inj hornIn hornOut with
    | ⟨G1, h1⟩ => ⟨pres G1 hincl, fun q z h0 _ =>
        (X.obj _).trans (G1.app_eqv q ((B.obj _).refl z) _ (.inl (hA0 q z h0)))
          ((X.obj _).trans (h1 q z (hA0 q z h0)) (hG q z h0 (hA0 q z h0)))⟩

end gen

/-! ## small facts -/

theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b := fun e => by cases e; exact Nat.lt_irrefl a h

theorem ne_succ_self' (a : Nat) : a ≠ a + 1 := ne_of_lt' (Nat.lt_succ_self a)

theorem sk_ne (i r : Nat) : sk i r ≠ i :=
  match Nat.lt_or_ge r i with
  | .inl h => by rw [sk_lt h]; exact ne_of_lt' h
  | .inr h => by rw [sk_ge h]; exact fun e => ne_of_lt' (Nat.lt_succ_of_le h) e.symm

theorem sk0_pos (r : Nat) : 0 < sk 0 r := by rw [sk_ge (Nat.zero_le r)]; exact Nat.succ_pos r

theorem uW_pos {a b j : Nat} (h : a < j) : uW a b j ≠ 0 := fun e => by
  have h1 : uW a b j = stp (b + 1) j + 1 := by
    show stp a j + stp (b + 1) j = stp (b + 1) j + 1
    rw [stp_hi h, Nat.add_comm]
  exact Nat.noConfusion (h1.symm.trans e)

/-- dg a is injective away from a, a+1 -/
theorem dg_inj_off (a : Nat) {i j : Nat} (h1 : i ≠ a) (h2 : i ≠ a + 1) (e : dg a j = dg a i) : j = i :=
  match Nat.lt_or_ge a i with
  | .inr hia =>
    have hlt : i < a := Nat.lt_of_le_of_ne hia h1
    match Nat.lt_or_ge a j with
    | .inr hja => by rw [dg_0 hja, dg_0 hia] at e; exact e
    | .inl haj => match j, haj, e with
      | 0, haj, _ => absurd haj (Nat.not_lt_zero a)
      | t + 1, haj, e => by
        rw [dg_1 (Nat.le_of_lt_succ haj), dg_0 hia] at e
        exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.le_of_lt_succ haj) (Nat.le_of_eq e))) (Nat.lt_irrefl i)
  | .inl hai => match i, hai, h2, e with
    | 0, hai, _, _ => absurd hai (Nat.not_lt_zero a)
    | s + 1, hai, h2, e =>
      have has : a < s := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hai) (fun e' => h2 (congrArg (· + 1) e'.symm))
      match Nat.lt_or_ge a j with
      | .inr hja => by
        rw [dg_0 hja, dg_1 (Nat.le_of_lt has)] at e
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq e.symm) hja) has) (Nat.lt_irrefl s)
      | .inl haj => match j, haj, e with
        | 0, haj, _ => absurd haj (Nat.not_lt_zero a)
        | t + 1, haj, e => by
          rw [dg_1 (Nat.le_of_lt_succ haj), dg_1 (Nat.le_of_lt has)] at e
          rw [e]

/-- a vertex condition violated at position w is missed -/
theorem missV {Q : Nat → Nat → Prop} {U V : Nat → Nat} {q d : Nat} (g : DHom q d)
    (h : ∀ r, r ≤ q → Q (U (g.f r)) (V (g.f r))) {w : Nat} (hw : ¬ Q (U w) (V w)) :
    ∀ r, r ≤ q → g.f r ≠ w := fun r hr e => hw (by rw [← e]; exact h r hr)

/-! ## the sgm stages -/

/-- (a', b') comes before (a, b) in the order (b, a) -/
def earlier (a' b' a b : Nat) : Prop := b' < b ∨ (b' = b ∧ a' < a)

/-- the stage before sgm a b -/
def PreS (n a b : Nat) : Sub (Pr.{w} n) :=
  sOr A0 (sEx (ι := Nat × Nat) (fun p => p.1 ≤ p.2 ∧ p.2 < n ∧ earlier p.1 p.2 a b)
    (fun p => SubV (memS p.1 p.2)))

section sgmstep

variable {m a b : Nat} (hab : a ≤ b) (hb : b < m + 1) (ha : a ≤ m + 1)

include hab in
theorem nmemS0 {a' b' : Nat} (h : a' < a) : ¬ memS a' b' (uW a b a) (dg a a) := fun hm => by
  rw [uW_0 hab (Nat.le_refl a), dg_0 (Nat.le_refl a)] at hm
  exact match hm with
    | .inl ⟨_, h'⟩ => Nat.lt_irrefl a (Nat.lt_of_le_of_lt h' h)
    | .inr (.inl ⟨h', _⟩) => Nat.noConfusion h'
    | .inr (.inr ⟨h', _⟩) => Nat.noConfusion h'

include hab in
theorem nmemS1 {a' b' : Nat} (h : b' < b) : ¬ memS a' b' (uW a b (b + 1)) (dg a (b + 1)) := fun hm => by
  rw [uW_1 hab (Nat.le_refl b), dg_1 hab] at hm
  exact match hm with
    | .inl ⟨h', _⟩ => Nat.noConfusion h'
    | .inr (.inl ⟨_, _, h'⟩) => Nat.lt_irrefl b (Nat.lt_of_le_of_lt h' h)
    | .inr (.inr ⟨h', _⟩) => Nat.noConfusion h' (fun h'' => Nat.noConfusion h'')

include hab hb in
/-- S ∩ <sgm a b> lies in the horn at (1,a) -/
theorem sgm_hornIn (q : Nat) (g : DHom q (m + 2))
    (h : (PreS.{w} (m + 1) a b).P q (mp (Pr.{w} (m + 1)) g (sgm (b := b) ha))) :
    ∃ i, i ≤ m + 2 ∧ i ≠ a + 1 ∧ ∀ r, r ≤ q → g.f r ≠ i :=
  match h with
  | .inl (.inl (.inl h0)) => ⟨0, Nat.zero_le _, fun e => Nat.noConfusion e,
      missV (Q := fun x _ => x ≠ 0) (U := uW a b) (V := dg a) g h0 (fun hne => hne (uW_0 hab (Nat.zero_le a)))⟩
  | .inl (.inl (.inr h2)) => ⟨m + 2, Nat.le_refl _,
      fun e => Nat.lt_irrefl (m + 1) (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg Nat.pred e))
        (Nat.lt_succ_of_le (Nat.le_trans hab (Nat.le_of_lt_succ hb)))),
      missV (Q := fun x _ => x ≠ 2) (U := uW a b) (V := dg a) g h2
        (fun hne => hne (uW_2 hab (Nat.succ_lt_succ hb)))⟩
  | .inl (.inr ⟨y, hy, hv⟩) => match Nat.lt_or_ge a y with
    | .inr hya => ⟨y, Nat.le_trans hy (Nat.le_succ _),
        ne_of_lt' (Nat.lt_succ_of_le hya),
        missV (Q := fun _ v => v ≠ y) (U := uW a b) (V := dg a) g hv (fun hne => hne (dg_0 hya))⟩
    | .inl hay => ⟨y + 1, Nat.succ_le_succ hy,
        fun e => ne_of_lt' hay (congrArg Nat.pred e).symm,
        missV (Q := fun _ v => v ≠ y) (U := uW a b) (V := dg a) g hv (fun hne => hne (dg_1 (Nat.le_of_lt hay)))⟩
  | .inr ⟨⟨a', b'⟩, ⟨hc1, _, hearl⟩, hm⟩ => match Nat.lt_or_ge a' a with
    | .inl ha' => ⟨a, Nat.le_trans ha (Nat.le_succ _), ne_succ_self' a,
        missV (Q := memS a' b') (U := uW a b) (V := dg a) g hm (nmemS0 hab ha')⟩
    | .inr ha' =>
      have hb' : b' < b := hearl.elim id (fun ⟨_, h'⟩ => absurd h' (Nat.not_lt_of_ge ha'))
      have hab' : a < b := Nat.lt_of_le_of_lt (Nat.le_trans ha' hc1) hb'
      ⟨b + 1, Nat.le_succ_of_le (Nat.succ_le_of_lt hb),
        fun e => ne_of_lt' hab' (congrArg Nat.pred e).symm,
        missV (Q := memS a' b') (U := uW a b) (V := dg a) g hm (nmemS1 hab hb')⟩

include hab in
/-- vertices of sgm a b other than (0,a) lie on sgm (a-1) b -/
theorem memS_pred (hp : 0 < a) {j : Nat} (hj : j ≠ a) : memS (Nat.pred a) b (uW a b j) (dg a j) :=
  sg_cases (a := a) (b := b) (P := fun j => j ≠ a → memS (Nat.pred a) b (uW a b j) (dg a j))
    (fun i h hne => .inl ⟨uW_0 hab h, by
      rw [dg_0 h]
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne h hne)
        (Nat.le_of_eq (pred_succ_of_pos hp).symm))⟩)
    (fun y h1 h2 _ => .inr (.inl ⟨uW_1 h1 h2, by
      rw [dg_1 h1]; exact ⟨Nat.le_trans (Nat.pred_le a) h1, h2⟩⟩))
    (fun y h _ => .inr (.inr ⟨uW_2 hab (Nat.succ_lt_succ (Nat.lt_of_succ_le h)),
      by rw [dg_1 (Nat.le_trans hab (Nat.le_trans (Nat.le_succ b) h))]; exact h⟩)) j hj

include hab hb in
/-- the faces of sgm a b other than the one at (1,a) lie in the previous stage -/
theorem sgm_hornOut (i : Nat) (hi : i ≤ m + 2) (hik : i ≠ a + 1) :
    (PreS.{w} (m + 1) a b).P (m + 1) (dd (Pr.{w} (m + 1)) i (sgm (b := b) ha)) :=
  have off : i ≠ a → (PreS.{w} (m + 1) a b).P (m + 1) (dd (Pr.{w} (m + 1)) i (sgm (b := b) ha)) :=
    fun h1 => .inl (.inr ⟨dg a i, (degen (m + 1) a ha).bound i hi,
      fun r _ e => sk_ne i r (dg_inj_off a h1 hik e)⟩)
  match Nat.lt_or_ge i a with
  | .inl h => off (ne_of_lt' h)
  | .inr h => match Nat.lt_or_ge a i with
    | .inl h' => off (fun e => ne_of_lt' h' e.symm)
    | .inr h' =>
      have he : i = a := Nat.le_antisymm h' h
      match Nat.eq_zero_or_pos a with
      | .inl h0 => .inl (.inl (.inl (fun r _ => uW_pos (by rw [he, h0]; exact sk0_pos r))))
      | .inr hp => .inr ⟨(Nat.pred a, b), ⟨Nat.le_trans (Nat.pred_le a) hab, hb,
          .inr ⟨rfl, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (pred_succ_of_pos hp))⟩⟩,
          fun r _ => memS_pred hab hp (fun e => sk_ne i r (e.trans he.symm))⟩

end sgmstep

/-! ## the order of the sgm stages -/

theorem next_a {a b : Nat} : ∀ a' b', a' ≤ b' → earlier a' b' (a + 1) b → earlier a' b' a b ∨ (a' = a ∧ b' = b)
  | _, _, _, .inl h => .inl (.inl h)
  | a', _, _, .inr ⟨hb, ha'⟩ => match Nat.lt_or_ge a' a with
    | .inl h => .inl (.inr ⟨hb, h⟩)
    | .inr h => .inr ⟨Nat.le_antisymm (Nat.le_of_lt_succ ha') h, hb⟩

theorem next_b {b : Nat} : ∀ a' b', a' ≤ b' → earlier a' b' 0 (b + 1) → earlier a' b' b b ∨ (a' = b ∧ b' = b)
  | a', b', hab', .inl h => match Nat.lt_or_ge b' b with
    | .inl h' => .inl (.inl h')
    | .inr h' =>
      have hbb : b' = b := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      match Nat.lt_or_ge a' b with
      | .inl h'' => .inl (.inr ⟨hbb, h''⟩)
      | .inr h'' => .inr ⟨Nat.le_antisymm (Nat.le_trans hab' (Nat.le_of_eq hbb)) h'', hbb⟩
  | _, _, _, .inr ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)

/-- the next sgm stage lies in the previous one with sgm a b attached -/
theorem inclS {n a b a2 b2 : Nat} (hab : a ≤ b) (ha : a ≤ n)
    (hnext : ∀ a' b', a' ≤ b' → earlier a' b' a2 b2 → earlier a' b' a b ∨ (a' = a ∧ b' = b)) :
    ∀ q z, (PreS.{w} n a2 b2).P q z → (genSub (PreS.{w} n a b) (sgm (b := b) ha)).P q z
  | _, _, .inl h0 => .inl (.inl h0)
  | _, z, .inr ⟨⟨a', b'⟩, ⟨c1, c2, c3⟩, hm⟩ => match hnext a' b' c1 c3 with
    | .inl he => .inl (.inr ⟨⟨a', b'⟩, ⟨c1, c2, he⟩, hm⟩)
    | .inr ⟨h1, h2⟩ => .inr (sgm_gen hab ha z (by subst h1; subst h2; exact hm))

/-- one sgm step of the filtration -/
theorem stepS (Kw : ClW.{w}) {X : SSet.{w}} (hQ : Quasi X) {m : Nat} (F0 : PMap (A0.{w} (n := m + 1)) X) {a b a2 b2 : Nat}
    (hab : a ≤ b) (hb : b < m + 1)
    (hnext : ∀ a' b', a' ≤ b' → earlier a' b' a2 b2 → earlier a' b' a b ∨ (a' = a ∧ b' = b))
    (hE : Ext A0 F0 (PreS.{w} (m + 1) a b)) : Ext A0 F0 (PreS.{w} (m + 1) a2 b2) :=
  have ha : a ≤ m + 1 := Nat.le_trans hab (Nat.le_of_lt hb)
  ext_step Kw A0 F0 hE (fun _ _ h => .inl h) (e := m) (k := a + 1) (sgm (b := b) ha) (Nat.succ_pos a)
    (Nat.succ_lt_succ (Nat.lt_of_le_of_lt hab hb)) hQ (sgm_inj.{w} hab ha)
    (sgm_hornIn.{w} hab hb ha) (sgm_hornOut.{w} hab hb ha) (inclS hab ha hnext)

end IC

end Found

#print axioms Found.IC.ext_step
#print axioms Found.IC.dg_inj_off
#print axioms Found.IC.sgm_hornIn
#print axioms Found.IC.sgm_hornOut
#print axioms Found.IC.inclS
#print axioms Found.IC.stepS
#print axioms Found.IC.ne_of_lt'
#print axioms Found.IC.ne_succ_self'
#print axioms Found.IC.sk_ne
#print axioms Found.IC.sk0_pos
#print axioms Found.IC.uW_pos
#print axioms Found.IC.missV
#print axioms Found.IC.nmemS0
#print axioms Found.IC.nmemS1
#print axioms Found.IC.memS_pred
#print axioms Found.IC.next_a
#print axioms Found.IC.next_b
