/-
  T153 ((infinity,1)-categories), part 34. found/IC34 — the prism
  Delta^1 x Delta^n for Kan complexes: {0} x Delta^n ∪ Delta^1 x ∂Delta^n
  ⊂ Delta^1 x Delta^n is anodyne, in the form: a Kan complex X extends every
  map from the first to the second (prism1_ext).  The simplices
  sj c = <(0,0)..(0,c),(1,c)..(1,n)> are attached for c = n, n-1, ..., 0,
  each along its horn at the vertex (0,c) (an outer horn when c = 0).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC33

namespace Found

namespace IC

open Simp

universe w

/-- the prism Delta^1 x Delta^n -/
abbrev Pr1 (n : Nat) : SSet.{w} := SProd (Simp.{w} 1) (Simp.{w} n)

section p1

variable {n : Nat}

def p1U {q : Nat} (z : ((Pr1.{w} n).obj (q : Nat)).car) : DHom q 1 := z.1.down
def p1V {q : Nat} (z : ((Pr1.{w} n).obj (q : Nat)).car) : DHom q n := z.2.down

def SubV1 (Q : Nat → Nat → Prop) : Sub (Pr1.{w} n) where
  P q z := ∀ r, r ≤ q → Q ((p1U z).f r) ((p1V z).f r)
  P_eqv _ {_ _} e h r hr := subst2 (e.1 r hr) (e.2 r hr) (h r hr)
  P_map g _ h r hr := h (g.f r) (g.bound r hr)

/-- {0} x Delta^n ∪ Delta^1 x ∂Delta^n -/
def A1 : Sub (Pr1.{w} n) :=
  sOr (SubV1 (fun x _ => x ≠ 1)) (sEx (ι := Nat) (fun y => y ≤ n) (fun y => SubV1 (fun _ v => v ≠ y)))

end p1

def stD (c d : Nat) : DHom d 1 := ⟨stp c, fun _ _ => stp_mono c (Nat.le_succ _), fun i _ => stp_le1 c i⟩

/-- the staircase <(0,0)..(0,c),(1,c)..(1,n)> -/
def sj {n : Nat} (c : Nat) (hc : c ≤ n) : ((Pr1.{w} n).obj (n + 1 : Nat)).car := (⟨stD c (n + 1)⟩, ⟨degen n c hc⟩)

def memJ (c x y : Nat) : Prop := (x = 0 ∧ y ≤ c) ∨ (x = 1 ∧ c ≤ y)

theorem sj_cases {c : Nat} {P : Nat → Prop} (h0 : ∀ i, i ≤ c → P i) (h1 : ∀ y, c ≤ y → P (y + 1)) : ∀ i, P i
  | 0 => h0 0 (Nat.zero_le c)
  | y + 1 => match Nat.lt_or_ge c (y + 1) with
    | .inr h => h0 _ h
    | .inl h => h1 y (Nat.le_of_lt_succ h)

theorem sj_at {c x y : Nat} (h : memJ c x y) : stp c (y + x) = x ∧ dg c (y + x) = y :=
  match h with
  | .inl ⟨hx, hy⟩ => by cases hx; exact ⟨stp_lo hy, dg_0 hy⟩
  | .inr ⟨hx, hy⟩ => by cases hx; exact ⟨stp_hi (Nat.lt_succ_of_le hy), dg_1 hy⟩

theorem sj_idx (c i : Nat) : dg c i + stp c i = i :=
  sj_cases (c := c) (P := fun i => dg c i + stp c i = i)
    (fun i h => by rw [dg_0 h, stp_lo h]; exact rfl)
    (fun y h => by rw [dg_1 h, stp_hi (Nat.lt_succ_of_le h)]) i

theorem sj_inj {n c : Nat} (hc : c ≤ n) (q : Nat) (g g' : DHom q (n + 1))
    (e : ((Pr1.{w} n).obj (q : Nat)).eqv (mp (Pr1.{w} n) g (sj c hc)) (mp (Pr1.{w} n) g' (sj c hc))) :
    ∀ r, r ≤ q → g.f r = g'.f r := fun r hr =>
  (sj_idx c (g.f r)).symm.trans
    ((congrArg (fun y => y + stp c (g.f r)) (e.2 r hr : dg c (g.f r) = dg c (g'.f r))).trans
      ((congrArg (fun x => dg c (g'.f r) + x) (e.1 r hr : stp c (g.f r) = stp c (g'.f r))).trans (sj_idx c (g'.f r))))

theorem sj_gen {n c : Nat} (hc : c ≤ n) {q : Nat} (z : ((Pr1.{w} n).obj (q : Nat)).car)
    (h : (SubV1 (n := n) (memJ c)).P q z) :
    ∃ g : DHom q (n + 1), ((Pr1.{w} n).obj (q : Nat)).eqv z (mp (Pr1.{w} n) g (sj c hc)) :=
  ⟨⟨fun r => (p1V z).f r + (p1U z).f r,
    fun r hr => Nat.add_le_add ((p1V z).mono r hr) ((p1U z).mono r hr),
    fun r hr => Nat.add_le_add ((p1V z).bound r hr) ((p1U z).bound r hr)⟩,
   fun r hr => (sj_at (h r hr)).1.symm, fun r hr => (sj_at (h r hr)).2.symm⟩

/-- the stage: A1 and the staircases sj j with j >= c -/
def St (n c : Nat) : Sub (Pr1.{w} n) :=
  sOr A1 (sEx (ι := Nat) (fun j => c ≤ j ∧ j ≤ n) (fun j => SubV1 (memJ j)))

section jstep

variable {m c : Nat} (hc : c ≤ m + 1)

theorem nmemJ {j' : Nat} (h : c + 1 ≤ j') : ¬ memJ j' (stp c (c + 1)) (dg c (c + 1)) := fun hm => by
  rw [stp_hi (Nat.lt_succ_self c), dg_1 (Nat.le_refl c)] at hm
  exact match hm with
    | .inl ⟨h', _⟩ => Nat.noConfusion h'
    | .inr ⟨_, h'⟩ => Nat.not_succ_le_self c (Nat.le_trans h h')

include hc in
theorem sj_hornIn (q : Nat) (g : DHom q (m + 2))
    (h : (St.{w} (m + 1) (c + 1)).P q (mp (Pr1.{w} (m + 1)) g (sj c hc))) :
    ∃ i, i ≤ m + 2 ∧ i ≠ c ∧ ∀ r, r ≤ q → g.f r ≠ i :=
  match h with
  | .inl (.inl hu) => ⟨m + 2, Nat.le_refl _, fun e => Nat.not_succ_le_self (m + 1) (Nat.le_trans (Nat.le_of_eq e) hc),
      missV (Q := fun x _ => x ≠ 1) (U := stp c) (V := dg c) g hu
        (fun hne => hne (stp_hi (Nat.lt_succ_of_le hc)))⟩
  | .inl (.inr ⟨y, hy, hv⟩) => match Nat.lt_or_ge y c with
    | .inl hyc => ⟨y, Nat.le_succ_of_le hy, ne_of_lt' hyc,
        missV (Q := fun _ v => v ≠ y) (U := stp c) (V := dg c) g hv (fun hne => hne (dg_0 (Nat.le_of_lt hyc)))⟩
    | .inr hcy => ⟨y + 1, Nat.succ_le_succ hy, fun e => ne_of_lt' (Nat.lt_succ_of_le hcy) e.symm,
        missV (Q := fun _ v => v ≠ y) (U := stp c) (V := dg c) g hv (fun hne => hne (dg_1 hcy))⟩
  | .inr ⟨j', ⟨hj1, _⟩, hm⟩ => ⟨c + 1, Nat.succ_le_succ hc, fun e => ne_succ_self' c e.symm,
      missV (Q := memJ j') (U := stp c) (V := dg c) g hm (nmemJ hj1)⟩

theorem memJ_next {j : Nat} (hj : j ≠ c + 1) : memJ (c + 1) (stp c j) (dg c j) :=
  sj_cases (c := c) (P := fun j => j ≠ c + 1 → memJ (c + 1) (stp c j) (dg c j))
    (fun i h _ => .inl ⟨stp_lo h, by rw [dg_0 h]; exact Nat.le_succ_of_le h⟩)
    (fun y h hne => .inr ⟨stp_hi (Nat.lt_succ_of_le h), by
      rw [dg_1 h]
      exact Nat.lt_of_le_of_ne h (fun e => hne (congrArg (· + 1) e.symm))⟩) j hj

include hc in
theorem sj_hornOut (i : Nat) (hi : i ≤ m + 2) (hik : i ≠ c) :
    (St.{w} (m + 1) (c + 1)).P (m + 1) (dd (Pr1.{w} (m + 1)) i (sj c hc)) :=
  match Nat.decEq i (c + 1) with
  | isTrue he => match Nat.lt_or_ge c (m + 1) with
    | .inl hcn => .inr ⟨c + 1, ⟨Nat.le_refl _, hcn⟩, fun r _ => memJ_next (fun e => sk_ne i r (e.trans he.symm))⟩
    | .inr hnc => .inl (.inl (fun r hr => by
        show stp c (sk i r) ≠ 1
        have hr' : r < i := by rw [he]; exact Nat.lt_succ_of_le (Nat.le_trans hr hnc)
        rw [sk_lt hr', stp_lo (Nat.le_trans hr hnc)]
        exact fun e => Nat.noConfusion e))
  | isFalse hne => .inl (.inr ⟨dg c i, (degen (m + 1) c hc).bound i hi,
      fun r _ e => sk_ne i r (dg_inj_off c hik hne e)⟩)

theorem inclJ : ∀ q z, (St.{w} (m + 1) c).P q z → (genSub (St.{w} (m + 1) (c + 1)) (sj c hc)).P q z
  | _, _, .inl h0 => .inl (.inl h0)
  | _, z, .inr ⟨j', ⟨h1, h2⟩, hm⟩ => match Nat.lt_or_ge c j' with
    | .inl h => .inl (.inr ⟨j', ⟨h, h2⟩, hm⟩)
    | .inr h => .inr (sj_gen hc z (by
        have e : j' = c := Nat.le_antisymm h h1
        subst e
        exact hm))

end jstep

theorem before1 {n q : Nat} {U : DHom q 1} {V : DHom q n} {r r' : Nat} (hr : r ≤ q) (hr' : r' ≤ q)
    (h : U.f r' < U.f r) : V.f r' ≤ V.f r :=
  match Nat.lt_or_ge r' r with
  | .inl h' => dmono V (Nat.le_of_lt h') hr
  | .inr h' => absurd (dmono U h' hr') (Nat.not_le_of_gt h)

theorem cover1 {n q : Nat} (z : ((Pr1.{w} n).obj (q : Nat)).car) : (St.{w} n 0).P q z :=
  .inr ⟨mxv 0 (p1U z).f (p1V z).f q, ⟨Nat.zero_le _, mxv_le q (fun r hr _ => (p1V z).bound r hr)⟩,
    fun r hr => match Nat.lt_or_ge 0 ((p1U z).f r) with
    | .inr h0 => .inl ⟨Nat.eq_zero_of_le_zero h0, le_mxv q r hr h0⟩
    | .inl h0 => .inr ⟨Nat.le_antisymm ((p1U z).bound r hr) h0,
        mxv_le q (fun _ hr' hu' => before1 hr hr' (Nat.lt_of_le_of_lt hu' h0))⟩⟩

section run1

variable (Kw : ClW.{w}) {X : SSet.{w}} (hK : Kan X)

include Kw hK in
theorem allJ {m : Nat} (F0 : PMap (A1.{w} (n := m + 1)) X) :
    ∀ d c, c + d = m + 2 → Ext A1 F0 (St.{w} (m + 1) c)
  | 0, _, h => ext_base (fun _ _ hz => match hz with
      | .inl h0 => h0
      | .inr ⟨_, ⟨h1, h2⟩, _⟩ => absurd (Nat.le_trans (Nat.le_trans (Nat.le_of_eq h.symm) h1) h2)
          (Nat.not_succ_le_self _))
  | d + 1, c, h =>
    have hc : c ≤ m + 1 := Nat.le_trans (Nat.le_add_right c d) (Nat.le_of_eq (Nat.succ.inj h))
    ext_stepG Kw A1 F0 (allJ F0 d (c + 1) ((Nat.succ_add c d).trans h)) (fun _ _ h0 => .inl h0)
      (e := m) (k := c) (sj c hc) (m + 2) (Nat.le_refl _)
      (fun e => Nat.not_succ_le_self (m + 1) (Nat.le_trans (Nat.le_of_eq e) hc))
      (hK m c (Nat.le_succ_of_le hc)) (sj_inj.{w} hc) (sj_hornIn.{w} hc) (sj_hornOut.{w} hc) (inclJ hc)

def z00 : ((Pr1.{w} 0).obj (0 : Nat)).car := (⟨cst0 1⟩, ⟨cst0 0⟩)

include Kw hK in
/-- {0} x Delta^n ∪ Delta^1 x ∂Delta^n ⊂ Delta^1 x Delta^n: Kan complexes extend along it -/
theorem prism1_ext : ∀ (n : Nat) (F0 : PMap (A1.{w} (n := n)) X),
    ∃ φ : PNat (Pr1.{w} n) X, ∀ q (z : ((Pr1.{w} n).obj (q : Nat)).car) (h0 : (A1.{w} (n := n)).P q z),
      (X.obj (q : Nat)).eqv (φ.app q z) (F0.app q z h0)
  | 0, F0 =>
    have h00 : (A1.{w} (n := 0)).P 0 z00 := .inl (fun _ _ e => Nat.noConfusion e)
    ⟨{ app := fun q _ => mp X (cstAll q) (F0.app 0 z00 h00)
       app_eqv := fun _ {_ _} _ => (X.obj _).refl _
       nat := fun {_ _} g _ => (X.obj _).trans (mp_resp X (g := dComp g (cstAll _)) (fun _ _ => rfl) _)
         ((X.obj _).symm (mp_comp X g (cstAll _) _)) },
     fun q z h0 =>
      have hz : ((Pr1.{w} 0).obj (q : Nat)).eqv z (mp (Pr1.{w} 0) (cstAll q) z00) :=
        ⟨fun r hr => match h0 with
          | .inl hu => match Nat.lt_or_ge 0 ((p1U z).f r) with
            | .inr h => Nat.eq_zero_of_le_zero h
            | .inl h => absurd (Nat.le_antisymm ((p1U z).bound r hr) h) (hu r hr)
          | .inr ⟨_, hy, hv⟩ => absurd ((Nat.eq_zero_of_le_zero ((p1V z).bound 0 (Nat.zero_le q))).trans
              (Nat.eq_zero_of_le_zero hy).symm) (hv 0 (Nat.zero_le q)),
         fun r hr => Nat.eq_zero_of_le_zero ((p1V z).bound r hr)⟩
      (X.obj _).symm ((X.obj _).trans (F0.app_eqv q hz h0 ((A1.{w} (n := 0)).P_map (cstAll q) z00 h00))
        (F0.nat (cstAll q) z00 h00))⟩
  | m + 1, F0 => match ext_mono (S' := sTop (Pr1.{w} (m + 1))) (fun _ z _ => cover1 z)
      (allJ Kw hK F0 (m + 2) 0 (Nat.zero_add _)) with
    | ⟨G, hG⟩ => ⟨{
        app := fun q z => G.app q z trivial
        app_eqv := fun q {_ _} e => G.app_eqv q e trivial trivial
        nat := fun {_ _} g z => (X.obj _).trans (G.app_eqv _ (((Pr1.{w} (m + 1)).obj _).refl _) _ _)
          (G.nat g z trivial) },
      fun q z h0 => hG q z h0 trivial⟩

end run1

end IC

end Found

#print axioms Found.IC.sj_hornIn
#print axioms Found.IC.sj_hornOut
#print axioms Found.IC.cover1
#print axioms Found.IC.allJ
#print axioms Found.IC.prism1_ext
#print axioms Found.IC.sj_cases
#print axioms Found.IC.sj_at
#print axioms Found.IC.sj_idx
#print axioms Found.IC.sj_inj
#print axioms Found.IC.sj_gen
#print axioms Found.IC.nmemJ
#print axioms Found.IC.memJ_next
#print axioms Found.IC.inclJ
#print axioms Found.IC.before1
