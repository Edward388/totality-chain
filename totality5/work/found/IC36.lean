/-
  T153 ((infinity,1)-categories), part 36. found/IC36 — the Delta^1 prism
  for Kan complexes, other end: {1} x Delta^n ∪ Delta^1 x ∂Delta^n ⊂
  Delta^1 x Delta^n (prism1e_ext).  The staircases sj c are attached for
  c = 0, 1, ..., n, each along its horn at the vertex (1,c) (an outer horn
  when c = n).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC35

namespace Found

namespace IC

open Simp

universe w

/-- {1} x Delta^n ∪ Delta^1 x ∂Delta^n -/
def A1e {n : Nat} : Sub (Pr1.{w} n) :=
  sOr (SubV1 (fun x _ => x ≠ 0)) (sEx (ι := Nat) (fun y => y ≤ n) (fun y => SubV1 (fun _ v => v ≠ y)))

/-- the stage: A1e and the staircases sj j with j < c -/
def Ste (n c : Nat) : Sub (Pr1.{w} n) :=
  sOr A1e (sEx (ι := Nat) (fun j => j < c ∧ j ≤ n) (fun j => SubV1 (memJ j)))

section estep

variable {m c : Nat} (hc : c ≤ m + 1)

theorem nmemJ0 {j' : Nat} (h : j' < c) : ¬ memJ j' (stp c c) (dg c c) := fun hm => by
  rw [stp_lo (Nat.le_refl c), dg_0 (Nat.le_refl c)] at hm
  exact match hm with
    | .inl ⟨_, h'⟩ => Nat.lt_irrefl c (Nat.lt_of_le_of_lt h' h)
    | .inr ⟨h', _⟩ => Nat.noConfusion h'

include hc in
theorem sje_hornIn (q : Nat) (g : DHom q (m + 2))
    (h : (Ste.{w} (m + 1) c).P q (mp (Pr1.{w} (m + 1)) g (sj c hc))) :
    ∃ i, i ≤ m + 2 ∧ i ≠ c + 1 ∧ ∀ r, r ≤ q → g.f r ≠ i :=
  match h with
  | .inl (.inl hu) => ⟨0, Nat.zero_le _, fun e => Nat.noConfusion e,
      missV (Q := fun x _ => x ≠ 0) (U := stp c) (V := dg c) g hu
        (fun hne => hne (stp_lo (Nat.zero_le c)))⟩
  | .inl (.inr ⟨y, hy, hv⟩) => match Nat.lt_or_ge c y with
    | .inr hyc => ⟨y, Nat.le_succ_of_le hy, ne_of_lt' (Nat.lt_succ_of_le hyc),
        missV (Q := fun _ v => v ≠ y) (U := stp c) (V := dg c) g hv (fun hne => hne (dg_0 hyc))⟩
    | .inl hcy => ⟨y + 1, Nat.succ_le_succ hy, fun e => ne_of_lt' hcy (congrArg Nat.pred e).symm,
        missV (Q := fun _ v => v ≠ y) (U := stp c) (V := dg c) g hv (fun hne => hne (dg_1 (Nat.le_of_lt hcy)))⟩
  | .inr ⟨j', ⟨hj1, _⟩, hm⟩ => ⟨c, Nat.le_succ_of_le hc, ne_succ_self' c,
      missV (Q := memJ j') (U := stp c) (V := dg c) g hm (nmemJ0 hj1)⟩

theorem memJ_prev (hp : 0 < c) {j : Nat} (hj : j ≠ c) : memJ (Nat.pred c) (stp c j) (dg c j) :=
  sj_cases (c := c) (P := fun j => j ≠ c → memJ (Nat.pred c) (stp c j) (dg c j))
    (fun i h hne => .inl ⟨stp_lo h, by
      rw [dg_0 h]
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne h hne)
        (Nat.le_of_eq (pred_succ_of_pos hp).symm))⟩)
    (fun y h _ => .inr ⟨stp_hi (Nat.lt_succ_of_le h), by rw [dg_1 h]; exact Nat.le_trans (Nat.pred_le c) h⟩) j hj

include hc in
theorem sje_hornOut (i : Nat) (hi : i ≤ m + 2) (hik : i ≠ c + 1) :
    (Ste.{w} (m + 1) c).P (m + 1) (dd (Pr1.{w} (m + 1)) i (sj c hc)) :=
  match Nat.decEq i c with
  | isTrue he => match Nat.eq_zero_or_pos c with
    | .inl h0 => .inl (.inl (fun r _ => by
        show stp c (sk i r) ≠ 0
        rw [he, h0, sk_ge (Nat.zero_le r), stp_hi (Nat.succ_pos r)]
        exact fun e => Nat.noConfusion e))
    | .inr hp => .inr ⟨Nat.pred c, ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (pred_succ_of_pos hp)),
          Nat.le_trans (Nat.pred_le c) hc⟩,
        fun r _ => memJ_prev hp (fun e => sk_ne i r (e.trans he.symm))⟩
  | isFalse hne => .inl (.inr ⟨dg c i, (degen (m + 1) c hc).bound i hi,
      fun r _ e => sk_ne i r (dg_inj_off c hne hik e)⟩)

theorem inclJe : ∀ q z, (Ste.{w} (m + 1) (c + 1)).P q z → (genSub (Ste.{w} (m + 1) c) (sj c hc)).P q z
  | _, _, .inl h0 => .inl (.inl h0)
  | _, z, .inr ⟨j', ⟨h1, h2⟩, hm⟩ => match Nat.lt_or_ge j' c with
    | .inl h => .inl (.inr ⟨j', ⟨h, h2⟩, hm⟩)
    | .inr h => .inr (sj_gen hc z (by
        have e : j' = c := Nat.le_antisymm (Nat.le_of_lt_succ h1) h
        subst e
        exact hm))

end estep

theorem cover1e {n q : Nat} (z : ((Pr1.{w} n).obj (q : Nat)).car) : (Ste.{w} n (n + 1)).P q z :=
  have hb : mxv 0 (p1U z).f (p1V z).f q ≤ n := mxv_le q (fun r hr _ => (p1V z).bound r hr)
  .inr ⟨mxv 0 (p1U z).f (p1V z).f q, ⟨Nat.lt_succ_of_le hb, hb⟩,
    fun r hr => match Nat.lt_or_ge 0 ((p1U z).f r) with
    | .inr h0 => .inl ⟨Nat.eq_zero_of_le_zero h0, le_mxv q r hr h0⟩
    | .inl h0 => .inr ⟨Nat.le_antisymm ((p1U z).bound r hr) h0,
        mxv_le q (fun _ hr' hu' => before1 hr hr' (Nat.lt_of_le_of_lt hu' h0))⟩⟩

section rune

variable (Kw : ClW.{w}) {X : SSet.{w}} (hK : Kan X)

include Kw hK in
theorem allJe {m : Nat} (F0 : PMap (A1e.{w} (n := m + 1)) X) :
    ∀ c, c ≤ m + 2 → Ext A1e F0 (Ste.{w} (m + 1) c)
  | 0, _ => ext_base (fun _ _ hz => match hz with
      | .inl h0 => h0
      | .inr ⟨_, ⟨h1, _⟩, _⟩ => absurd h1 (Nat.not_lt_zero _))
  | c + 1, h =>
    have hc : c ≤ m + 1 := Nat.le_of_succ_le_succ h
    ext_stepG Kw A1e F0 (allJe F0 c (Nat.le_succ_of_le hc)) (fun _ _ h0 => .inl h0)
      (e := m) (k := c + 1) (sj c hc) 0 (Nat.zero_le _) (fun e => Nat.noConfusion e)
      (hK m (c + 1) (Nat.succ_le_succ hc)) (sj_inj.{w} hc) (sje_hornIn.{w} hc) (sje_hornOut.{w} hc) (inclJe hc)

def z10 : ((Pr1.{w} 0).obj (0 : Nat)).car := (⟨⟨fun _ => 1, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => Nat.le_refl 1⟩⟩,
  ⟨cst0 0⟩)

include Kw hK in
/-- {1} x Delta^n ∪ Delta^1 x ∂Delta^n ⊂ Delta^1 x Delta^n: Kan complexes extend along it -/
theorem prism1e_ext : ∀ (n : Nat) (F0 : PMap (A1e.{w} (n := n)) X),
    ∃ φ : PNat (Pr1.{w} n) X, ∀ q (z : ((Pr1.{w} n).obj (q : Nat)).car) (h0 : (A1e.{w} (n := n)).P q z),
      (X.obj (q : Nat)).eqv (φ.app q z) (F0.app q z h0)
  | 0, F0 =>
    have h10 : (A1e.{w} (n := 0)).P 0 z10 := .inl (fun _ _ e => Nat.noConfusion e)
    ⟨{ app := fun q _ => mp X (cstAll q) (F0.app 0 z10 h10)
       app_eqv := fun _ {_ _} _ => (X.obj _).refl _
       nat := fun {_ _} g _ => (X.obj _).trans (mp_resp X (g := dComp g (cstAll _)) (fun _ _ => rfl) _)
         ((X.obj _).symm (mp_comp X g (cstAll _) _)) },
     fun q z h0 =>
      have hz : ((Pr1.{w} 0).obj (q : Nat)).eqv z (mp (Pr1.{w} 0) (cstAll q) z10) :=
        ⟨fun r hr => match h0 with
          | .inl hu => match Nat.lt_or_ge 0 ((p1U z).f r) with
            | .inr h => absurd (Nat.eq_zero_of_le_zero h) (hu r hr)
            | .inl h => Nat.le_antisymm ((p1U z).bound r hr) h
          | .inr ⟨_, hy, hv⟩ => absurd ((Nat.eq_zero_of_le_zero ((p1V z).bound 0 (Nat.zero_le q))).trans
              (Nat.eq_zero_of_le_zero hy).symm) (hv 0 (Nat.zero_le q)),
         fun r hr => Nat.eq_zero_of_le_zero ((p1V z).bound r hr)⟩
      (X.obj _).symm ((X.obj _).trans (F0.app_eqv q hz h0 ((A1e.{w} (n := 0)).P_map (cstAll q) z10 h10))
        (F0.nat (cstAll q) z10 h10))⟩
  | m + 1, F0 => match ext_mono (S' := sTop (Pr1.{w} (m + 1))) (fun _ z _ => cover1e z)
      (allJe Kw hK F0 (m + 2) (Nat.le_refl _)) with
    | ⟨G, hG⟩ => ⟨{
        app := fun q z => G.app q z trivial
        app_eqv := fun q {_ _} e => G.app_eqv q e trivial trivial
        nat := fun {_ _} g z => (X.obj _).trans (G.app_eqv _ (((Pr1.{w} (m + 1)).obj _).refl _) _ _)
          (G.nat g z trivial) },
      fun q z h0 => hG q z h0 trivial⟩

end rune

end IC

end Found

#print axioms Found.IC.sje_hornIn
#print axioms Found.IC.sje_hornOut
#print axioms Found.IC.allJe
#print axioms Found.IC.prism1e_ext
#print axioms Found.IC.nmemJ0
#print axioms Found.IC.memJ_prev
#print axioms Found.IC.inclJe
#print axioms Found.IC.cover1e
