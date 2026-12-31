/-
  Shared tool R2 (reflection), meta point, part 2. found/Refl3 — the closure
  construction and the reflection theorem for Aczel's universe V.{0}:
  * tuples of indices of a level, valuations read from them;
  * the stage αₙ₊₁ = sup of αₙ and of a chosen witness for every listed
    formula and every tuple of parameters from V_{αₙ};
  * α = sup αₙ; V_α has witnesses for every listed formula;
  * reflection: for every finite list of L0 formulas and every β there is
    α with V_β ⊆ V_α such that, for parameters in V_α, each formula holds
    relativised to V_α iff it holds in V.

  Lean 4 core only, hand-written proofs, no axioms.
  Classical point: K (Type) and K1 (choice on Type 1), as parameters.
  CIC dependence: impredicative Prop (power sets in the levels).
-/
import found.Refl2

namespace Found

namespace RF

open WF FO FOCT NBGc

def Tup (I : Type) : Nat → Type
  | 0 => PUnit
  | k + 1 => I × Tup I k

def tvv {I : Type} (g : I → V.{0}) (d0 : V.{0}) : (k : Nat) → Tup I k → Nat → V.{0}
  | 0, _, _ => d0
  | _ + 1, t, 0 => g t.1
  | k + 1, t, n + 1 => tvv g d0 k t.2 n

def mkTup {I : Type} (K : CP.Classical') : (k : Nat) → (P : Nat → I → Prop) → (∀ n, n < k → ∃ i, P n i) → Tup I k
  | 0, _, _ => ⟨⟩
  | k + 1, P, h => (K.ch (P 0) (h 0 (Nat.zero_lt_succ k)),
      mkTup K k (fun n i => P (n + 1) i) (fun n hn => h (n + 1) (Nat.succ_lt_succ hn)))

theorem mkTup_spec {I : Type} (K : CP.Classical') (g : I → V.{0}) (d0 : V.{0}) : (k : Nat) → (v : Nat → V.{0}) →
    (h : ∀ n, n < k → ∃ i, Eq' (v n) (g i)) →
    ∀ n, n < k → Eq' (v n) (tvv g d0 k (mkTup K k (fun n i => Eq' (v n) (g i)) h) n)
  | 0, _, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | k + 1, v, h, 0, _ => K.ch_spec (fun i => Eq' (v 0) (g i)) (h 0 (Nat.zero_lt_succ k))
  | k + 1, v, h, n + 1, hn =>
    mkTup_spec K g d0 k (fun n => v (n + 1)) (fun n hn => h (n + 1) (Nat.succ_lt_succ hn)) n
      (Nat.lt_of_succ_lt_succ hn)

def nthF : List Fm → Nat → Fm
  | [], _ => .bot
  | a :: _, 0 => a
  | _ :: l, j + 1 => nthF l j

theorem nthF_of : {Ψ : List Fm} → {ψ : Fm} → ψ ∈ Ψ → ∃ j, nthF Ψ j = ψ
  | _ :: _, _, .head _ => ⟨0, rfl⟩
  | _ :: _, _, .tail _ m => match nthF_of m with | ⟨j, e⟩ => ⟨j + 1, e⟩

def vEmpty : V.{0} := .sup PEmpty (fun e => nomatch e)

def witP (ψ : Fm) (w : Nat → V.{0}) (y : V.{0}) : Prop := (∃ y', Sat RV ψ (ext w y')) → Sat RV ψ (ext w y)

theorem witP_ex (K : CP.Classical') (ψ : Fm) (w : Nat → V.{0}) : ∃ y, witP ψ w y :=
  (K.lem (∃ y', Sat RV ψ (ext w y'))).elim (fun ⟨y', h⟩ => ⟨y', fun _ => h⟩)
    (fun hn => ⟨vEmpty, fun h => (hn h).elim⟩)

section C

variable (K : CP.Classical') (K1 : Classical1) (Ψ : List Fm)

/-- the next stage -/
def next (β : V.{0}) : V.{0} :=
  .sup (Option ((j : Nat) × Tup (Vlev β).I (bound (nthF Ψ j))))
    (fun o => match o with
      | none => β
      | some ⟨j, t⟩ => sgl (K1.ch1 (witP (nthF Ψ j) (tvv (Vlev β).f β _ t)) (witP_ex K _ _)))

def stages (β0 : V.{0}) : Nat → V.{0}
  | 0 => β0
  | n + 1 => next K K1 Ψ (stages β0 n)

def top (β0 : V.{0}) : V.{0} := .sup Nat (fun n => stages K K1 Ψ β0 n)

variable (β0 : V.{0})

theorem stage_up (n : Nat) {x : V.{0}} (h : Subs x (Vlev (stages K K1 Ψ β0 n))) :
    Mem x (Vlev (stages K K1 Ψ β0 (n + 1))) := (mem_Vlev _ _ x).2 ⟨none, h⟩

theorem stage_sub (n : Nat) : Subs (Vlev (stages K K1 Ψ β0 n)) (Vlev (stages K K1 Ψ β0 (n + 1))) :=
  fun z h => stage_up K K1 Ψ β0 n (fun w hw => trans_Vlev _ z w hw h)

theorem stage_mono (n : Nat) : (m : Nat) → Subs (Vlev (stages K K1 Ψ β0 n)) (Vlev (stages K K1 Ψ β0 (n + m)))
  | 0 => fun _ h => h
  | m + 1 => fun z h => stage_sub K K1 Ψ β0 (n + m) z (stage_mono n m z h)

theorem to_top (n : Nat) : Subs (Vlev (stages K K1 Ψ β0 n)) (Vlev (top K K1 Ψ β0)) := child_sub Nat _ n

/-- finitely many members of V_α lie in a common stage -/
theorem common (v : Nat → V.{0}) (h : ∀ n, Mem (v n) (Vlev (top K K1 Ψ β0))) :
    (k : Nat) → ∃ M, ∀ n, n < k → Mem (v n) (Vlev (stages K K1 Ψ β0 M))
  | 0 => ⟨0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | k + 1 => match common v h k, (mem_Vlev _ _ (v k)).1 (h k) with
    | ⟨M, hM⟩, ⟨m, hm⟩ =>
      ⟨M + (m + 1), fun n hn => (Nat.lt_or_ge n k).elim
        (fun hlt => stage_mono K K1 Ψ β0 M (m + 1) _ (hM n hlt))
        (fun hge => by
          have e : n = k := Nat.le_antisymm (Nat.le_of_lt_succ hn) hge
          rw [e, Nat.add_comm M (m + 1)]
          exact stage_mono K K1 Ψ β0 (m + 1) M _ (stage_up K K1 Ψ β0 m hm))⟩

theorem ext_agree_lt {D : Type _} {k : Nat} {v w : Nat → D} (h : ∀ n, n < k → v n = w n) (d : D) :
    ∀ n, n < k → ext v d n = ext w d n :=
  fun n hn => ext_agreeU h d n (Nat.lt_succ_of_lt hn)

/-- the top stage has witnesses for every listed L0 formula -/
theorem top_wit {ψ : Fm} (hψ : ψ ∈ Ψ) (hl : L0 ψ) : HasW (fun x => Mem x (Vlev (top K K1 Ψ β0))) ψ := by
  intro v hv hd
  match nthF_of hψ with
  | ⟨j, e⟩ =>
    subst e
    match common K K1 Ψ β0 v hv (bound (nthF Ψ j)), hd with
    | ⟨M, hM⟩, ⟨d, hdv⟩ =>
      let β := stages K K1 Ψ β0 M
      let k := bound (nthF Ψ j)
      let t := mkTup K k (fun n i => Eq' (v n) ((Vlev β).f i)) hM
      let tv := tvv (Vlev β).f β k t
      have hspec := mkTup_spec K (Vlev β).f β k v hM
      let v' : Nat → V.{0} := fun n => match Nat.decLt n k with
        | isTrue _ => tv n
        | isFalse _ => v n
      have hEq : ∀ n, Eq' (v n) (v' n) := fun n => by
        show Eq' (v n) (match Nat.decLt n k with
          | isTrue _ => tv n
          | isFalse _ => v n)
        match Nat.decLt n k with
        | isTrue hn => exact hspec n hn
        | isFalse _ => exact eq_refl _
      have hAg : ∀ n, n < k → v' n = tv n := fun n hn => by
        show (match Nat.decLt n k with
          | isTrue _ => tv n
          | isFalse _ => v n) = tv n
        match Nat.decLt n k with
        | isTrue _ => rfl
        | isFalse h' => exact absurd hn h'
      have hfv := fv_bound (nthF Ψ j)
      have s1 : Sat RV (nthF Ψ j) (ext tv d) :=
        sat_agreeU RV _ k hfv (ext_agree_lt hAg d) (sat_eqV _ hl (ext_eq hEq d) hdv)
      let y := K1.ch1 (witP (nthF Ψ j) tv) (witP_ex K _ _)
      have hy : Sat RV (nthF Ψ j) (ext tv y) := K1.ch1_spec (witP (nthF Ψ j) tv) (witP_ex K _ _) ⟨d, s1⟩
      have s2 : Sat RV (nthF Ψ j) (ext v y) :=
        sat_eqV _ hl (ext_eq (fun n => eq_symm _ _ (hEq n)) y)
          (sat_agreeU RV _ k hfv (fun n hn => (ext_agree_lt hAg y n hn).symm) hy)
      have hyM : Mem y (Vlev (stages K K1 Ψ β0 (M + 1))) :=
        child_sub _ _ (some ⟨j, t⟩) y (mem_sgl_lev y)
      exact ⟨y, to_top K K1 Ψ β0 (M + 1) y hyM, s2⟩

end C

/-! ## the reflection theorem -/

def lapp : List Fm → List Fm → List Fm
  | [], k => k
  | a :: l, k => a :: lapp l k

theorem mem_lapp_l {x : Fm} : {l : List Fm} → (k : List Fm) → x ∈ l → x ∈ lapp l k
  | _ :: _, _, .head _ => .head _
  | _ :: _, k, .tail _ m => .tail _ (mem_lapp_l k m)

theorem mem_lapp_r {x : Fm} : (l : List Fm) → {k : List Fm} → x ∈ k → x ∈ lapp l k
  | [], _, m => m
  | _ :: l, _, m => .tail _ (mem_lapp_r l m)

/-- the quantifier bodies (and negated bodies) of a formula -/
def qb : Fm → List Fm
  | .atom _ _ => []
  | .bot => []
  | .conj a b => lapp (qb a) (qb b)
  | .disj a b => lapp (qb a) (qb b)
  | .imp a b => lapp (qb a) (qb b)
  | .all a => neg a :: qb a
  | .ex a => a :: qb a

def qbL : List Fm → List Fm
  | [] => []
  | φ :: l => lapp (qb φ) (qbL l)

theorem wit_of (C : V.{0} → Prop) : (φ : Fm) → (∀ ψ, ψ ∈ qb φ → HasW C ψ) → Wit C φ
  | .atom _ _, _ => trivial
  | .bot, _ => trivial
  | .conj a b, h => ⟨wit_of C a (fun ψ m => h ψ (mem_lapp_l _ m)), wit_of C b (fun ψ m => h ψ (mem_lapp_r _ m))⟩
  | .disj a b, h => ⟨wit_of C a (fun ψ m => h ψ (mem_lapp_l _ m)), wit_of C b (fun ψ m => h ψ (mem_lapp_r _ m))⟩
  | .imp a b, h => ⟨wit_of C a (fun ψ m => h ψ (mem_lapp_l _ m)), wit_of C b (fun ψ m => h ψ (mem_lapp_r _ m))⟩
  | .all a, h => ⟨wit_of C a (fun ψ m => h ψ (.tail _ m)), h _ (.head _)⟩
  | .ex a, h => ⟨wit_of C a (fun ψ m => h ψ (.tail _ m)), h _ (.head _)⟩

theorem qb_l0 : (φ : Fm) → L0 φ → ∀ ψ, ψ ∈ qb φ → L0 ψ
  | .atom _ _, _, _, m => nomatch m
  | .bot, _, _, m => nomatch m
  | .conj a b, h, ψ, m => lapp_cases (qb a) m (qb_l0 a h.1 ψ) (qb_l0 b h.2 ψ)
  | .disj a b, h, ψ, m => lapp_cases (qb a) m (qb_l0 a h.1 ψ) (qb_l0 b h.2 ψ)
  | .imp a b, h, ψ, m => lapp_cases (qb a) m (qb_l0 a h.1 ψ) (qb_l0 b h.2 ψ)
  | .all a, h, ψ, m => by
    cases m with
    | head => exact ⟨h, trivial⟩
    | tail _ m' => exact qb_l0 a h ψ m'
  | .ex a, h, ψ, m => by
    cases m with
    | head => exact h
    | tail _ m' => exact qb_l0 a h ψ m'
where
  lapp_cases {x : Fm} {P : Prop} : (l : List Fm) → {k : List Fm} → x ∈ lapp l k → (x ∈ l → P) → (x ∈ k → P) → P
    | [], _, m, _, g => g m
    | _ :: l, _, m, f, g => by
      cases m with
      | head => exact f (.head _)
      | tail _ m' => exact lapp_cases l m' (fun h => f (.tail _ h)) g

theorem mem_qbL {φ ψ : Fm} : {Φ : List Fm} → φ ∈ Φ → ψ ∈ qb φ → ψ ∈ qbL Φ
  | _ :: _, .head _, m => mem_lapp_l _ m
  | _ :: _, .tail _ m', m => mem_lapp_r _ (mem_qbL m' m)

/-- the Lévy–Montague reflection theorem for V.{0} -/
theorem reflection (K : CP.Classical') (K1 : Classical1) (Φ : List Fm) (hΦ : ∀ φ, φ ∈ Φ → L0 φ) (β0 : V.{0}) :
    ∃ α : V.{0}, Subs (Vlev β0) (Vlev α) ∧ ∀ φ, φ ∈ Φ → ∀ v : Nat → V.{0}, (∀ n, Mem (v n) (Vlev α)) →
      (SatC (fun x => Mem x (Vlev α)) φ v ↔ Sat RV φ v) :=
  ⟨top K K1 (qbL Φ) β0, to_top K K1 (qbL Φ) β0 0, fun φ hφ v hv =>
    tv K _ φ (wit_of _ φ (fun ψ m => top_wit K K1 (qbL Φ) β0 (mem_qbL hφ m) (qb_l0 φ (hΦ φ hφ) ψ m))) v hv⟩

end RF

end Found

#print axioms Found.RF.mkTup_spec
#print axioms Found.RF.common
#print axioms Found.RF.top_wit
#print axioms Found.RF.wit_of
#print axioms Found.RF.qb_l0
#print axioms Found.RF.reflection
#print axioms Found.RF.nthF_of
#print axioms Found.RF.witP_ex
#print axioms Found.RF.stage_up
#print axioms Found.RF.stage_sub
#print axioms Found.RF.stage_mono
#print axioms Found.RF.to_top
#print axioms Found.RF.ext_agree_lt
#print axioms Found.RF.mem_lapp_l
#print axioms Found.RF.mem_lapp_r
#print axioms Found.RF.mem_qbL
