/-
  T91, NBG over ZF, part 4. found/NbgZ4 — the class axioms of replacement
  and foundation in the class structure D':
  * free variables below k (FV) and agreement: a formula only sees the
    values of its free variables; relativised L0 sentences true in D are
    true in D' under every valuation;
  * the Kuratowski pair p = ⟨a, b⟩ as an L0 formula;
  * ZF replacement scheme (for every L0 formula θ(w, z, parameters): a
    θ-functional relation on a set has a set image) and ZF foundation scheme
    (∈-minimal elements of every nonempty definable collection);
  * NBG class replacement (the image of a set under a functional class of
    pairs is a set) and class foundation hold in D' whenever the schemes
    hold in D.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NbgZ3

namespace Found

namespace NBGc

open FO FOCT

/-! ## free variables -/

def AllLt (k : Nat) : List Nat → Prop
  | [] => True
  | a :: l => a < k ∧ AllLt k l

/-- all free variables are below k -/
def FV : Nat → Fm → Prop
  | k, .atom _ l => AllLt k l
  | _, .bot => True
  | k, .conj a b => FV k a ∧ FV k b
  | k, .disj a b => FV k a ∧ FV k b
  | k, .imp a b => FV k a ∧ FV k b
  | k, .all a => FV (k + 1) a
  | k, .ex a => FV (k + 1) a

theorem mapD_agree {D : Type} {k : Nat} {v w : Nat → D} (h : ∀ n, n < k → v n = w n) :
    (l : List Nat) → AllLt k l → mapD v l = mapD w l
  | [], _ => rfl
  | a :: l, hl => by
    show v a :: mapD v l = w a :: mapD w l
    rw [h a hl.1, mapD_agree h l hl.2]

theorem ext_agree {D : Type} {k : Nat} {v w : Nat → D} (h : ∀ n, n < k → v n = w n) (d : D) :
    ∀ n, n < k + 1 → ext v d n = ext w d n
  | 0, _ => rfl
  | n + 1, hn => h n (Nat.lt_of_succ_lt_succ hn)

theorem sat_agree {D : Type} (R : Nat → List D → Prop) : (φ : Fm) → (k : Nat) → FV k φ →
    {v w : Nat → D} → (∀ n, n < k → v n = w n) → (Sat R φ v ↔ Sat R φ w)
  | .atom r l, _, hf, _, _, h => by
    show R r (mapD _ l) ↔ R r (mapD _ l)
    rw [mapD_agree h l hf]
  | .bot, _, _, _, _, _ => Iff.rfl
  | .conj a b, k, hf, _, _, h => ⟨fun ⟨x, y⟩ => ⟨(sat_agree R a k hf.1 h).1 x, (sat_agree R b k hf.2 h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(sat_agree R a k hf.1 h).2 x, (sat_agree R b k hf.2 h).2 y⟩⟩
  | .disj a b, k, hf, _, _, h => ⟨fun s => s.elim (fun x => Or.inl ((sat_agree R a k hf.1 h).1 x))
        (fun y => Or.inr ((sat_agree R b k hf.2 h).1 y)),
      fun s => s.elim (fun x => Or.inl ((sat_agree R a k hf.1 h).2 x))
        (fun y => Or.inr ((sat_agree R b k hf.2 h).2 y))⟩
  | .imp a b, k, hf, _, _, h => ⟨fun f x => (sat_agree R b k hf.2 h).1 (f ((sat_agree R a k hf.1 h).2 x)),
      fun f x => (sat_agree R b k hf.2 h).2 (f ((sat_agree R a k hf.1 h).1 x))⟩
  | .all a, k, hf, _, _, h => ⟨fun f d => (sat_agree R a (k + 1) hf (ext_agree h d)).1 (f d),
      fun f d => (sat_agree R a (k + 1) hf (ext_agree h d)).2 (f d)⟩
  | .ex a, k, hf, _, _, h => ⟨fun ⟨d, x⟩ => ⟨d, (sat_agree R a (k + 1) hf (ext_agree h d)).1 x⟩,
      fun ⟨d, x⟩ => ⟨d, (sat_agree R a (k + 1) hf (ext_agree h d)).2 x⟩⟩

theorem fv_pfA (k : Nat) : (l : List Nat) → AllLt k l → FV k (emb (pfA l))
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], h => h
  | _ :: _ :: _ :: _, _ => trivial

theorem fv_rel : (φ : Fm) → (k : Nat) → FV k φ → FV k (relE φ)
  | .atom _ l, k, h => fv_pfA k l h
  | .bot, _, _ => trivial
  | .conj a b, k, h => ⟨fv_rel a k h.1, fv_rel b k h.2⟩
  | .disj a b, k, h => ⟨fv_rel a k h.1, fv_rel b k h.2⟩
  | .imp a b, k, h => ⟨fv_rel a k h.1, fv_rel b k h.2⟩
  | .all a, k, h => ⟨⟨Nat.zero_lt_succ k, trivial⟩, fv_rel a (k + 1) h⟩
  | .ex a, k, h => ⟨⟨Nat.zero_lt_succ k, trivial⟩, fv_rel a (k + 1) h⟩

/-! ## formulas: pairs, replacement, foundation -/

theorem l0_m (a b : Nat) : L0 (m a b) := ⟨rfl, a, b, rfl⟩

theorem l0_iff {a b : Fm} (ha : L0 a) (hb : L0 b) : L0 (iffF a b) := ⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩

/-- "i ≈ j": coextension at the current depth -/
def EqF (i j : Nat) : Fm := .all (iffF (m 0 (i + 1)) (m 0 (j + 1)))

theorem l0_eqF (i j : Nat) : L0 (EqF i j) := l0_iff (l0_m _ _) (l0_m _ _)

/-- the Kuratowski pair: variable 0 = {{1}, {1, 2}} -/
def OPz : Fm := .all (iffF (m 0 1) (.disj (.all (iffF (m 0 1) (EqF 0 3)))
  (.all (iffF (m 0 1) (.disj (EqF 0 3) (EqF 0 4))))))

theorem l0_OPz : L0 OPz :=
  l0_iff (l0_m _ _) ⟨l0_iff (l0_m _ _) (l0_eqF _ _), l0_iff (l0_m _ _) ⟨l0_eqF _ _, l0_eqF _ _⟩⟩

def opσ (a b c : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => a

def tri {α : Type} (p a b : α) : Nat → α
  | 0 => p
  | 1 => a
  | 2 => b
  | _ + 3 => p

def r3 (a b : Nat) : Nat → Nat
  | 0 => a
  | 1 => b
  | k + 2 => k + 4

def σ3 : Nat → Nat
  | 0 => 0
  | k + 1 => k + 3

/-- ZF replacement for θ(w, z, parameters):
  ∀x (∀w (w∈x → ∀z ∀z' (θ(w,z) ∧ θ(w,z') → z ≈ z')) → ∃y ∀z (z∈y ↔ ∃w (w∈x ∧ θ(w,z)))) -/
def replZ (θ : Fm) : Fm :=
  .all (.imp (.all (.imp (m 0 1) (.all (.all (.imp (.conj (ren (r3 2 1) θ) (ren (r3 2 0) θ))
      (.all (iffF (m 0 2) (m 0 1))))))))
    (.ex (.all (iffF (m 0 1) (.ex (.conj (m 0 3) (ren (r3 0 1) θ)))))))

/-- ZF foundation for θ(x, parameters): ∃x θ(x) → ∃x (θ(x) ∧ ∀y (y∈x → ¬θ(y))) -/
def foundZ (θ : Fm) : Fm :=
  .imp (.ex θ) (.ex (.conj θ (.all (.imp (m 0 1) (.imp (ren (up Nat.succ) θ) .bot)))))

/-- "⟨w, z⟩ ∈ f" in the class language -/
def PIN (w z f : Nat) : Fm := .ex (.conj (Mv 0) (.conj (ren (opσ 0 (w + 1) (z + 1)) (relE OPz)) (m 0 (f + 1))))

/-- F is a function on sets -/
def FunN : Fm := .all (.imp (Mv 0) (.all (.imp (Mv 0) (.all (.imp (Mv 0) (.imp (.conj (PIN 2 1 3) (PIN 2 0 3))
  (.all (.imp (Mv 0) (iffF (m 0 2) (m 0 1))))))))))

/-- the image of every set under F is a set -/
def ImgN : Fm := .all (.imp (Mv 0) (.ex (.conj (Mv 0) (.all (.imp (Mv 0) (iffF (m 0 1)
  (.ex (.conj (Mv 0) (.conj (m 0 3) (PIN 0 1 4))))))))))

/-- NBG class replacement -/
def creplAx : Fm := .all (.imp FunN ImgN)

/-- NBG class foundation: ∀X (∃x (M x ∧ x∈X) → ∃x (M x ∧ x∈X ∧ ∀y (M y → y∈x → ¬ y∈X))) -/
def cfoundAx : Fm := .all (.imp (.ex (.conj (Mv 0) (m 0 1)))
  (.ex (.conj (Mv 0) (.conj (m 0 1) (.all (.imp (Mv 0) (.imp (m 0 1) (.imp (m 0 2) .bot))))))))

/-- the formula θ_χ(w, z) = ∃p (p = ⟨w, z⟩ ∧ χ(p)) -/
def thR (χ : Fm) : Fm := .ex (.conj (ren (opσ 0 1 2) OPz) (ren σ3 χ))

theorem l0_thR {χ : Fm} (h : L0 χ) : L0 (thR χ) := ⟨l0_ren _ OPz l0_OPz, l0_ren σ3 χ h⟩

section D

variable {D : Type} (R : Nat → List D → Prop)

/-- a relativised L0 sentence true in D is true in D' -/
theorem base_D' (hE : ExtD R) (d0 : D) {β : Fm} (hl : L0 β) (hf : FV 0 β) (hβ : ∀ v, Sat R β v)
    (w : Nat → D' D) : Sat (R' R) (relE β) w :=
  (sat_agree (R' R) (relE β) 0 (fv_rel β 0 hf) (v := w) (w := fun _ => .inl d0)
    (fun n hn => absurd hn (Nat.not_lt_zero n))).2
    ((rel_sat R hE β hl (fun _ => .inl d0) (fun _ => d0) (fun _ => ceq'_refl R _)).2 (hβ _))

/-- every element of D' is a definable class -/
theorem clsOf : (F : D' D) → ∃ χ : Fm, L0 χ ∧ ∃ pF : Nat → D, ∀ u, ext' R F u ↔ Sat R χ (ext pF u)
  | .inl f => ⟨m 0 1, l0_m 0 1, fun _ => f, fun _ => Iff.rfl⟩
  | .inr c => ⟨c.1.1, c.1.2, c.2, fun _ => Iff.rfl⟩

def OPd (P W Z : D' D) : Prop := Sat (R' R) (relE OPz) (tri P W Z)

def OPs (p a b : D) : Prop := Sat R OPz (tri p a b)

theorem op_sets (hE : ExtD R) {P W Z : D' D} {p a b : D} (hP : Ceq' R P (.inl p)) (hW : Ceq' R W (.inl a))
    (hZ : Ceq' R Z (.inl b)) : OPd R P W Z ↔ OPs R p a b :=
  rel_sat R hE OPz l0_OPz (tri P W Z) (tri p a b) (fun n => match n with
    | 0 => hP
    | 1 => hW
    | 2 => hZ
    | _ + 3 => hP)

theorem PIN_sat (v : Nat → D' D) (w z f : Nat) :
    Sat (R' R) (PIN w z f) v ↔ ∃ P, IsM R P ∧ OPd R P (v w) (v z) ∧ memb R P (v f) :=
  have e : ∀ P, Sat (R' R) (ren (opσ 0 (w + 1) (z + 1)) (relE OPz)) (ext v P) ↔ OPd R P (v w) (v z) := fun _ =>
    (sat_ren (R' R) (relE OPz) _ _).trans (sat_ext (R' R) (relE OPz) (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl))
  ⟨fun ⟨P, h1, h2, h3⟩ => ⟨P, h1, (e P).1 h2, h3⟩, fun ⟨P, h1, h2, h3⟩ => ⟨P, h1, (e P).2 h2, h3⟩⟩

/-- for sets, pair membership in a class is the formula θ_χ -/
theorem pi_sets (hE : ExtD R) {F : D' D} {χ : Fm} {pF : Nat → D} (hF : ∀ u, ext' R F u ↔ Sat R χ (ext pF u))
    {W Z : D' D} {a b : D} (hW : Ceq' R W (.inl a)) (hZ : Ceq' R Z (.inl b)) :
    (∃ P, IsM R P ∧ OPd R P W Z ∧ memb R P F) ↔ ∃ p, OPs R p a b ∧ Sat R χ (ext pF p) :=
  ⟨fun ⟨_, hP, ho, hm⟩ => match hP with
    | ⟨p, hp⟩ => ⟨p, (op_sets R hE hp hW hZ).1 ho,
        (hF p).1 ((memb_inl_l R hE p F).1 (memb_resp R hp (ceq'_refl R F) hm))⟩,
   fun ⟨p, ho, hs⟩ => ⟨.inl p, isM_inl R p, (op_sets R hE (ceq'_refl R _) hW hZ).2 ho,
     (memb_inl_l R hE p F).2 ((hF p).2 hs)⟩⟩

theorem thR_sat (χ : Fm) (pF : Nat → D) (w z : D) :
    Sat R (thR χ) (ext (ext pF z) w) ↔ ∃ p, OPs R p w z ∧ Sat R χ (ext pF p) :=
  have e1 : ∀ p, Sat R (ren (opσ 0 1 2) OPz) (ext (ext (ext pF z) w) p) ↔ OPs R p w z := fun _ =>
    (sat_ren R OPz _ _).trans (sat_ext R OPz (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl))
  have e2 : ∀ p, Sat R (ren σ3 χ) (ext (ext (ext pF z) w) p) ↔ Sat R χ (ext pF p) := fun _ =>
    (sat_ren R χ _ _).trans (sat_ext R χ (fun n => match n with
      | 0 => rfl
      | _ + 1 => rfl))
  ⟨fun ⟨p, h1, h2⟩ => ⟨p, (e1 p).1 h1, (e2 p).1 h2⟩, fun ⟨p, h1, h2⟩ => ⟨p, (e1 p).2 h1, (e2 p).2 h2⟩⟩

/-- what the replacement scheme says in D -/
theorem replZ_use (θ : Fm) (pF : Nat → D) (h : Sat R (replZ θ) pF) (x : D)
    (pre : ∀ w, mem R w x → ∀ z z', Sat R θ (ext (ext pF z) w) → Sat R θ (ext (ext pF z') w) → Ceq R z z') :
    ∃ y, ∀ z, mem R z y ↔ ∃ w, mem R w x ∧ Sat R θ (ext (ext pF z) w) :=
  have eA : ∀ w z z', Sat R (ren (r3 2 1) θ) (ext (ext (ext (ext pF x) w) z) z') ↔ Sat R θ (ext (ext pF z) w) :=
    fun _ _ _ => (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  have eB : ∀ w z z', Sat R (ren (r3 2 0) θ) (ext (ext (ext (ext pF x) w) z) z') ↔ Sat R θ (ext (ext pF z') w) :=
    fun _ _ _ => (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  have eC : ∀ y z w, Sat R (ren (r3 0 1) θ) (ext (ext (ext (ext pF x) y) z) w) ↔ Sat R θ (ext (ext pF z) w) :=
    fun _ _ _ => (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl))
  match h x (fun w hw z z' hc u =>
      have c := pre w hw z z' ((eA w z z').1 hc.1) ((eB w z z').1 hc.2) u
      ⟨c.1, c.2⟩) with
  | ⟨y, hy⟩ => ⟨y, fun z =>
    ⟨fun hz => match (hy z).1 hz with
      | ⟨w, h1, h2⟩ => ⟨w, h1, (eC y z w).1 h2⟩,
     fun ⟨w, h1, h2⟩ => (hy z).2 ⟨w, h1, (eC y z w).2 h2⟩⟩⟩

/-- class replacement holds in D' -/
theorem creplAx_D' (hE : ExtD R) (hRepl : ∀ χ, L0 χ → ∀ v, Sat R (replZ (thR χ)) v) (w : Nat → D' D) :
    Sat (R' R) creplAx w := fun F hFun _ hX =>
  match clsOf R F, hX with
  | ⟨χ, hχ, pF, hF⟩, ⟨x, hx⟩ =>
    have pre : ∀ a, mem R a x → ∀ z z', Sat R (thR χ) (ext (ext pF z) a) → Sat R (thR χ) (ext (ext pF z') a) →
        Ceq R z z' := fun a _ z z' h1 h2 u =>
      have p1 := (pi_sets R hE hF (ceq'_refl R (.inl a)) (ceq'_refl R (.inl z))).2 ((thR_sat R χ pF a z).1 h1)
      have p2 := (pi_sets R hE hF (ceq'_refl R (.inl a)) (ceq'_refl R (.inl z'))).2 ((thR_sat R χ pF a z').1 h2)
      have c := hFun (.inl a) (isM_inl R a) (.inl z) (isM_inl R z) (.inl z') (isM_inl R z')
        ⟨(PIN_sat R _ 2 1 3).2 p1, (PIN_sat R _ 2 0 3).2 p2⟩ (.inl u) (isM_inl R u)
      ⟨fun e => (memb_inl R hE u z').1 (c.1 ((memb_inl R hE u z).2 e)),
       fun e => (memb_inl R hE u z).1 (c.2 ((memb_inl R hE u z').2 e))⟩
    match replZ_use R (thR χ) pF (hRepl χ hχ pF) x pre with
    | ⟨y, hy⟩ => ⟨.inl y, isM_inl R y, fun _ hZ => match hZ with
      | ⟨z, hz⟩ =>
        ⟨fun hm => match (hy z).1 ((memb_inl R hE z y).1 (memb_resp R hz (ceq'_refl R _) hm)) with
          | ⟨a, ha, ht⟩ => ⟨.inl a, isM_inl R a,
              memb_resp R (ceq'_refl R _) (ceq'_symm R hx) ((memb_inl R hE a x).2 ha),
              (PIN_sat R _ 0 1 4).2 ((pi_sets R hE hF (ceq'_refl R _) hz).2 ((thR_sat R χ pF a z).1 ht))⟩,
         fun ⟨_, hW, hWX, hpi⟩ => match hW with
          | ⟨a, ha⟩ =>
            have ax := (memb_inl R hE a x).1 (memb_resp R ha hx hWX)
            have ht := (thR_sat R χ pF a z).2 ((pi_sets R hE hF ha hz).1 ((PIN_sat R _ 0 1 4).1 hpi))
            memb_resp R (ceq'_symm R hz) (ceq'_refl R _) ((memb_inl R hE z y).2 ((hy z).2 ⟨a, ax, ht⟩))⟩⟩

/-- what the foundation scheme says in D -/
theorem foundZ_use (θ : Fm) (pF : Nat → D) (h : Sat R (foundZ θ) pF) (hx : ∃ x, Sat R θ (ext pF x)) :
    ∃ x, Sat R θ (ext pF x) ∧ ∀ y, mem R y x → ¬ Sat R θ (ext pF y) :=
  have e : ∀ x y, Sat R (ren (up Nat.succ) θ) (ext (ext pF x) y) ↔ Sat R θ (ext pF y) := fun _ _ =>
    (sat_ren R θ _ _).trans (sat_ext R θ (fun n => match n with
      | 0 => rfl
      | _ + 1 => rfl))
  match h hx with
  | ⟨x, h1, h2⟩ => ⟨x, h1, fun y hy ht => h2 y hy ((e x y).2 ht)⟩

/-- class foundation holds in D' -/
theorem cfoundAx_D' (hE : ExtD R) (hF : ∀ χ, L0 χ → ∀ v, Sat R (foundZ χ) v) (w : Nat → D' D) :
    Sat (R' R) cfoundAx w := fun X hne =>
  match clsOf R X, hne with
  | ⟨χ, hχ, pF, hX⟩, ⟨_, hM, hm⟩ => match hM with
    | ⟨x, hx⟩ =>
      match foundZ_use R χ pF (hF χ hχ pF)
          ⟨x, (hX x).1 ((memb_inl_l R hE x X).1 (memb_resp R hx (ceq'_refl R X) hm))⟩ with
      | ⟨x0, h0, hmin⟩ => ⟨.inl x0, isM_inl R x0, (memb_inl_l R hE x0 X).2 ((hX x0).2 h0),
          fun _ hY hYx hYX => match hY with
          | ⟨y, hy⟩ => hmin y ((memb_inl R hE y x0).1 (memb_resp R hy (ceq'_refl R _) hYx))
              ((hX y).1 ((memb_inl_l R hE y X).1 (memb_resp R hy (ceq'_refl R X) hYX)))⟩

end D

end NBGc

end Found

#print axioms Found.NBGc.sat_agree
#print axioms Found.NBGc.fv_rel
#print axioms Found.NBGc.l0_OPz
#print axioms Found.NBGc.l0_thR
#print axioms Found.NBGc.base_D'
#print axioms Found.NBGc.clsOf
#print axioms Found.NBGc.op_sets
#print axioms Found.NBGc.PIN_sat
#print axioms Found.NBGc.pi_sets
#print axioms Found.NBGc.thR_sat
#print axioms Found.NBGc.replZ_use
#print axioms Found.NBGc.creplAx_D'
#print axioms Found.NBGc.foundZ_use
#print axioms Found.NBGc.cfoundAx_D'
#print axioms Found.NBGc.mapD_agree
#print axioms Found.NBGc.ext_agree
#print axioms Found.NBGc.fv_pfA
#print axioms Found.NBGc.l0_m
#print axioms Found.NBGc.l0_iff
#print axioms Found.NBGc.l0_eqF
