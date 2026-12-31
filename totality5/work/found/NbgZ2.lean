/-
  T91, NBG over ZF, part 2. found/NbgZ2 — predicative formulas and their
  translation into the language of ZF:
  * PF: formulas in ∈ and M whose quantifiers range over sets; emb : PF → Fm
    with guarded quantifiers ∀x (M x → …), ∃x (M x ∧ …);
  * an environment assigns to each variable either a set variable of D or
    a definable class (an L0 formula with parameters taken from variables);
  * the translation tr env ψ is an L0 formula, and (truth lemma) it holds in
    D exactly when emb ψ holds in the class structure D' under any
    valuation agreeing with the environment up to coextension.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NbgZ1

namespace Found

namespace NBGc

open FO FOCT

inductive PF where
  | mem : Nat → Nat → PF
  | isM : Nat → PF
  | bot : PF
  | conj : PF → PF → PF
  | disj : PF → PF → PF
  | imp : PF → PF → PF
  | allS : PF → PF
  | exS : PF → PF

def Mv (n : Nat) : Fm := .atom 1 [n]

def emb : PF → Fm
  | .mem a b => .atom 0 [a, b]
  | .isM a => Mv a
  | .bot => .bot
  | .conj p q => .conj (emb p) (emb q)
  | .disj p q => .disj (emb p) (emb q)
  | .imp p q => .imp (emb p) (emb q)
  | .allS p => .all (.imp (Mv 0) (emb p))
  | .exS p => .ex (.conj (Mv 0) (emb p))

/-- what a variable stands for: a set variable, or a class with parameter variables -/
inductive Kd where
  | set : Nat → Kd
  | cls : {χ : Fm // L0 χ} → (Nat → Nat) → Kd

def shK : Kd → Kd
  | .set i => .set (i + 1)
  | .cls χ π => .cls χ (fun k => π k + 1)

def sg (m : Nat) (π : Nat → Nat) : Nat → Nat
  | 0 => m
  | k + 1 => π k

/-- "variable m lies in the extension of k" -/
def extF (m : Nat) : Kd → Fm
  | .set i => .atom 0 [m, i]
  | .cls χ π => ren (sg m π) χ.1

def iffF (a b : Fm) : Fm := .conj (.imp a b) (.imp b a)

/-- at depth one: "variable 0 is coextensive with k" -/
def coF (k : Kd) : Fm := .all (iffF (.atom 0 [0, 1]) (extF 0 (shK k)))

def trM (ka kb : Kd) : Fm := .ex (.conj (coF (shK ka)) (extF 0 (shK kb)))

def trS (k : Kd) : Fm := .ex (coF (shK k))

def cons0 (env : Nat → Kd) : Nat → Kd
  | 0 => .set 0
  | n + 1 => shK (env n)

def tr : (Nat → Kd) → PF → Fm
  | env, .mem a b => trM (env a) (env b)
  | env, .isM a => trS (env a)
  | _, .bot => .bot
  | env, .conj p q => .conj (tr env p) (tr env q)
  | env, .disj p q => .disj (tr env p) (tr env q)
  | env, .imp p q => .imp (tr env p) (tr env q)
  | env, .allS p => .all (tr (cons0 env) p)
  | env, .exS p => .ex (tr (cons0 env) p)

theorem l0_extF (m : Nat) : (k : Kd) → L0 (extF m k)
  | .set i => ⟨rfl, m, i, rfl⟩
  | .cls χ π => l0_ren (sg m π) χ.1 χ.2

theorem l0_coF (k : Kd) : L0 (coF k) :=
  ⟨⟨⟨rfl, 0, 1, rfl⟩, l0_extF 0 _⟩, ⟨l0_extF 0 _, ⟨rfl, 0, 1, rfl⟩⟩⟩

theorem l0_tr : (env : Nat → Kd) → (p : PF) → L0 (tr env p)
  | _, .mem _ _ => ⟨l0_coF _, l0_extF 0 _⟩
  | _, .isM _ => l0_coF _
  | _, .bot => trivial
  | env, .conj p q => ⟨l0_tr env p, l0_tr env q⟩
  | env, .disj p q => ⟨l0_tr env p, l0_tr env q⟩
  | env, .imp p q => ⟨l0_tr env p, l0_tr env q⟩
  | env, .allS p => l0_tr (cons0 env) p
  | env, .exS p => l0_tr (cons0 env) p

section D

variable {D : Type} (R : Nat → List D → Prop)

def val (q : Nat → D) : Kd → D' D
  | .set i => .inl (q i)
  | .cls χ π => .inr (χ, fun k => q (π k))

theorem val_sh (q : Nat → D) (d : D) : (k : Kd) → val (ext q d) (shK k) = val q k
  | .set _ => rfl
  | .cls _ _ => rfl

theorem extF_sat (q : Nat → D) (m : Nat) : (k : Kd) → (Sat R (extF m k) q ↔ ext' R (val q k) (q m))
  | .set _ => Iff.rfl
  | .cls χ π => (sat_ren R χ.1 (sg m π) q).trans (sat_ext R χ.1 (fun n => match n with
      | 0 => rfl
      | _ + 1 => rfl))

theorem extF_sh1 (q : Nat → D) (x : D) (k : Kd) :
    Sat R (extF 0 (shK k)) (ext q x) ↔ ext' R (val q k) x := by
  have h := extF_sat R (ext q x) 0 (shK k)
  rw [val_sh] at h
  exact h

theorem extF_sh2 (q : Nat → D) (x u : D) (k : Kd) :
    Sat R (extF 0 (shK (shK k))) (ext (ext q x) u) ↔ ext' R (val q k) u := by
  have h := extF_sat R (ext (ext q x) u) 0 (shK (shK k))
  rw [val_sh, val_sh] at h
  exact h

theorem coF_sat (q : Nat → D) (x : D) (k : Kd) :
    Sat R (coF (shK k)) (ext q x) ↔ Ceq' R (val q k) (.inl x) :=
  ⟨fun h u => ⟨fun e => (h u).2 ((extF_sh2 R q x u k).2 e), fun m => (extF_sh2 R q x u k).1 ((h u).1 m)⟩,
   fun h u => ⟨fun m => (extF_sh2 R q x u k).2 ((h u).2 m), fun e => (h u).1 ((extF_sh2 R q x u k).1 e)⟩⟩

theorem trM_sat (q : Nat → D) (ka kb : Kd) : Sat R (trM ka kb) q ↔ memb R (val q ka) (val q kb) :=
  ⟨fun ⟨x, h1, h2⟩ => ⟨x, (coF_sat R q x ka).1 h1, (extF_sh1 R q x kb).1 h2⟩,
   fun ⟨x, h1, h2⟩ => ⟨x, (coF_sat R q x ka).2 h1, (extF_sh1 R q x kb).2 h2⟩⟩

theorem trS_sat (q : Nat → D) (k : Kd) : Sat R (trS k) q ↔ IsM R (val q k) :=
  ⟨fun ⟨x, h⟩ => ⟨x, (coF_sat R q x k).1 h⟩, fun ⟨x, h⟩ => ⟨x, (coF_sat R q x k).2 h⟩⟩

/-- a valuation of D' agrees with an environment up to coextension -/
def Cons (env : Nat → Kd) (q : Nat → D) (w : Nat → D' D) : Prop := ∀ n, Ceq' R (w n) (val q (env n))

theorem cons_ext {env : Nat → Kd} {q : Nat → D} {w : Nat → D' D} (h : Cons R env q w) {X : D' D} {x : D}
    (hx : Ceq' R X (.inl x)) : Cons R (cons0 env) (ext q x) (ext w X)
  | 0 => hx
  | n + 1 => by
    show Ceq' R (w n) (val (ext q x) (shK (env n)))
    rw [val_sh]
    exact h n

/-- the truth lemma of the translation -/
theorem truth : (p : PF) → (env : Nat → Kd) → (q : Nat → D) → (w : Nat → D' D) → Cons R env q w →
    (Sat R (tr env p) q ↔ Sat (R' R) (emb p) w)
  | .mem a b, env, q, _, h => (trM_sat R q (env a) (env b)).trans
      ⟨memb_resp R (ceq'_symm R (h a)) (ceq'_symm R (h b)), memb_resp R (h a) (h b)⟩
  | .isM a, env, q, _, h => (trS_sat R q (env a)).trans
      ⟨isM_resp R (ceq'_symm R (h a)), isM_resp R (h a)⟩
  | .bot, _, _, _, _ => Iff.rfl
  | .conj p p', env, q, w, h => ⟨fun ⟨x, y⟩ => ⟨(truth p env q w h).1 x, (truth p' env q w h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(truth p env q w h).2 x, (truth p' env q w h).2 y⟩⟩
  | .disj p p', env, q, w, h => ⟨fun s => s.elim (fun x => Or.inl ((truth p env q w h).1 x))
        (fun y => Or.inr ((truth p' env q w h).1 y)),
      fun s => s.elim (fun x => Or.inl ((truth p env q w h).2 x)) (fun y => Or.inr ((truth p' env q w h).2 y))⟩
  | .imp p p', env, q, w, h => ⟨fun f x => (truth p' env q w h).1 (f ((truth p env q w h).2 x)),
      fun f x => (truth p' env q w h).2 (f ((truth p env q w h).1 x))⟩
  | .allS p, env, q, w, h =>
    ⟨fun f X hX => match hX with
      | ⟨x, hx⟩ => (truth p (cons0 env) (ext q x) (ext w X) (cons_ext R h hx)).1 (f x),
     fun f d => (truth p (cons0 env) (ext q d) (ext w (.inl d)) (cons_ext R h (ceq'_refl R _))).2
        (f (.inl d) (isM_inl R d))⟩
  | .exS p, env, q, w, h =>
    ⟨fun ⟨d, s⟩ => ⟨.inl d, isM_inl R d,
        (truth p (cons0 env) (ext q d) (ext w (.inl d)) (cons_ext R h (ceq'_refl R _))).1 s⟩,
     fun ⟨X, hX, s⟩ => match hX with
      | ⟨x, hx⟩ => ⟨x, (truth p (cons0 env) (ext q x) (ext w X) (cons_ext R h hx)).2 s⟩⟩

end D

end NBGc

end Found

#print axioms Found.NBGc.l0_tr
#print axioms Found.NBGc.val_sh
#print axioms Found.NBGc.extF_sat
#print axioms Found.NBGc.coF_sat
#print axioms Found.NBGc.trM_sat
#print axioms Found.NBGc.trS_sat
#print axioms Found.NBGc.cons_ext
#print axioms Found.NBGc.truth
#print axioms Found.NBGc.l0_extF
#print axioms Found.NBGc.l0_coF
#print axioms Found.NBGc.extF_sh1
#print axioms Found.NBGc.extF_sh2
