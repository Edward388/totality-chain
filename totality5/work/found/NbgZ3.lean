/-
  T91, NBG over ZF, part 3. found/NbgZ3 — in the class structure D' over a
  model D of Leibniz extensionality:
  * every valuation of D' is matched by an environment and a valuation of D
    (sets as set variables, classes as their formulas with parameters coded
    by the pairing ⟨a,b⟩ = 2^a(2b+1) of found/EffectiveK1);
  * predicative class comprehension: for every predicative ψ and all
    parameters there is a class Y whose members are exactly the sets
    satisfying ψ;
  * the relativisation of an L0 formula (quantifiers over sets) holds in D'
    on sets exactly when the formula holds in D;
  * class extensionality and "the sets are the members" hold in D'.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NbgZ2
import found.EffectiveK1

namespace Found

namespace NBGc

open FO FOCT

/-! ## formulas -/

def m (a b : Nat) : Fm := .atom 0 [a, b]

def topF : Fm := .imp .bot .bot

theorem l0_top : L0 topF := ⟨trivial, trivial⟩

/-- Leibniz extensionality: ∀x ∀y (∀u (u∈x ↔ u∈y) → ∀z (x∈z → y∈z)) -/
def extAx : Fm := .all (.all (.imp (.all (iffF (m 0 2) (m 0 1))) (.all (.imp (m 2 0) (m 1 0)))))

/-- the sets are exactly the members: ∀X (M X ↔ ∃Y X∈Y) -/
def setAx : Fm := .all (iffF (Mv 0) (.ex (m 1 0)))

def σc : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- predicative comprehension: ∃Y ∀x (M x → (x∈Y ↔ ψ)), parameters free -/
def compAx (p : PF) : Fm := .ex (.all (.imp (Mv 0) (iffF (m 0 1) (ren σc (emb p)))))

def pfA : List Nat → PF
  | [] => .bot
  | [_] => .bot
  | [a, b] => .mem a b
  | _ :: _ :: _ :: _ => .bot

/-- L0 formulas as predicative formulas (quantifiers over sets) -/
def pf : Fm → PF
  | .atom _ l => pfA l
  | .bot => .bot
  | .conj a b => .conj (pf a) (pf b)
  | .disj a b => .disj (pf a) (pf b)
  | .imp a b => .imp (pf a) (pf b)
  | .all a => .allS (pf a)
  | .ex a => .exS (pf a)

/-- relativisation to the sets -/
def relE (φ : Fm) : Fm := emb (pf φ)

section D

variable {D : Type} (R : Nat → List D → Prop)

/-! ## environments for valuations of D' -/

def sv (d0 : D) : D' D → D
  | .inl x => x
  | .inr _ => d0

def pv (d0 : D) : D' D → Nat → D
  | .inl _ => fun _ => d0
  | .inr c => c.2

def q0 (d0 : D) (w : Nat → D' D) (k : Nat) : D :=
  match K1.unpS k with
  | (0, n) => sv d0 (w n)
  | (a + 1, j) => pv d0 (w a) j

def kd (n : Nat) : D' D → Kd
  | .inl _ => .set (K1.pr 0 n)
  | .inr c => .cls c.1 (fun j => K1.pr (n + 1) j)

def env0 (w : Nat → D' D) (n : Nat) : Kd := kd n (w n)

theorem q0_set (d0 : D) (w : Nat → D' D) (n : Nat) : q0 d0 w (K1.pr 0 n) = sv d0 (w n) := by
  unfold q0
  rw [K1.unpS_pr]

theorem q0_par (d0 : D) (w : Nat → D' D) (n j : Nat) : q0 d0 w (K1.pr (n + 1) j) = pv d0 (w n) j := by
  unfold q0
  rw [K1.unpS_pr]

theorem cons_key (q : Nat → D) (d0 : D) (n : Nat) : (A : D' D) → q (K1.pr 0 n) = sv d0 A →
    (∀ j, q (K1.pr (n + 1) j) = pv d0 A j) → Ceq' R A (val q (kd n A))
  | .inl x, h1, _ => by
    show Ceq' R (.inl x) (.inl (q (K1.pr 0 n)))
    rw [h1]
    exact ceq'_refl R _
  | .inr c, _, h2 => fun u => sat_ext R c.1.1 (ext_ext (fun j => (h2 j).symm) u)

theorem cons_env0 (d0 : D) (w : Nat → D' D) : Cons R (env0 w) (q0 d0 w) w := fun n =>
  cons_key R (q0 d0 w) d0 n (w n) (q0_set d0 w n) (fun j => q0_par d0 w n j)

/-! ## comprehension -/

theorem comp (d0 : D) (p : PF) (w : Nat → D' D) :
    ∃ Y : D' D, ∀ X, IsM R X → (memb R X Y ↔ Sat (R' R) (emb p) (ext w X)) :=
  ⟨.inr (⟨tr (cons0 (env0 w)) p, l0_tr _ p⟩, q0 d0 w), fun X hX => match hX with
    | ⟨x0, hx0⟩ =>
      ⟨fun ⟨x, hx, hs⟩ => (truth R p _ (ext (q0 d0 w) x) (ext w X) (cons_ext R (cons_env0 R d0 w) hx)).1 hs,
       fun h => ⟨x0, hx0, (truth R p _ _ _ (cons_ext R (cons_env0 R d0 w) hx0)).2 h⟩⟩⟩

theorem compAx_sat (d0 : D) (p : PF) (w : Nat → D' D) : Sat (R' R) (compAx p) w :=
  match comp R d0 p w with
  | ⟨Y, hY⟩ => ⟨Y, fun X hX =>
    have e : Sat (R' R) (ren σc (emb p)) (ext (ext w Y) X) ↔ Sat (R' R) (emb p) (ext w X) :=
      (sat_ren (R' R) (emb p) σc _).trans (sat_ext (R' R) (emb p) (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    ⟨fun h => e.2 ((hY X hX).1 h), fun h => (hY X hX).2 (e.1 h)⟩⟩

/-! ## relativisation -/

theorem ceq_inl_ext {w : Nat → D' D} {v : Nat → D} (h : ∀ n, Ceq' R (w n) (.inl (v n))) {X : D' D} {x : D}
    (hx : Ceq' R X (.inl x)) : ∀ n, Ceq' R (ext w X n) (.inl (ext v x n))
  | 0 => hx
  | n + 1 => h n

/-- the relativisation of an L0 formula holds on sets iff the formula holds in D -/
theorem rel_sat (hE : ExtD R) : (φ : Fm) → L0 φ → (w : Nat → D' D) → (v : Nat → D) →
    (∀ n, Ceq' R (w n) (.inl (v n))) → (Sat (R' R) (relE φ) w ↔ Sat R φ v)
  | .atom _ _, hl, w, v, h => match hl with
    | ⟨e0, a, b, e⟩ => by
      subst e0; subst e
      exact ⟨fun s => (memb_inl R hE (v a) (v b)).1 (memb_resp R (h a) (h b) s),
        fun s => memb_resp R (ceq'_symm R (h a)) (ceq'_symm R (h b)) ((memb_inl R hE (v a) (v b)).2 s)⟩
  | .bot, _, _, _, _ => Iff.rfl
  | .conj a b, hl, w, v, h => ⟨fun ⟨x, y⟩ => ⟨(rel_sat hE a hl.1 w v h).1 x, (rel_sat hE b hl.2 w v h).1 y⟩,
      fun ⟨x, y⟩ => ⟨(rel_sat hE a hl.1 w v h).2 x, (rel_sat hE b hl.2 w v h).2 y⟩⟩
  | .disj a b, hl, w, v, h => ⟨fun s => s.elim (fun x => Or.inl ((rel_sat hE a hl.1 w v h).1 x))
        (fun y => Or.inr ((rel_sat hE b hl.2 w v h).1 y)),
      fun s => s.elim (fun x => Or.inl ((rel_sat hE a hl.1 w v h).2 x))
        (fun y => Or.inr ((rel_sat hE b hl.2 w v h).2 y))⟩
  | .imp a b, hl, w, v, h => ⟨fun f x => (rel_sat hE b hl.2 w v h).1 (f ((rel_sat hE a hl.1 w v h).2 x)),
      fun f x => (rel_sat hE b hl.2 w v h).2 (f ((rel_sat hE a hl.1 w v h).1 x))⟩
  | .all a, hl, w, v, h =>
    ⟨fun f d => (rel_sat hE a hl (ext w (.inl d)) (ext v d) (ceq_inl_ext R h (ceq'_refl R _))).1
        (f (.inl d) (isM_inl R d)),
     fun f X hX => match hX with
      | ⟨x, hx⟩ => (rel_sat hE a hl (ext w X) (ext v x) (ceq_inl_ext R h hx)).2 (f x)⟩
  | .ex a, hl, w, v, h =>
    ⟨fun ⟨X, hX, s⟩ => match hX with
      | ⟨x, hx⟩ => ⟨x, (rel_sat hE a hl (ext w X) (ext v x) (ceq_inl_ext R h hx)).1 s⟩,
     fun ⟨d, s⟩ => ⟨.inl d, isM_inl R d,
        (rel_sat hE a hl (ext w (.inl d)) (ext v d) (ceq_inl_ext R h (ceq'_refl R _))).2 s⟩⟩

/-! ## extensionality and sets -/

/-- in D, the extensionality axiom is Leibniz extensionality -/
theorem extAx_D {v : Nat → D} (h : Sat R extAx v) : ExtD R :=
  fun x y z hc hm => h x y (fun u => ⟨(hc u).1, (hc u).2⟩) z hm

theorem ceq'_of (hE : ExtD R) {X Y : D' D} (h : ∀ U, memb R U X ↔ memb R U Y) : Ceq' R X Y := fun u =>
  ⟨fun e => (memb_inl_l R hE u Y).1 ((h _).1 ((memb_inl_l R hE u X).2 e)),
   fun e => (memb_inl_l R hE u X).1 ((h _).2 ((memb_inl_l R hE u Y).2 e))⟩

/-- class extensionality in D' -/
theorem extAx_D' (hE : ExtD R) (w : Nat → D' D) : Sat (R' R) extAx w :=
  fun _ _ h Z hm => memb_resp R (ceq'_of R hE (fun U => ⟨(h U).1, (h U).2⟩)) (ceq'_refl R Z) hm

/-- the universal class -/
def univ (d0 : D) : D' D := .inr (⟨topF, l0_top⟩, fun _ => d0)

theorem setAx_D' (d0 : D) (w : Nat → D' D) : Sat (R' R) setAx w := fun _ =>
  ⟨fun hX => match hX with
    | ⟨x, hx⟩ => ⟨univ d0, x, hx, fun f => f⟩,
   fun ⟨_, hm⟩ => memb_isM R hm⟩

end D

end NBGc

end Found

#print axioms Found.NBGc.q0_set
#print axioms Found.NBGc.q0_par
#print axioms Found.NBGc.cons_key
#print axioms Found.NBGc.cons_env0
#print axioms Found.NBGc.comp
#print axioms Found.NBGc.compAx_sat
#print axioms Found.NBGc.rel_sat
#print axioms Found.NBGc.extAx_D
#print axioms Found.NBGc.ceq'_of
#print axioms Found.NBGc.extAx_D'
#print axioms Found.NBGc.setAx_D'
#print axioms Found.NBGc.l0_top
#print axioms Found.NBGc.ceq_inl_ext
