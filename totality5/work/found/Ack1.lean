/-
  T167, Ackermann set theory, part 1. found/Ack1 — the theory A* and the
  class structures over a level of the meta universe:
  * A* in the language ∈ (symbol 0) and M (symbol 1, "is a set"): class
    extensionality, heredity (members and subclasses of sets are sets),
    class comprehension for every formula, Ackermann's schema (for an
    M-free formula ψ with set parameters: if every x with ψ is a set, the
    collection of these x is a set), class foundation;
  * the structure on Aczel's V.{0}: classes are all trees, membership is
    Mem, sets are the members of a level V_α;
  * invariance of truth under bisimilarity; relativisation of L0 formulas
    to the sets; class extensionality, heredity, comprehension and
    foundation hold in every such structure.

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: impredicative Prop (separation by arbitrary formulas).
-/
import found.Refl3

namespace Found

namespace AK

open WF FO FOCT NBGc RF

/-! ## the theory -/

/-- members of sets are sets: ∀x∀y (M y → x ∈ y → M x) -/
def her1 : Fm := .all (.all (.imp (Mv 0) (.imp (m 1 0) (Mv 1))))

/-- subclasses of sets are sets: ∀x∀y (M y → ∀z (z ∈ x → z ∈ y) → M x) -/
def her2 : Fm := .all (.all (.imp (Mv 0) (.imp (.all (.imp (m 0 2) (m 0 1))) (Mv 1))))

/-- class comprehension: ∃Y ∀x (x ∈ Y ↔ M x ∧ ψ) -/
def compA (ψ : Fm) : Fm := .ex (.all (iffF (m 0 1) (.conj (Mv 0) (ren σc ψ))))

/-- the free variables 0, …, k−1 are sets -/
def guardImp : Nat → Fm → Fm
  | 0, φ => φ
  | k + 1, φ => guardImp k (.imp (Mv k) φ)

/-- Ackermann's schema for ψ(x, p₀ … p_{k−1}) without M:
  (all pᵢ sets) → ∀x (ψ → M x) → ∃y (M y ∧ ∀x (x ∈ y ↔ ψ)) -/
def ackAx (ψ : Fm) (k : Nat) : Fm :=
  guardImp k (.imp (.all (.imp ψ (Mv 0))) (.ex (.conj (Mv 0) (.all (iffF (m 0 1) (ren σc ψ))))))

inductive Ack : Fm → Prop where
  | ext : Ack extAx
  | h1 : Ack her1
  | h2 : Ack her2
  | comp (ψ : Fm) : Ack (compA ψ)
  | ack (ψ : Fm) (k : Nat) : L0 ψ → FV (k + 1) ψ → Ack (ackAx ψ k)
  | found : Ack cfoundAx

/-! ## the class structures on V -/

/-- ∈ is Mem, M is membership in the class S -/
def RA (S : V.{0} → Prop) : Nat → List V.{0} → Prop
  | 0, [] => False
  | 0, [_] => False
  | 0, [a, b] => Mem a b
  | 0, _ :: _ :: _ :: _ => False
  | 1, [] => False
  | 1, [a] => S a
  | 1, _ :: _ :: _ => False
  | _ + 2, _ => False

section S

variable (S : V.{0} → Prop) (hS : ∀ x y, Eq' x y → S x → S y)

def EqL : List V.{0} → List V.{0} → Prop
  | [], [] => True
  | a :: l, b :: k => Eq' a b ∧ EqL l k
  | [], _ :: _ => False
  | _ :: _, [] => False

include hS in
theorem RA_resp : (r : Nat) → (l k : List V.{0}) → EqL l k → RA S r l → RA S r k
  | 0, [], [], _, h => h
  | 0, [_], [_], _, h => h
  | 0, [_, _], [_, _], e, h => mem_resp_right (mem_resp_left e.1 h) e.2.1
  | 0, _ :: _ :: _ :: _, _ :: _ :: _ :: _, _, h => h
  | 1, [], [], _, h => h
  | 1, [_], [_], e, h => hS _ _ e.1 h
  | 1, _ :: _ :: _, _ :: _ :: _, _, h => h
  | _ + 2, _, _, _, h => h
  | 0, [], _ :: _, e, _ => e.elim
  | 0, _ :: _, [], e, _ => e.elim
  | 0, [_], _ :: _ :: _, e, _ => e.2.elim
  | 0, _ :: _ :: _, [_], e, _ => e.2.elim
  | 0, [_, _], _ :: _ :: _ :: _, e, _ => e.2.2.elim
  | 0, _ :: _ :: _ :: _, [_, _], e, _ => e.2.2.elim
  | 1, [], _ :: _, e, _ => e.elim
  | 1, _ :: _, [], e, _ => e.elim
  | 1, [_], _ :: _ :: _, e, _ => e.2.elim
  | 1, _ :: _ :: _, [_], e, _ => e.2.elim

theorem eqL_mapD {v w : Nat → V.{0}} (h : ∀ n, Eq' (v n) (w n)) : (l : List Nat) → EqL (mapD v l) (mapD w l)
  | [] => trivial
  | a :: l => ⟨h a, eqL_mapD h l⟩

include hS in
/-- truth in the class structure is invariant under bisimilarity -/
theorem satA_eq : (φ : Fm) → {v w : Nat → V.{0}} → (∀ n, Eq' (v n) (w n)) → Sat (RA S) φ v → Sat (RA S) φ w
  | .atom r l, _, _, h, s => RA_resp S hS r _ _ (eqL_mapD h l) s
  | .bot, _, _, _, s => s
  | .conj a b, _, _, h, s => ⟨satA_eq a h s.1, satA_eq b h s.2⟩
  | .disj a b, _, _, h, s => s.elim (fun x => Or.inl (satA_eq a h x)) (fun y => Or.inr (satA_eq b h y))
  | .imp a b, _, _, h, s => fun x => satA_eq b h (s (satA_eq a (fun n => eq_symm _ _ (h n)) x))
  | .all a, _, _, h, s => fun d => satA_eq a (ext_eq h d) (s d)
  | .ex a, _, _, h, s => match s with
    | ⟨d, x⟩ => ⟨d, satA_eq a (ext_eq h d) x⟩

/-- on L0 formulas the class structure is V -/
theorem satA_L0 : (φ : Fm) → L0 φ → ∀ v, (Sat (RA S) φ v ↔ Sat RV φ v)
  | .atom _ _, hl, v => match hl with
    | ⟨e0, a, b, e⟩ => by subst e0; subst e; exact Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .conj a b, hl, v => ⟨fun s => ⟨(satA_L0 a hl.1 v).1 s.1, (satA_L0 b hl.2 v).1 s.2⟩,
      fun s => ⟨(satA_L0 a hl.1 v).2 s.1, (satA_L0 b hl.2 v).2 s.2⟩⟩
  | .disj a b, hl, v => ⟨fun s => s.elim (fun x => Or.inl ((satA_L0 a hl.1 v).1 x)) (fun y => Or.inr ((satA_L0 b hl.2 v).1 y)),
      fun s => s.elim (fun x => Or.inl ((satA_L0 a hl.1 v).2 x)) (fun y => Or.inr ((satA_L0 b hl.2 v).2 y))⟩
  | .imp a b, hl, v => ⟨fun s x => (satA_L0 b hl.2 v).1 (s ((satA_L0 a hl.1 v).2 x)),
      fun s x => (satA_L0 b hl.2 v).2 (s ((satA_L0 a hl.1 v).1 x))⟩
  | .all a, hl, v => ⟨fun s d => (satA_L0 a hl (ext v d)).1 (s d), fun s d => (satA_L0 a hl (ext v d)).2 (s d)⟩
  | .ex a, hl, v => ⟨fun ⟨d, s⟩ => ⟨d, (satA_L0 a hl (ext v d)).1 s⟩, fun ⟨d, s⟩ => ⟨d, (satA_L0 a hl (ext v d)).2 s⟩⟩

/-- the relativisation of an L0 formula to the sets is relativised truth -/
theorem satA_rel : (φ : Fm) → L0 φ → ∀ v, (Sat (RA S) (relE φ) v ↔ SatC S φ v)
  | .atom _ _, hl, v => match hl with
    | ⟨e0, a, b, e⟩ => by subst e0; subst e; exact Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .conj a b, hl, v => ⟨fun s => ⟨(satA_rel a hl.1 v).1 s.1, (satA_rel b hl.2 v).1 s.2⟩,
      fun s => ⟨(satA_rel a hl.1 v).2 s.1, (satA_rel b hl.2 v).2 s.2⟩⟩
  | .disj a b, hl, v => ⟨fun s => s.elim (fun x => Or.inl ((satA_rel a hl.1 v).1 x)) (fun y => Or.inr ((satA_rel b hl.2 v).1 y)),
      fun s => s.elim (fun x => Or.inl ((satA_rel a hl.1 v).2 x)) (fun y => Or.inr ((satA_rel b hl.2 v).2 y))⟩
  | .imp a b, hl, v => ⟨fun s x => (satA_rel b hl.2 v).1 (s ((satA_rel a hl.1 v).2 x)),
      fun s x => (satA_rel b hl.2 v).2 (s ((satA_rel a hl.1 v).1 x))⟩
  | .all a, hl, v => ⟨fun s d hd => (satA_rel a hl (ext v d)).1 (s d hd), fun s d hd => (satA_rel a hl (ext v d)).2 (s d hd)⟩
  | .ex a, hl, v => ⟨fun ⟨d, hd, s⟩ => ⟨d, hd, (satA_rel a hl (ext v d)).1 s⟩,
      fun ⟨d, hd, s⟩ => ⟨d, hd, (satA_rel a hl (ext v d)).2 s⟩⟩

/-! ## the axioms other than Ackermann's schema -/

theorem ext_A (v : Nat → V.{0}) : Sat (RA S) extAx v := fun X Y h _ hm =>
  have e : Eq' X Y := extensionality X Y (fun z => ⟨(h z).1, (h z).2⟩)
  mem_resp_left e hm

theorem ext_eq0 (v : Nat → V.{0}) {x y : V.{0}} (e : Eq' x y) : ∀ n, Eq' (ext v x n) (ext v y n)
  | 0 => e
  | _ + 1 => eq_refl _

include hS in
theorem comp_A (ψ : Fm) (v : Nat → V.{0}) (lev : V.{0}) (hlev : ∀ x, S x ↔ Mem x lev) :
    Sat (RA S) (compA ψ) v :=
  let P : V.{0} → Prop := fun x => Sat (RA S) ψ (ext v x)
  have hP : IZF.Resp P := fun _ _ e h => satA_eq S hS ψ (ext_eq0 v e) h
  ⟨IZF.sep lev P, fun x =>
    have e : Sat (RA S) (ren σc ψ) (ext (ext v (IZF.sep lev P)) x) ↔ P x :=
      (sat_ren (RA S) ψ σc _).trans (sat_ext (RA S) ψ (fun n => match n with
        | 0 => rfl
        | _ + 1 => rfl))
    ⟨fun hm => match (IZF.sep_spec lev P hP x).1 hm with
      | ⟨h1, h2⟩ => ⟨(hlev x).2 h1, e.2 h2⟩,
     fun ⟨h1, h2⟩ => (IZF.sep_spec lev P hP x).2 ⟨(hlev x).1 h1, e.1 h2⟩⟩⟩

theorem her1_A (lev : V.{0}) (hlev : ∀ x, S x ↔ Mem x (Vlev lev)) (v : Nat → V.{0}) : Sat (RA S) her1 v :=
  fun x y hy hxy => (hlev x).2 (trans_Vlev lev y x hxy ((hlev y).1 hy))

theorem her2_A (lev : V.{0}) (hlev : ∀ x, S x ↔ Mem x (Vlev lev)) (v : Nat → V.{0}) : Sat (RA S) her2 v :=
  fun x y hy hsub => (hlev x).2 (match lev, (hlev y).1 hy with
    | .sup I f, hy' => match (mem_Vlev I f y).1 hy' with
      | ⟨i, hi⟩ => (mem_Vlev I f x).2 ⟨i, fun z hz => hi z (hsub z hz)⟩)

include hS in
theorem found_A (K : CP.Classical') (v : Nat → V.{0}) : Sat (RA S) cfoundAx v := fun X ⟨x0, hx0, hm0⟩ =>
  CP.dne K _ (fun hno =>
    have all_out : ∀ x, ¬ (S x ∧ Mem x X) := mem_induction (fun x => ¬ (S x ∧ Mem x X))
      (fun x y e h hy => h ⟨hS y x (eq_symm _ _ e) hy.1, mem_resp_left (eq_symm _ _ e) hy.2⟩)
      (fun x ih hx => hno ⟨x, hx.1, hx.2, fun y hy hyx hyX => ih y hyx ⟨hy, hyX⟩⟩)
    all_out x0 ⟨hx0, hm0⟩)

end S

end AK

end Found

#print axioms Found.AK.RA_resp
#print axioms Found.AK.satA_eq
#print axioms Found.AK.satA_L0
#print axioms Found.AK.satA_rel
#print axioms Found.AK.ext_A
#print axioms Found.AK.comp_A
#print axioms Found.AK.her1_A
#print axioms Found.AK.her2_A
#print axioms Found.AK.found_A
#print axioms Found.AK.eqL_mapD
#print axioms Found.AK.ext_eq0
