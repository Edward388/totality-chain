/-
  T115. found/Locale — locales (pointless topology) as a point: frames are a
  free parameter (preorder, finite meets, joins of every family, infinite
  distributivity).

  * Every frame is a Heyting algebra (a → b := ⋁{c | c ∧ a ≤ b}) — the line
    frames → Heyting values → intuitionistic logic (T65), and sheaf truth
    values (T95).
  * Instance: the opens of any topological space (Prop-valued predicates
    closed under all unions and finite intersections) form a frame.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Topos

namespace Found

namespace Loc

universe u

structure Frame where
  car : Type u
  le : car → car → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  top : car
  meet : car → car → car
  le_top : ∀ a, le a top
  meet_l : ∀ a b, le (meet a b) a
  meet_r : ∀ a b, le (meet a b) b
  meet_univ : ∀ {a b c}, le c a → le c b → le c (meet a b)
  sup : {I : Type u} → (I → car) → car
  sup_ub : ∀ {I : Type u} (f : I → car) (i : I), le (f i) (sup f)
  sup_least : ∀ {I : Type u} (f : I → car) (c : car), (∀ i, le (f i) c) → le (sup f) c
  distrib : ∀ {I : Type u} (a : car) (f : I → car), le (meet a (sup f)) (sup (fun i => meet a (f i)))

variable (L : Frame.{u})

def toHA : HA.{u} where
  car := L.car
  le := L.le
  le_refl := L.le_refl
  le_trans := L.le_trans
  top := L.top
  bot := L.sup (fun e : PEmpty.{u + 1} => nomatch e)
  meet := L.meet
  join a b := L.sup (fun t : ULift.{u} Bool => match t.down with | true => a | false => b)
  imp a b := L.sup (fun c : {c : L.car // L.le (L.meet c a) b} => c.val)
  le_top := L.le_top
  bot_le c := L.sup_least _ c (fun e => nomatch e)
  meet_l := L.meet_l
  meet_r := L.meet_r
  meet_univ := L.meet_univ
  join_l a b := L.sup_ub (fun t : ULift.{u} Bool => match t.down with | true => a | false => b) ⟨true⟩
  join_r a b := L.sup_ub (fun t : ULift.{u} Bool => match t.down with | true => a | false => b) ⟨false⟩
  join_univ {_ _ c} ha hb := L.sup_least _ c (fun t => match t with
    | ⟨true⟩ => ha
    | ⟨false⟩ => hb)
  imp_adj {a b c} :=
    ⟨fun h => L.sup_ub (fun c : {c : L.car // L.le (L.meet c a) b} => c.val) ⟨c, h⟩,
     fun h => L.le_trans (L.meet_univ (L.meet_r _ _) (L.le_trans (L.meet_l _ _) h))
       (L.le_trans (L.distrib a _)
         (L.sup_least _ b (fun i => L.le_trans (L.meet_univ (L.meet_r _ _) (L.meet_l _ _)) i.property)))⟩

/-! ## opens of a topological space -/

structure Top (X : Type u) where
  isOpen : (X → Prop) → Prop
  univ_open : isOpen (fun _ => True)
  inter_open : ∀ {U V}, isOpen U → isOpen V → isOpen (fun x => U x ∧ V x)
  union_open : ∀ {I : Type u} (f : I → X → Prop), (∀ i, isOpen (f i)) → isOpen (fun x => ∃ i, f i x)

def opens {X : Type u} (T : Top X) : Frame.{u} where
  car := {U : X → Prop // T.isOpen U}
  le U V := ∀ x, U.val x → V.val x
  le_refl _ _ h := h
  le_trans h k x a := k x (h x a)
  top := ⟨fun _ => True, T.univ_open⟩
  meet U V := ⟨fun x => U.val x ∧ V.val x, T.inter_open U.property V.property⟩
  le_top _ _ _ := trivial
  meet_l _ _ _ h := h.1
  meet_r _ _ _ h := h.2
  meet_univ h k x a := ⟨h x a, k x a⟩
  sup f := ⟨fun x => ∃ i, (f i).val x, T.union_open _ (fun i => (f i).property)⟩
  sup_ub _ i _ h := ⟨i, h⟩
  sup_least _ _ h x := fun ⟨i, hi⟩ => h i x hi
  distrib _ _ _ := fun ⟨ha, i, hi⟩ => ⟨i, ha, hi⟩

/-- the opens of a space give Heyting truth values -/
def spaceHA {X : Type u} (T : Top X) : HA.{u} := toHA (opens T)

end Loc

end Found

#print axioms Found.Loc.toHA
#print axioms Found.Loc.opens
#print axioms Found.Loc.spaceHA
