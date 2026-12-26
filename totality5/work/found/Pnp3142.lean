/-
  T330 piece 3142. found/Pnp3142 -- chain 3, step C3-7 s4 (TLA9f-16g, route R2): the coefficient search of
  window 4's AccFqVec on value lists. In the seed field qRing, castN n is zero for n = 0 and one + castN (n - 1) after,
  so its value list is castVN (vl_castN, from vl_qadd/vl_qone/vl_qzero of Pnp3140). Two field elements are equal
  exactly when their value lists are (qt_eq_iff: vl is injective on ZN lists and QT, PolT are subtypes), so whatever
  decision procedure the field carries, decide (castN n = t) is eqL (castVN n) (vl t) (dec_cast). Hence idxA t n, the
  last r < n with castN r = t, is idxN on value lists (vl_idxA).
    * dec_iff, bool_eq, vl_inj, qt_eq_iff, castVN, vl_castN, dec_cast, idxN, vl_idxA.
  CIC dependence: none.
-/
import found.Pnp3141
import found.Pnp3066
import lib.acc.AccFqVec
namespace Found.Pnp3142
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp3116 (vl)
open Found.Pnp3066 (eqL_self eq_of_eqL)
open Found.Pnp3140 (qaddN qoneN qzeroN vl_qadd vl_qone vl_qzero)

theorem dec_iff {P : Prop} (i : Decidable P) : @decide P i = true <-> P := by
  cases i with
  | isTrue hp => exact ⟨fun _ => hp, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun h => Bool.noConfusion h, fun hp => absurd hp hn⟩

theorem bool_eq {P : Prop} : forall (b1 b2 : Bool), (b1 = true <-> P) -> (b2 = true <-> P) -> b1 = b2
  | true, true, _, _ => rfl
  | false, false, _, _ => rfl
  | true, false, h1, h2 => absurd (h2.mpr (h1.mp rfl)) (fun h => Bool.noConfusion h)
  | false, true, h1, h2 => absurd (h1.mpr (h2.mp rfl)) (fun h => Bool.noConfusion h)

theorem vl_inj (q : Nat) : forall l m : List (ZN q), vl q l = vl q m -> l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: m, h => by
    have h1 : a.val = b.val := (List.cons.inj h).1
    have h2 : vl q l = vl q m := (List.cons.inj h).2
    rw [LibMod.ext q h1, vl_inj q l m h2]

theorem qt_eq_iff (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (a b : PolQuot.QT (znR q) F h) :
    a = b <-> vl q a.1.1 = vl q b.1.1 := by
  constructor
  · intro e
    rw [e]
  · intro e
    exact Subtype.ext (Subtype.ext (vl_inj q _ _ e))

/-- castN on value lists. -/
def castVN (q : Nat) (g : List Nat) : Nat -> List Nat
  | 0 => qzeroN q g
  | n + 1 => qaddN q g (qoneN q g) (castVN q g n)

theorem vl_castN (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) :
    forall n : Nat, vl q (castN (PolQuot.qRing (znR q) F h) n).1.1 = castVN q (vl q h) n
  | 0 => vl_qzero q F h
  | n + 1 => by
    show vl q ((PolQuot.qRing (znR q) F h).add (PolQuot.qRing (znR q) F h).one (castN (PolQuot.qRing (znR q) F h) n)).1.1 = _
    rw [vl_qadd, vl_qone, vl_castN q F h n]
    rfl

theorem dec_cast (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (d : DecidableEq (PolQuot.QT (znR q) F h))
    (t : PolQuot.QT (znR q) F h) (n : Nat) :
    @decide (castN (PolQuot.qRing (znR q) F h) n = t) (d _ _) = Found.Pnp3066.eqL (castVN q (vl q h) n) (vl q t.1.1) := by
  refine bool_eq (P := castN (PolQuot.qRing (znR q) F h) n = t) _ _ (dec_iff _) ?_
  constructor
  · intro e
    have e1 := eq_of_eqL _ _ e
    rw [<- vl_castN q F h n] at e1
    exact (qt_eq_iff q F h _ _).mpr e1
  · intro e
    have e2 := (qt_eq_iff q F h _ _).mp e
    rw [vl_castN] at e2
    rw [e2]
    exact eqL_self _

/-- the last r < n whose cast has value list tv (0 when none). -/
def idxN (q : Nat) (g tv : List Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => cond (Found.Pnp3066.eqL (castVN q g n) tv) n (idxN q g tv n)

/-- **window 4's index search on value lists.** -/
theorem vl_idxA (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (d : DecidableEq (PolQuot.QT (znR q) F h))
    (t : PolQuot.QT (znR q) F h) : forall n : Nat,
    @LibAccFqVec.idxA (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) t n = idxN q (vl q h) (vl q t.1.1) n
  | 0 => rfl
  | n + 1 => by
    show cond (@decide (castN (PolQuot.qRing (znR q) F h) n = t) (d _ _)) n
      (@LibAccFqVec.idxA (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) t n) = _
    rw [dec_cast q F h d t n, vl_idxA q F h d t n]
    rfl

end Found.Pnp3142

#print axioms Found.Pnp3142.dec_iff
#print axioms Found.Pnp3142.bool_eq
#print axioms Found.Pnp3142.vl_inj
#print axioms Found.Pnp3142.qt_eq_iff
#print axioms Found.Pnp3142.vl_castN
#print axioms Found.Pnp3142.dec_cast
#print axioms Found.Pnp3142.vl_idxA
