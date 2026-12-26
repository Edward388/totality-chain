/-
  T330 piece 3148. found/Pnp3148 -- chain 3, step C3-7 s4 (TLA9f-16l, route R2): window 4's list of seed field
  elements on value lists. qEls B h = qmap (vecs B.els |h|) (AccQElems): the reduced classes of all vectors of
  length |h| over the base field elements. The value list of qv v is qvN (vl h) (vl v) = the trimmed remainder of the
  trimmed value list (vl_qv, from vl_red of Pnp3132), vecs commutes with a map of the entries (vecs_map, through pre,
  vcat and app), and so the value lists of the elements of qmap (vecs E n) are qvN of the vectors of value lists
  (vl_qmapV).
    * vl_map, qvN, vl_qv, map_kapp, map_pre, map_vcat, vecs_map, vl_qmap, vl_qmapV.
  CIC dependence: none.
-/
import found.Pnp3146
import found.Pnp3132
import lib.acc.AccQElems
namespace Found.Pnp3148
set_option autoImplicit false
open DetChain LibRing LibMod
open LibAccFqRounds (mapL)
open Found.Pnp3116 (vl)
open Found.Pnp3146 (map_map map_congr)

theorem vl_map (q : Nat) : forall l : List (ZN q), vl q l = mapL (fun a : ZN q => a.val) l
  | [] => rfl
  | a :: l => congrArg (List.cons a.val) (vl_map q l)

/-- the value list of the reduced class of a vector. -/
def qvN (q : Nat) (g v : List Nat) : List Nat := Found.Pnp3132.trimN (Found.Pnp3116.divN q g (Found.Pnp3132.trimN v)).2

theorem vl_qv (q : Nat) (F : ResEuclid.FieldT (znR q)) (h v : List (ZN q)) :
    vl q (LibAccQElems.qv (znR q) F h v).1.1 = qvN q (vl q h) (vl q v) := by
  show vl q (PolQuot.red (znR q) F h (Found.Mot60.mk (znR q) F.Z v)).1 = _
  rw [Found.Pnp3132.vl_red]
  show Found.Pnp3132.trimN (Found.Pnp3116.divN q (vl q h) (vl q (Found.Mot57.trim F.Z.isZ v))).2 = _
  rw [Found.Pnp3132.vl_trim]
  rfl

theorem map_kapp {A B : Type} (f : A -> B) : forall a b : List A,
    mapL f (LibKumUnits.app a b) = LibKumUnits.app (mapL f a) (mapL f b)
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (map_kapp f a b)

theorem map_pre {A B : Type} (f : A -> B) (c : A) : forall V : List (List A),
    mapL (mapL f) (LibAccQElems.pre c V) = LibAccQElems.pre (f c) (mapL (mapL f) V)
  | [] => rfl
  | v :: V => congrArg (List.cons (f c :: mapL f v)) (map_pre f c V)

theorem map_vcat {A B : Type} (f : A -> B) (V : List (List A)) : forall E : List A,
    mapL (mapL f) (LibAccQElems.vcat V E) = LibAccQElems.vcat (mapL (mapL f) V) (mapL f E)
  | [] => rfl
  | c :: E => by
    show mapL (mapL f) (LibKumUnits.app (LibAccQElems.pre c V) (LibAccQElems.vcat V E)) =
      LibKumUnits.app (LibAccQElems.pre (f c) (mapL (mapL f) V)) (LibAccQElems.vcat (mapL (mapL f) V) (mapL f E))
    rw [map_kapp, map_pre, map_vcat f V E]

theorem vecs_map {A B : Type} (f : A -> B) (E : List A) : forall n : Nat,
    LibAccQElems.vecs (mapL f E) n = mapL (mapL f) (LibAccQElems.vecs E n)
  | 0 => rfl
  | n + 1 => by
    show LibAccQElems.vcat (LibAccQElems.vecs (mapL f E) n) (mapL f E) =
      mapL (mapL f) (LibAccQElems.vcat (LibAccQElems.vecs E n) E)
    rw [map_vcat, vecs_map f E n]

theorem vl_qmap (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) : forall V : List (List (ZN q)),
    mapL (fun a : PolQuot.QT (znR q) F h => vl q a.1.1) (LibAccQElems.qmap (znR q) F h V) =
      mapL (fun v => qvN q (vl q h) (vl q v)) V
  | [] => rfl
  | v :: V => by
    show vl q (LibAccQElems.qv (znR q) F h v).1.1 :: _ = _
    rw [vl_qv, vl_qmap q F h V]
    rfl

/-- **the element values of window 4's seed field list.** -/
theorem vl_qmapV (q : Nat) (F : ResEuclid.FieldT (znR q)) (h E : List (ZN q)) (n : Nat) :
    mapL (fun a : PolQuot.QT (znR q) F h => vl q a.1.1) (LibAccQElems.qmap (znR q) F h (LibAccQElems.vecs E n)) =
      mapL (qvN q (vl q h)) (LibAccQElems.vecs (mapL (fun a : ZN q => a.val) E) n) := by
  rw [vl_qmap, vecs_map, map_map]
  exact map_congr _ _ (fun v => congrArg (qvN q (vl q h)) (vl_map q v)) _

end Found.Pnp3148

#print axioms Found.Pnp3148.vl_map
#print axioms Found.Pnp3148.vl_qv
#print axioms Found.Pnp3148.map_kapp
#print axioms Found.Pnp3148.map_pre
#print axioms Found.Pnp3148.map_vcat
#print axioms Found.Pnp3148.vecs_map
#print axioms Found.Pnp3148.vl_qmap
#print axioms Found.Pnp3148.vl_qmapV
