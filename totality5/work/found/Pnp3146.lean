/-
  T330 piece 3146. found/Pnp3146 -- chain 3, step C3-7 s4 (TLA9f-16k, route R2): window 4's seed list seedG on value
  lists. seedG G e B t q = mapL (vecsT G.K q (e + 1) B) (tupL (prodL G.els G.els) t) (AccSeedG). The list tools mapL,
  bindL, prodL and tupL commute with a map of the entries (map_app, map_bind, prod_map, tup_map), and vecsT of the seed
  field is a map of vecN over the value lists of the pairs (vl_vecsT, from vl_vecA of Pnp3144). Hence for the seed
  field over znR q the seed list is seedN of the value lists of its elements (vl_seedG): seedN q g E n els t =
  mapL (vecsN q g E n) (tupL (prodL els els) t).
    * map_app, map_bind, map_map, prod_map, tup_map, vecsN, vl_vecsT, seedN, vl_seedG.
  CIC dependence: none.
-/
import found.Pnp3145
import lib.acc.AccSeedG
namespace Found.Pnp3146
set_option autoImplicit false
open DetChain LibRing LibMod
open LibAccFqRounds (mapL bindL tupL prodL)
open Found.Pnp3116 (vl)
open Found.Pnp3144 (vecN vl_vecA)

theorem map_app {A B : Type} (f : A -> B) : forall a b : List A, mapL f (a ++ b) = mapL f a ++ mapL f b
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (map_app f a b)

theorem map_bind {A B C : Type} (f : B -> C) (g : A -> List B) : forall l : List A,
    mapL f (bindL g l) = bindL (fun a => mapL f (g a)) l
  | [] => rfl
  | a :: l => by
    show mapL f (g a ++ bindL g l) = mapL f (g a) ++ bindL (fun a => mapL f (g a)) l
    rw [map_app, map_bind f g l]

theorem map_map {A B C : Type} (f : B -> C) (g : A -> B) : forall l : List A, mapL f (mapL g l) = mapL (fun a => f (g a)) l
  | [] => rfl
  | a :: l => congrArg (List.cons (f (g a))) (map_map f g l)

theorem bind_map {A B C : Type} (g : B -> List C) (f : A -> B) : forall l : List A,
    bindL g (mapL f l) = bindL (fun a => g (f a)) l
  | [] => rfl
  | a :: l => congrArg (fun z => g (f a) ++ z) (bind_map g f l)

theorem bind_congr {A B : Type} (g h : A -> List B) (e : forall a, g a = h a) : forall l : List A, bindL g l = bindL h l
  | [] => rfl
  | a :: l => by
    show g a ++ bindL g l = h a ++ bindL h l
    rw [e a, bind_congr g h e l]

theorem map_congr {A B : Type} (g h : A -> B) (e : forall a, g a = h a) : forall l : List A, mapL g l = mapL h l
  | [] => rfl
  | a :: l => by
    show g a :: mapL g l = h a :: mapL h l
    rw [e a, map_congr g h e l]

theorem prod_map {A B : Type} (f : A -> B) (xs ys : List A) :
    prodL (mapL f xs) (mapL f ys) = mapL (fun pr : A × A => (f pr.1, f pr.2)) (prodL xs ys) := by
  unfold prodL
  rw [bind_map, map_bind]
  refine bind_congr _ _ (fun x => ?_) xs
  rw [map_map, map_map]

theorem tup_map {A B : Type} (f : A -> B) (L : List A) : forall t : Nat, tupL (mapL f L) t = mapL (mapL f) (tupL L t)
  | 0 => rfl
  | t + 1 => by
    show bindL (fun a => mapL (fun τ => a :: τ) (tupL (mapL f L) t)) (mapL f L) =
      mapL (mapL f) (bindL (fun a => mapL (fun τ => a :: τ) (tupL L t)) L)
    rw [bind_map, map_bind]
    refine bind_congr _ _ (fun a => ?_) L
    rw [tup_map f L t, map_map, map_map]
    rfl

/-- the vector list on value lists. -/
def vecsN (q : Nat) (g : List Nat) (E n : Nat) (τ : List (List Nat × List Nat)) : List (List Nat) :=
  mapL (fun pr => vecN q g E pr.1 pr.2 0 n) τ

theorem vl_vecsT (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (d : DecidableEq (PolQuot.QT (znR q) F h))
    (E n : Nat) : forall τ : List (PolQuot.QT (znR q) F h × PolQuot.QT (znR q) F h),
    @LibAccFqOr.vecsT (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E n τ =
      vecsN q (vl q h) E n (mapL (fun pr : PolQuot.QT (znR q) F h × PolQuot.QT (znR q) F h =>
        (vl q pr.1.1.1, vl q pr.2.1.1)) τ)
  | [] => rfl
  | pr :: τ => by
    show @LibAccFqVec.vecA (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E pr.1 pr.2 0 n ::
      @LibAccFqOr.vecsT (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E n τ = _
    rw [vl_vecA, vl_vecsT q F h d E n τ]
    rfl

/-- the seed list on value lists. -/
def seedN (q : Nat) (g : List Nat) (E n : Nat) (els : List (List Nat)) (t : Nat) : List (List (List Nat)) :=
  mapL (vecsN q g E n) (tupL (prodL els els) t)

/-- **the seed list of the seed field on value lists.** -/
theorem vl_seedG (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (d : DecidableEq (PolQuot.QT (znR q) F h))
    (els : List (PolQuot.QT (znR q) F h)) (E n t : Nat) :
    mapL (@LibAccFqOr.vecsT (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E n) (tupL (prodL els els) t) =
      seedN q (vl q h) E n (mapL (fun a : PolQuot.QT (znR q) F h => vl q a.1.1) els) t := by
  unfold seedN
  rw [prod_map, tup_map, map_map]
  exact map_congr _ _ (fun τ => vl_vecsT q F h d E n τ) _

end Found.Pnp3146

#print axioms Found.Pnp3146.map_app
#print axioms Found.Pnp3146.map_bind
#print axioms Found.Pnp3146.map_map
#print axioms Found.Pnp3146.bind_map
#print axioms Found.Pnp3146.bind_congr
#print axioms Found.Pnp3146.map_congr
#print axioms Found.Pnp3146.prod_map
#print axioms Found.Pnp3146.tup_map
#print axioms Found.Pnp3146.vl_vecsT
#print axioms Found.Pnp3146.vl_seedG
