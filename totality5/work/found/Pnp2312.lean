/-
  T330 piece 2312. found/Pnp2312 -- comparator networks commute with monotone maps (cell 3, (S1') (ii): the first
  step of the 0-1 principle).

  For a monotone f, a comparator commutes with f (mn_mono, mx_mono), and so do the even / odd split, the comparator
  layer cmp, Batcher's merge mrg, the halving takeN / dropN, and the sort srtB (srtB_mono): srtB k (map f l) =
  map f (srtB k l).
    * Mono, mapL, ltb_false, mn_mono, mx_mono, evn_mono, odd_mono, cmp_mono, mrg_mono, take_mono, drop_mono,
      srtB_mono.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2311

namespace Found.Pnp2312

set_option autoImplicit false

open Found.Pnp2310 (ltb ltb_lt lt_ltb)
open Found.Pnp2311 (mn mx evn odd cmp mrg takeN dropN srtB)

def Mono (f : Nat -> Nat) : Prop := forall a b, a <= b -> f a <= f b

def mapL (f : Nat -> Nat) : List Nat -> List Nat
  | [] => []
  | a :: l => f a :: mapL f l

theorem ltb_false (b a : Nat) (h : ltb b a = false) : a <= b := by
  cases Nat.lt_or_ge b a with
  | inl hl => rw [lt_ltb b a hl] at h; cases h
  | inr hg => exact hg

theorem mn_mono (f : Nat -> Nat) (hf : Mono f) (a b : Nat) : mn (f a) (f b) = f (mn a b) := by
  show (match ltb (f b) (f a) with | true => f b | false => f a) = f (match ltb b a with | true => b | false => a)
  cases h1 : ltb b a with
  | true =>
    have hba : f b <= f a := hf b a (Nat.le_of_lt (ltb_lt b a h1))
    cases h2 : ltb (f b) (f a) with
    | true => rfl
    | false => exact Nat.le_antisymm hba (ltb_false _ _ h2) |>.symm
  | false =>
    have hab : f a <= f b := hf a b (ltb_false b a h1)
    cases h2 : ltb (f b) (f a) with
    | true => exact absurd (Nat.lt_of_lt_of_le (ltb_lt _ _ h2) hab) (Nat.lt_irrefl _)
    | false => rfl

theorem mx_mono (f : Nat -> Nat) (hf : Mono f) (a b : Nat) : mx (f a) (f b) = f (mx a b) := by
  show (match ltb (f b) (f a) with | true => f a | false => f b) = f (match ltb b a with | true => a | false => b)
  cases h1 : ltb b a with
  | true =>
    have hba : f b <= f a := hf b a (Nat.le_of_lt (ltb_lt b a h1))
    cases h2 : ltb (f b) (f a) with
    | true => rfl
    | false => exact Nat.le_antisymm hba (ltb_false _ _ h2)
  | false =>
    have hab : f a <= f b := hf a b (ltb_false b a h1)
    cases h2 : ltb (f b) (f a) with
    | true => exact absurd (Nat.lt_of_lt_of_le (ltb_lt _ _ h2) hab) (Nat.lt_irrefl _)
    | false => rfl

theorem evn_mono (f : Nat -> Nat) : forall l : List Nat, evn (mapL f l) = mapL f (evn l)
  | [] => rfl
  | [_] => rfl
  | a :: _ :: l => congrArg (List.cons (f a)) (evn_mono f l)

theorem odd_mono (f : Nat -> Nat) : forall l : List Nat, odd (mapL f l) = mapL f (odd l)
  | [] => rfl
  | [_] => rfl
  | _ :: b :: l => congrArg (List.cons (f b)) (odd_mono f l)

theorem cmp_mono (f : Nat -> Nat) (hf : Mono f) : forall (o e : List Nat), cmp (mapL f o) (mapL f e) = mapL f (cmp o e)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | o :: os, e :: es => by
    show mn (f o) (f e) :: mx (f o) (f e) :: cmp (mapL f os) (mapL f es) = f (mn o e) :: f (mx o e) :: mapL f (cmp os es)
    rw [mn_mono f hf, mx_mono f hf, cmp_mono f hf os es]

theorem app_mono (f : Nat -> Nat) : forall (a b : List Nat), mapL f (a ++ b) = mapL f a ++ mapL f b
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (f x)) (app_mono f a b)

theorem mrg_mono (f : Nat -> Nat) (hf : Mono f) : forall (k : Nat) (a b : List Nat),
    mrg k (mapL f a) (mapL f b) = mapL f (mrg k a b)
  | 0, [], _ => rfl
  | 0, [_], [] => rfl
  | 0, [a], [b] => by
    show [mn (f a) (f b), mx (f a) (f b)] = [f (mn a b), f (mx a b)]
    rw [mn_mono f hf, mx_mono f hf]
  | 0, [_], _ :: _ :: _ => rfl
  | 0, a1 :: a2 :: as, b => by
    show f a1 :: f a2 :: (mapL f as ++ mapL f b) = f a1 :: f a2 :: mapL f (as ++ b)
    rw [app_mono]
  | k + 1, a, b => by
    show (match mrg k (evn (mapL f a)) (evn (mapL f b)) with
      | [] => mrg k (odd (mapL f a)) (odd (mapL f b))
      | e :: es => e :: cmp (mrg k (odd (mapL f a)) (odd (mapL f b))) es) =
      mapL f (match mrg k (evn a) (evn b) with
      | [] => mrg k (odd a) (odd b)
      | e :: es => e :: cmp (mrg k (odd a) (odd b)) es)
    rw [evn_mono, evn_mono, odd_mono, odd_mono, mrg_mono f hf k, mrg_mono f hf k]
    cases mrg k (evn a) (evn b) with
    | nil => rfl
    | cons e es =>
      show f e :: cmp (mapL f (mrg k (odd a) (odd b))) (mapL f es) = f e :: mapL f (cmp (mrg k (odd a) (odd b)) es)
      rw [cmp_mono f hf]

theorem take_mono (f : Nat -> Nat) : forall (n : Nat) (l : List Nat), takeN n (mapL f l) = mapL f (takeN n l)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, a :: l => congrArg (List.cons (f a)) (take_mono f n l)

theorem drop_mono (f : Nat -> Nat) : forall (n : Nat) (l : List Nat), dropN n (mapL f l) = mapL f (dropN n l)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: l => drop_mono f n l

theorem srtB_mono (f : Nat -> Nat) (hf : Mono f) : forall (k : Nat) (l : List Nat), srtB k (mapL f l) = mapL f (srtB k l)
  | 0, _ => rfl
  | k + 1, l => by
    show mrg k (srtB k (takeN (2 ^ k) (mapL f l))) (srtB k (dropN (2 ^ k) (mapL f l))) =
      mapL f (mrg k (srtB k (takeN (2 ^ k) l)) (srtB k (dropN (2 ^ k) l)))
    rw [take_mono, drop_mono, srtB_mono f hf k, srtB_mono f hf k, mrg_mono f hf]

end Found.Pnp2312
#print axioms Found.Pnp2312.Mono
#print axioms Found.Pnp2312.mapL
#print axioms Found.Pnp2312.ltb_false
#print axioms Found.Pnp2312.mn_mono
#print axioms Found.Pnp2312.mx_mono
#print axioms Found.Pnp2312.evn_mono
#print axioms Found.Pnp2312.odd_mono
#print axioms Found.Pnp2312.cmp_mono
#print axioms Found.Pnp2312.app_mono
#print axioms Found.Pnp2312.mrg_mono
#print axioms Found.Pnp2312.take_mono
#print axioms Found.Pnp2312.drop_mono
#print axioms Found.Pnp2312.srtB_mono
