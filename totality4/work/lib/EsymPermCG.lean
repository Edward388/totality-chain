/-
  lib/EsymPermCG.lean — T46 shared library: the Pieri rule of lib/EsymPieri as a genuine permutation of
  root lists, and the product list as a functor on permutations (so decompositions can be fed back into
  further tensor products).
    perm_refl', perm_middle', perm_app_left', perm_app_comm', perm_app_right', perm_map'   List.Perm tools
    pieri_perm       prodList (rts i j) [al, be] ~ rts (i+1) j ++ tw i j     (a permutation, not only equal e_k)
    prod_perm_left   L ~ L' ⇒ prodList L M ~ prodList L' M
    prod_perm_right  M ~ M' ⇒ prodList L M ~ prodList L M'
    prod_map_left    prodList (M scaled by x) N = (prodList M N) scaled by x
    prod_assoc       prodList (prodList L M) N = prodList L (prodList M N)
  All built from the constructors of List.Perm (no core Perm lemma). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymProdAlg

namespace LibEsymPermCG
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPieri LibEsymProdAlg

section
variable {V : Type} (K : CRing V)

theorem perm_refl' : ∀ l : List V, List.Perm l l
  | [] => List.Perm.nil
  | x :: l => List.Perm.cons x (perm_refl' l)

theorem perm_middle' (a : V) (r : List V) : ∀ l : List V, List.Perm (a :: (l ++ r)) (l ++ a :: r)
  | [] => perm_refl' _
  | b :: l => List.Perm.trans (List.Perm.swap b a (l ++ r)) (List.Perm.cons b (perm_middle' a r l))

theorem perm_app_left' : ∀ (A : List V) {B B' : List V}, List.Perm B B' → List.Perm (A ++ B) (A ++ B')
  | [], _, _, h => h
  | x :: A, _, _, h => List.Perm.cons x (perm_app_left' A h)

theorem perm_app_comm' : ∀ (A B : List V), List.Perm (A ++ B) (B ++ A)
  | [], B => by rw [app_nil' B]; exact perm_refl' B
  | x :: A, B => List.Perm.trans (List.Perm.cons x (perm_app_comm' A B)) (perm_middle' x A B)

theorem perm_app_right' {A A' : List V} (B : List V) (h : List.Perm A A') : List.Perm (A ++ B) (A' ++ B) :=
  List.Perm.trans (perm_app_comm' A B) (List.Perm.trans (perm_app_left' B h) (perm_app_comm' B A'))

theorem perm_map' (f : V → V) {l l' : List V} (h : List.Perm l l') : List.Perm (l.map f) (l'.map f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact List.Perm.cons (f x) ih
  | swap x y l => exact List.Perm.swap (f x) (f y) (l.map f)
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

variable (al be : V)

/-- **The Pieri rule as a permutation.** -/
theorem pieri_perm : ∀ i j : Nat,
    List.Perm (prodList K (rts K al be i j) [al, be]) (rts K al be (i + 1) j ++ tw K al be i j)
  | 0, j => by
    show List.Perm [K.mul (LibTlatUpPow.pw K be j) al, K.mul (LibTlatUpPow.pw K be j) be]
      [K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j), LibTlatUpPow.pw K be (j + 1)]
    rw [show K.mul (LibTlatUpPow.pw K be j) al = K.mul (LibTlatUpPow.pw K al 1) (LibTlatUpPow.pw K be j) from by
      show _ = K.mul (K.mul K.one al) _; lib_ring]
    exact perm_refl' _
  | i + 1, j => by
    show List.Perm ([K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) al,
        K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) be]
        ++ prodList K (rts K al be i (j + 1)) [al, be])
      (K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j) :: rts K al be (i + 1) (j + 1)
        ++ (K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) be :: tw K al be i (j + 1)))
    rw [show K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) al
        = K.mul (LibTlatUpPow.pw K al (i + 2)) (LibTlatUpPow.pw K be j) from by
      show _ = K.mul (K.mul (LibTlatUpPow.pw K al (i + 1)) al) _; lib_ring]
    refine List.Perm.cons _ ?_
    refine List.Perm.trans (List.Perm.cons _ (pieri_perm i (j + 1))) ?_
    exact perm_middle' _ (tw K al be i (j + 1)) (rts K al be (i + 1) (j + 1))

theorem prod_perm_left (M : List V) {L L' : List V} (h : List.Perm L L') :
    List.Perm (prodList K L M) (prodList K L' M) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact perm_app_left' (M.map (K.mul x)) ih
  | swap x y l =>
    show List.Perm (M.map (K.mul y) ++ (M.map (K.mul x) ++ prodList K l M))
      (M.map (K.mul x) ++ (M.map (K.mul y) ++ prodList K l M))
    rw [← app_assoc', ← app_assoc']
    exact perm_app_right' _ (perm_app_comm' _ _)
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

theorem prod_perm_right {M M' : List V} (h : List.Perm M M') : ∀ L : List V,
    List.Perm (prodList K L M) (prodList K L M')
  | [] => List.Perm.nil
  | x :: L => List.Perm.trans (perm_app_right' (prodList K L M) (perm_map' (K.mul x) h))
      (perm_app_left' (M'.map (K.mul x)) (prod_perm_right h L))

theorem map_mul_mul (x y : V) : ∀ N : List V, N.map (K.mul (K.mul x y)) = (N.map (K.mul y)).map (K.mul x)
  | [] => rfl
  | z :: N => by
    show K.mul (K.mul x y) z :: N.map (K.mul (K.mul x y)) = K.mul x (K.mul y z) :: (N.map (K.mul y)).map (K.mul x)
    rw [map_mul_mul x y N, show K.mul (K.mul x y) z = K.mul x (K.mul y z) from by lib_ring]

theorem prod_map_left (x : V) (N : List V) : ∀ M : List V,
    prodList K (M.map (K.mul x)) N = (prodList K M N).map (K.mul x)
  | [] => rfl
  | y :: M => by
    show N.map (K.mul (K.mul x y)) ++ prodList K (M.map (K.mul x)) N
      = (N.map (K.mul y) ++ prodList K M N).map (K.mul x)
    rw [prod_map_left x N M, map_app', map_mul_mul K x y N]

/-- **The product list is associative (as lists, entry by entry).** -/
theorem prod_assoc (M N : List V) : ∀ L : List V,
    prodList K (prodList K L M) N = prodList K L (prodList K M N)
  | [] => rfl
  | x :: L => by
    show prodList K (M.map (K.mul x) ++ prodList K L M) N
      = (prodList K M N).map (K.mul x) ++ prodList K L (prodList K M N)
    rw [prod_app_left K N, prod_map_left K x N M, prod_assoc M N L]
end

end LibEsymPermCG

#print axioms LibEsymPermCG.perm_middle'
#print axioms LibEsymPermCG.perm_app_comm'
#print axioms LibEsymPermCG.perm_app_right'
#print axioms LibEsymPermCG.perm_map'
#print axioms LibEsymPermCG.pieri_perm
#print axioms LibEsymPermCG.prod_perm_left
#print axioms LibEsymPermCG.prod_perm_right
#print axioms LibEsymPermCG.prod_map_left
#print axioms LibEsymPermCG.prod_assoc

#print axioms LibEsymPermCG.perm_refl'
#print axioms LibEsymPermCG.perm_app_left'
#print axioms LibEsymPermCG.map_mul_mul
