/-
  ym/TwSumW — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 22): the sum over the modes of a box of the costs of
  ym/TwDrift.
  The box has the sides N = 2h and a phase in [0, π] in each of the three directions; the modes and their masses m are those of ym/TwShell, the mode
  (0,0,0) is left out; w m is the inverse of m.
    shell    in the shell j the sum of w is at most (26/4) (4h)², the same for every shell
    box      **Σ w ≤ 13 N³ over all modes other than (0,0,0)**
    cost     **if every mode costs at most ε w m, the whole cost is at most 13 ε N³**
  w m |e|² is the ratio of ym/TwDrift for the mode with the next mass m, and |e|² = Σ_μ |e^{iδ_μ} − 1|² is the same number ε for all modes when the phase
  of every link changes by δ_μ.  This ratio is not yet the cost of a step in the determinant: there it is multiplied by the square of the fluctuation, of
  the order 1/√m, so that the sum of the costs is expected to carry a logarithm of N (ym/TwPiv).  The mode (0,0,0) is not treated here.
  Over every ordered commutative ring; the inverses are a hypothesis.  Lean 4 core only, no axioms.
-/
import ym.TwDrift
import ym.TwCube

namespace TwSumW

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open SU2Char (cN cN_add)
open SU2CharExp (cN_nn cN_mono cN_mul)
open TwShell (sh en2 ms Dir hh low len_sh len_en2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a sum over a list -/
def sl {A : Type} (g : A → R) : List A → R
  | [] => K.zero
  | a :: l => K.add (g a) (sl g l)

theorem sl_app {A : Type} (g : A → R) (l' : List A) : ∀ l : List A, sl K g (l ++ l') = K.add (sl K g l) (sl K g l')
  | [] => by
    show sl K g l' = K.add K.zero (sl K g l')
    lib_ring
  | a :: l => by
    show K.add (g a) (sl K g (l ++ l')) = K.add (K.add (g a) (sl K g l)) (sl K g l')
    rw [sl_app g l' l]
    lib_ring

theorem sl_le {A : Type} (f g : A → R) : ∀ l : List A, (∀ a, a ∈ l → O.le (f a) (g a)) → O.le (sl K f l) (sl K g l)
  | [], _ => O.le_refl _
  | a :: l, h => O.add_le_add _ _ _ _ (h a (List.Mem.head _)) (sl_le f g l (fun b hb => h b (List.Mem.tail _ hb)))

theorem sl_ml {A : Type} (c : R) (g : A → R) : ∀ l : List A, sl K (fun a => K.mul c (g a)) l = K.mul c (sl K g l)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | a :: l => by
    show K.add (K.mul c (g a)) (sl K (fun a => K.mul c (g a)) l) = K.mul c (K.add (g a) (sl K g l))
    rw [sl_ml c g l]
    lib_ring

/-- a bound of every term -/
theorem sl_ct {A : Type} (g : A → R) (H : R) : ∀ l : List A, (∀ a, a ∈ l → O.le (g a) H) → O.le (sl K g l) (K.mul (cN K l.length) H)
  | [], _ => by
    refine R2aAbs.leq K O _ _ ?_
    show K.zero = K.mul K.zero H
    lib_ring
  | a :: l, h => by
    have p := O.add_le_add _ _ _ _ (h a (List.Mem.head _)) (sl_ct g H l (fun b hb => h b (List.Mem.tail _ hb)))
    have e : K.mul (cN K (a :: l).length) H = K.add H (K.mul (cN K l.length) H) := by
      show K.mul (K.add K.one (cN K l.length)) H = _
      lib_ring
    rw [e]
    exact p

variable (w : R → R)

/-- **one shell** -/
theorem shell (h1 : O.le K.zero K.one) (h j : Nat) (l : List R) (len : l.length ≤ 26 * ((j + 1) * (j + 1))) (lg : ∀ m, m ∈ l → BoxModes.Lg K O h j m)
    (w1 : ∀ m, m ∈ l → K.mul m (w m) = K.one) (w0 : ∀ m, m ∈ l → O.le K.zero (w m)) :
    O.le (K.mul (fo K) (sl K w l)) (K.mul (cN K 26) (K.mul (cN K h) (cN K h))) := by
  have c1 : O.le K.one (cN K (j + 1)) := TwSplit.one_le K O h1 (j + 1) (Nat.succ_pos j)
  have D1 : O.le K.one (K.mul (cN K (j + 1)) (cN K (j + 1))) := by
    have p := TwGroup.mul2 K O _ _ _ _ h1 h1 c1 c1
    have e : K.mul K.one K.one = K.one := by lib_ring
    rw [e] at p
    exact p
  have H0 : O.le K.zero (K.mul (cN K h) (cN K h)) := O.mul_nonneg _ _ (cN_nn K O h1 h) (cN_nn K O h1 h)
  have a : ∀ m, m ∈ l → O.le (K.mul (K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1)))) (w m)) (K.mul (cN K h) (cN K h)) := fun m hm => by
    have p := O.mul_nonneg _ _ (to_sub K O _ _ (lg m hm).2) (w0 m hm)
    refine of_cert K O _ _ _ p ?_
    have q := w1 m hm
    revert q
    generalize w m = v
    generalize K.mul (cN K h) (cN K h) = H
    generalize K.mul (fo K) (K.mul (cN K (j + 1)) (cN K (j + 1))) = D
    intro q
    have e : K.mul (K.add (K.mul H m) (K.neg D)) v = K.add (K.mul H (K.mul m v)) (K.neg (K.mul D v)) := by lib_ring
    rw [e, q]
    lib_ring
  have b := sl_ct K O _ _ l a
  rw [sl_ml] at b
  have c := O.le_trans _ _ _ b (TwGroup.mul2 K O _ _ _ _ (cN_nn K O h1 _) H0 (cN_mono K O h1 _ _ len) (O.le_refl _))
  rw [cN_mul, cN_mul K (j + 1)] at c
  refine TwistDet.can K O (K.mul (cN K (j + 1)) (cN K (j + 1))) _ _ D1 ?_
  refine of_cert K O _ _ _ (to_sub K O _ _ c) ?_
  generalize K.mul (cN K (j + 1)) (cN K (j + 1)) = D
  generalize K.mul (cN K h) (cN K h) = H
  generalize sl K w l = s
  generalize cN K 26 = t
  generalize fo K = f
  lib_ring

theorem shells (h1 : O.le K.zero K.one) (h : Nat) (f : Nat → List R) : ∀ J, (∀ j, j < J → (f j).length ≤ 26 * ((j + 1) * (j + 1))) →
    (∀ j, j < J → ∀ m, m ∈ f j → BoxModes.Lg K O h j m) → (∀ j, j < J → ∀ m, m ∈ f j → K.mul m (w m) = K.one) → (∀ j, j < J → ∀ m, m ∈ f j → O.le K.zero (w m)) →
    O.le (K.mul (fo K) (sl K w (flat f J))) (K.mul (cN K J) (K.mul (cN K 26) (K.mul (cN K h) (cN K h))))
  | 0, _, _, _, _ => by
    refine R2aAbs.leq K O _ _ ?_
    show K.mul (fo K) K.zero = K.mul K.zero _
    generalize fo K = f
    generalize K.mul (cN K 26) (K.mul (cN K h) (cN K h)) = H
    lib_ring
  | J + 1, a, b, c, d => by
    have s : ∀ j, j < J → j < J + 1 := fun j hj => Nat.lt_succ_of_lt hj
    have p := shell K O w h1 h J (f J) (a J (Nat.lt_succ_self J)) (b J (Nat.lt_succ_self J)) (c J (Nat.lt_succ_self J)) (d J (Nat.lt_succ_self J))
    have q := shells h1 h f J (fun j hj => a j (s j hj)) (fun j hj => b j (s j hj)) (fun j hj => c j (s j hj)) (fun j hj => d j (s j hj))
    show O.le (K.mul (fo K) (sl K w (f J ++ flat f J))) (K.mul (K.add K.one (cN K J)) _)
    rw [sl_app]
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ p) (to_sub K O _ _ q)) ?_
    generalize sl K w (f J) = x
    generalize sl K w (flat f J) = y
    generalize K.mul (cN K 26) (K.mul (cN K h) (cN K h)) = H
    generalize cN K J = n
    generalize fo K = f
    lib_ring

/-- the numbers -/
theorem num (u x : R) : K.mul u (K.mul (K.add x x) (K.mul (K.add (K.add u u) (K.add u u)) (K.add (K.add u u) (K.add u u)))) =
    K.mul (fo K) (K.mul x (K.mul (K.add u u) (K.mul (K.add u u) (K.add u u)))) := by
  have a : K.add (K.add u u) (K.add u u) = K.mul (tw K) (K.add u u) := by
    unfold tw
    lib_ring
  have b : K.mul u (tw K) = K.add u u := by
    unfold tw
    lib_ring
  have c : K.add x x = K.mul (tw K) x := by
    unfold tw
    lib_ring
  have d : fo K = K.mul (tw K) (tw K) := by
    unfold fo tw
    lib_ring
  rw [a, c, d, ← b]
  generalize tw K = t
  lib_ring

variable (A B C : Nat → R)

/-- **the sum over the box** -/
theorem box (h1 : O.le K.zero K.one) (h : Nat) (DA : Dir K O h A) (DB : Dir K O h B) (DC : Dir K O h C)
    (w1 : ∀ j, j < h → ∀ m, m ∈ sh (en2 h) (ms K A B C) j → K.mul m (w m) = K.one) (w0 : ∀ j, j < h → ∀ m, m ∈ sh (en2 h) (ms K A B C) j → O.le K.zero (w m)) :
    O.le (sl K w (flat (sh (en2 h) (ms K A B C)) h)) (K.mul (cN K 13) (K.mul (cN K (h + h)) (K.mul (cN K (h + h)) (cN K (h + h))))) := by
  have p := shells K O w h1 (h + h + (h + h)) (sh (en2 h) (ms K A B C)) h (fun j _ => len_sh (en2 h) (len_en2 h) (ms K A B C) j)
    (fun j hj m hm => low K O A B C h1 h DA DB DC j hj m hm) w1 w0
  have e26 : cN K 26 = K.add (cN K 13) (cN K 13) := cN_add K 13 13
  rw [e26, cN_add K (h + h) (h + h), cN_add K h h, num] at p
  rw [cN_add K h h]
  exact TwistDet.can K O (fo K) _ _ (TwCube.fo_1 K O h1) p

/-- **the whole cost** -/
theorem cost (h1 : O.le K.zero K.one) (h : Nat) (DA : Dir K O h A) (DB : Dir K O h B) (DC : Dir K O h C)
    (w1 : ∀ j, j < h → ∀ m, m ∈ sh (en2 h) (ms K A B C) j → K.mul m (w m) = K.one) (w0 : ∀ j, j < h → ∀ m, m ∈ sh (en2 h) (ms K A B C) j → O.le K.zero (w m))
    (ε : R) (e0 : O.le K.zero ε) (g : R → R) (hg : ∀ m, m ∈ flat (sh (en2 h) (ms K A B C)) h → O.le (g m) (K.mul ε (w m))) :
    O.le (sl K g (flat (sh (en2 h) (ms K A B C)) h)) (K.mul ε (K.mul (cN K 13) (K.mul (cN K (h + h)) (K.mul (cN K (h + h)) (cN K (h + h)))))) := by
  have p := sl_le K O _ _ _ hg
  rw [sl_ml] at p
  exact O.le_trans _ _ _ p (TwGroup.mul2 K O _ _ _ _ e0 (O.le_trans _ _ _ (nn w1 w0) (O.le_refl _)) (O.le_refl _) (box K O w A B C h1 h DA DB DC w1 w0))
where
  nn (w1 : ∀ j, j < h → ∀ m, m ∈ sh (en2 h) (ms K A B C) j → K.mul m (w m) = K.one) (w0 : ∀ j, j < h → ∀ m, m ∈ sh (en2 h) (ms K A B C) j → O.le K.zero (w m)) :
      O.le K.zero (sl K w (flat (sh (en2 h) (ms K A B C)) h)) := by
    have z : ∀ l : List R, (∀ m, m ∈ l → O.le K.zero (w m)) → O.le K.zero (sl K w l) := fun l => by
      induction l with
      | nil => exact fun _ => O.le_refl _
      | cons a l ih => exact fun q => nn_add K O _ _ (q a (List.Mem.head _)) (ih (fun m hm => q m (List.Mem.tail _ hm)))
    have f : ∀ J, J ≤ h → O.le K.zero (sl K w (flat (sh (en2 h) (ms K A B C)) J)) := fun J => by
      induction J with
      | zero => exact fun _ => O.le_refl _
      | succ J ih =>
        intro hJ
        show O.le K.zero (sl K w (sh (en2 h) (ms K A B C) J ++ flat (sh (en2 h) (ms K A B C)) J))
        rw [sl_app]
        exact nn_add K O _ _ (z _ (w0 J hJ)) (ih (Nat.le_of_succ_le hJ))
    exact f h (Nat.le_refl h)

end TwSumW
#print axioms TwSumW.sl_app
#print axioms TwSumW.sl_le
#print axioms TwSumW.sl_ml
#print axioms TwSumW.sl_ct
#print axioms TwSumW.shell
#print axioms TwSumW.shells
#print axioms TwSumW.num
#print axioms TwSumW.box
#print axioms TwSumW.cost
