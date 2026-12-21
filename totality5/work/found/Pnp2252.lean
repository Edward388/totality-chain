/-
  T330 piece 2252. found/Pnp2252 -- affine changes of variables in sums over a complete list of field
  elements (gap reduction, window 5 side: the points q + t h of a random line are uniform for t nonzero).

  The list els holds every element exactly once (Complete, PwNe). eqR is the equality test built from the
  zero test (eqR_t, eqR_refl). Sums can be swapped (sumN_swap), and a delta function picks one term
  (delta_sum). For c with an inverse ci, h |-> b + c h permutes els, so a sum of F (b + c h) over h equals the
  sum of F (aff1), and coordinatewise over tuples (affL, tsum_aff).
    * Complete, eqR, eqR_t, eqR_refl, sumN_zero, sumN_swap, delta_sum, solve_aff, eqR_aff, aff1, affL, tsum_aff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2251

namespace Found.Pnp2252

set_option autoImplicit false

open DetChain
open Found.Pnp237 (Mem)
open Found.Pnp2228 (sumN cnt PwNe sumN_congr sub_zero_eq)
open Found.Pnp2229 (sumN_add)
open Found.Pnp2239 (tsum)

theorem sumN_zero {β : Type} (g : β -> Nat) : forall l : List β, (forall x, Mem x l -> g x = 0) -> sumN g l = 0
  | [], _ => rfl
  | x :: l, h => by
    show g x + sumN g l = 0
    rw [h x (Or.inl rfl), sumN_zero g l (fun y hy => h y (Or.inr hy))]

theorem sumN_swap {α β : Type} (G : α -> β -> Nat) (l2 : List β) : forall l1 : List α,
    sumN (fun a => sumN (fun b => G a b) l2) l1 = sumN (fun b => sumN (fun a => G a b) l1) l2
  | [] => (sumN_zero _ l2 (fun _ _ => rfl)).symm
  | a :: l1 => by
    show sumN (fun b => G a b) l2 + sumN (fun a => sumN (fun b => G a b) l2) l1 = _
    rw [sumN_swap G l2 l1, <- sumN_add]
    rfl

variable {R : Type} (K : CRing R)

/-- Every element is in the list. -/
def Complete (els : List R) : Prop := forall a : R, Mem a els

/-- Equality test from the zero test. -/
def eqR (deq : R -> Bool) (x y : R) : Bool := deq (K.add x (K.neg y))

theorem eqR_t (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (x y : R) (h : eqR K deq x y = true) : x = y :=
  sub_zero_eq K x y ((hdeq _).1 h)

theorem eqR_refl (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (x : R) : eqR K deq x x = true :=
  (hdeq _).2 (K.add_neg x)

theorem delta_sum (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (F : R -> Nat) (y : R) :
    forall l : List R, Mem y l -> PwNe l -> sumN (fun x => cnt (eqR K deq x y) * F x) l = F y
  | [], h, _ => False.elim h
  | a :: l, hm, hp => by
    show cnt (eqR K deq a y) * F a + sumN (fun x => cnt (eqR K deq x y) * F x) l = F y
    cases hm with
    | inl e =>
      rw [<- e, eqR_refl K deq hdeq y]
      have z : sumN (fun x => cnt (eqR K deq x y) * F x) l = 0 := sumN_zero _ l (fun x hx => by
        cases hq : eqR K deq x y with
        | false => show 0 * F x = 0; exact Nat.zero_mul _
        | true =>
          have e2 := eqR_t K deq hdeq x y hq
          rw [e] at e2
          exact absurd e2.symm (hp.1 x hx))
      rw [z]
      show 1 * F y + 0 = F y
      rw [Nat.add_zero, Nat.one_mul]
    | inr t =>
      have hf : eqR K deq a y = false := by
        cases hq : eqR K deq a y with
        | false => rfl
        | true => exact absurd (eqR_t K deq hdeq a y hq) (hp.1 y t)
      rw [hf, delta_sum deq hdeq F y l t hp.2]
      show 0 * F a + F y = F y
      rw [Nat.zero_mul, Nat.zero_add]

theorem solve_aff (b c ci x h : R) (hc : K.mul ci c = K.one) :
    (x = K.add b (K.mul c h) -> h = K.mul ci (K.add x (K.neg b))) /\
    (h = K.mul ci (K.add x (K.neg b)) -> x = K.add b (K.mul c h)) := by
  apply And.intro
  · intro e
    rw [e]
    have i : K.mul ci (K.add (K.add b (K.mul c h)) (K.neg b)) = K.mul (K.mul ci c) h := by lib_ring
    rw [i, hc]
    show h = K.mul K.one h
    lib_ring
  · intro e
    rw [e]
    have i : K.add b (K.mul c (K.mul ci (K.add x (K.neg b)))) = K.add b (K.mul (K.mul ci c) (K.add x (K.neg b))) := by lib_ring
    rw [i, hc]
    lib_ring

theorem eqR_aff (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (b c ci x h : R) (hc : K.mul ci c = K.one) :
    eqR K deq x (K.add b (K.mul c h)) = eqR K deq h (K.mul ci (K.add x (K.neg b))) := by
  cases h1 : eqR K deq x (K.add b (K.mul c h)) with
  | true =>
    rw [(solve_aff K b c ci x h hc).1 (eqR_t K deq hdeq _ _ h1), eqR_refl K deq hdeq]
  | false =>
    cases h2 : eqR K deq h (K.mul ci (K.add x (K.neg b))) with
    | false => rfl
    | true =>
      have e := (solve_aff K b c ci x h hc).2 (eqR_t K deq hdeq _ _ h2)
      rw [e, eqR_refl K deq hdeq] at h1
      exact Bool.noConfusion h1

/-- An affine change of one variable does not change the sum over a complete list. -/
theorem aff1 (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els)
    (hp : PwNe els) (b c ci : R) (hci : K.mul ci c = K.one) (F : R -> Nat) :
    sumN (fun h => F (K.add b (K.mul c h))) els = sumN F els := by
  rw [sumN_congr _ _ (fun h => (delta_sum K deq hdeq F (K.add b (K.mul c h)) els (hc _) hp).symm) els,
    sumN_swap (fun h x => cnt (eqR K deq x (K.add b (K.mul c h))) * F x) els els]
  apply sumN_congr
  intro x
  rw [sumN_congr _ _ (fun h => by rw [eqR_aff K deq hdeq b c ci x h hci]) els]
  exact delta_sum K deq hdeq (fun _ => F x) _ els (hc _) hp

/-- Coordinatewise affine map b + c h. -/
def affL (c : R) : List R -> List R -> List R
  | _, [] => []
  | [], h :: hs => K.add K.zero (K.mul c h) :: affL c [] hs
  | b :: bs, h :: hs => K.add b (K.mul c h) :: affL c bs hs

theorem tsum_aff (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els)
    (hp : PwNe els) (c ci : R) (hci : K.mul ci c = K.one) :
    forall (m : Nat) (b : List R) (G : List R -> Nat), tsum els m (fun h => G (affL K c b h)) = tsum els m G
  | 0, b, G => by
    show G (affL K c b []) = G []
    cases b <;> rfl
  | m + 1, [], G => by
    show sumN (fun a => tsum els m (fun hs => G (K.add K.zero (K.mul c a) :: affL K c [] hs))) els =
      sumN (fun a => tsum els m (fun xs => G (a :: xs))) els
    rw [sumN_congr _ _ (fun a => tsum_aff deq hdeq els hc hp c ci hci m [] (fun hs => G (K.add K.zero (K.mul c a) :: hs))) els]
    exact aff1 K deq hdeq els hc hp K.zero c ci hci (fun x => tsum els m (fun xs => G (x :: xs)))
  | m + 1, b :: bs, G => by
    show sumN (fun a => tsum els m (fun hs => G (K.add b (K.mul c a) :: affL K c bs hs))) els =
      sumN (fun a => tsum els m (fun xs => G (a :: xs))) els
    rw [sumN_congr _ _ (fun a => tsum_aff deq hdeq els hc hp c ci hci m bs (fun hs => G (K.add b (K.mul c a) :: hs))) els]
    exact aff1 K deq hdeq els hc hp b c ci hci (fun x => tsum els m (fun xs => G (x :: xs)))

end Found.Pnp2252

#print axioms Found.Pnp2252.sumN_zero
#print axioms Found.Pnp2252.sumN_swap
#print axioms Found.Pnp2252.Complete
#print axioms Found.Pnp2252.eqR
#print axioms Found.Pnp2252.eqR_t
#print axioms Found.Pnp2252.eqR_refl
#print axioms Found.Pnp2252.delta_sum
#print axioms Found.Pnp2252.solve_aff
#print axioms Found.Pnp2252.eqR_aff
#print axioms Found.Pnp2252.aff1
#print axioms Found.Pnp2252.affL
#print axioms Found.Pnp2252.tsum_aff
