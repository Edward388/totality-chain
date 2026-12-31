/-
  ym/NaProd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 25): the comparison of two sums for many links,
  one link after the other, with an absolute error.
    Na f σ e   Σ_B f∘φ ≤ Σ_A f + e  and  Σ_A f ≤ σ Σ_B f∘φ + e
    na_two     two factors: the factors σ multiply, the errors add up
    Pn         every link can be replaced, whatever the values of the others
    na_n       **n links: Pn gives Na with σ^n and the error En, En (n+1) = e + σ K En n, K a bound for the mass of the second sum**
  The conditions on the function are absolute (the same for all values of the other links), because for bad values of the other links the function
  is small but not concentrated.  The error has to be compared with the whole sum at the end.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BumpErr
import ym.LinkInv

namespace NaProd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open CubeMono (I I_cg I_c I_ad I_mo I_nn)
open SumUniq (I_sx)
open PushProd (ww px I_pr)
open SliceGp (Un Cf)
open LinkInv (wn ln)
open MeasLoss (ml)

section
variable {A B : Type} (w : A → Q) (l : List A) (w' : B → Q) (l' : List B) (φ : B → A)

/-- the two sums agree on f up to the factor σ and the error e -/
def Na (σ e : Q) (f : A → Q) : Prop :=
  ratO.le (I ratR w' l' (fun y => f (φ y))) (ratR.add (I ratR w l f) e) ∧ ratO.le (I ratR w l f) (ratR.add (ratR.mul σ (I ratR w' l' (fun y => f (φ y)))) e)

theorem I_k (c : Q) : I ratR w l (fun _ => c) = ratR.mul c (I ratR w l (fun _ => ratR.one)) :=
  (I_cg ratR w l _ _ (fun _ => (by lib_ring : c = ratR.mul c ratR.one))).trans (I_c ratR w l c (fun _ => ratR.one))
end

section
variable {A B A' B' : Type} (w : A → Q) (l : List A) (w' : B → Q) (l' : List B) (φ : B → A) (v : A' → Q) (m : List A') (v' : B' → Q) (m' : List B') (ψ : B' → A')
  (v0 : ∀ z, ratO.le ratR.zero (v z)) (w0' : ∀ z, ratO.le ratR.zero (w' z)) (v1 : I ratR v m (fun _ => ratR.one) = ratR.one)
  (K : Q) (hK : ratO.le (I ratR w' l' (fun _ => ratR.one)) K) (σ e σ' e' : Q) (s1 : ratO.le ratR.one σ) (e0' : ratO.le ratR.zero e')

include v0 w0' v1 hK s1 e0' in
theorem na_two (F : A × A' → Q) (h1 : ∀ y, Na w l w' l' φ σ e (fun x => F (x, y))) (h2 : ∀ x, Na v m v' m' ψ σ' e' (fun y => F (φ x, y))) :
    Na (ww ratR w v) (px m l) (ww ratR w' v') (px m' l') (fun z => (φ z.1, ψ z.2)) (ratR.mul σ σ') (ratR.add e (ratR.mul σ (ratR.mul K e'))) F := by
  unfold Na
  rw [I_pr, I_pr]
  show ratO.le (I ratR w' l' (fun x => I ratR v' m' (fun y => F (φ x, ψ y)))) _ ∧ ratO.le _ (ratR.add (ratR.mul _ (I ratR w' l' (fun x => I ratR v' m' (fun y => F (φ x, ψ y))))) _)
  have a1 := I_mo ratR ratO v m v0 _ _ (fun y => (h1 y).1)
  have a2 := I_mo ratR ratO v m v0 _ _ (fun y => (h1 y).2)
  have b1 := I_mo ratR ratO w' l' w0' _ _ (fun x => (h2 x).1)
  have b2 := I_mo ratR ratO w' l' w0' _ _ (fun x => (h2 x).2)
  rw [I_ad, I_k v m e, v1] at a1
  rw [I_ad, I_k v m e, v1, I_c] at a2
  rw [I_ad, I_k w' l' e'] at b1
  rw [I_ad, I_k w' l' e', I_c] at b2
  rw [← I_sx ratR w l v (fun x y => F (x, y)) m, ← I_sx ratR w' l' v (fun x y => F (φ x, y)) m] at a1 a2
  have k := ml _ _ _ e0' hK
  have s0 := ratO.le_trans _ _ _ LimLe.one_pos.1 s1
  have k0 := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ s1) (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ (I_nn ratR ratO w' l' w0' _ (fun _ => LimLe.one_pos.1)) hK) e0')
  generalize I ratR w' l' (fun _ => ratR.one) = j at b1 b2 k
  generalize I ratR w l (fun x => I ratR v m (fun y => F (x, y))) = t1 at a1 a2 ⊢
  generalize I ratR w' l' (fun x => I ratR v m (fun y => F (φ x, y))) = t2 at a1 a2 b1 b2
  generalize I ratR w' l' (fun x => I ratR v' m' (fun y => F (φ x, ψ y))) = t3 at b1 b2 ⊢
  constructor
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a1) (to_sub ratR ratO _ _ b1)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k) k0)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a2) (ratO.mul_nonneg _ _ s0 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b2) (to_sub ratR ratO _ _ k)))) (by lib_ring)
end

/-! ## n links -/

section
variable {B : Type} (w : Un ratR → Q) (l : List (Un ratR)) (w' : B → Q) (l' : List B) (φ : B → Un ratR)

def Bn (B : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => B × Bn B n
def wB : (n : Nat) → Bn B n → Q
  | 0 => fun _ => ratR.one
  | n + 1 => ww ratR w' (wB n)
def lB : (n : Nat) → List (Bn B n)
  | 0 => [()]
  | n + 1 => px (lB n) l'
def fB : (n : Nat) → Bn B n → Cf ratR n
  | 0 => fun _ => ()
  | n + 1 => fun z => (φ z.1, fB n z.2)

/-- every link can be replaced -/
def Pn (σ e : Q) : (n : Nat) → (Cf ratR n → Q) → Prop
  | 0, _ => True
  | n + 1, F => (∀ y, Na w l w' l' φ σ e (fun x => F (x, y))) ∧ ∀ x, Pn σ e n (fun y => F (x, y))

/-- the error -/
def En (σ K e : Q) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => ratR.add e (ratR.mul σ (ratR.mul K (En σ K e n)))

variable (w0 : ∀ z, ratO.le ratR.zero (w z)) (w1 : I ratR w l (fun _ => ratR.one) = ratR.one) (w0' : ∀ z, ratO.le ratR.zero (w' z))
  (K : Q) (hK : ratO.le (I ratR w' l' (fun _ => ratR.one)) K) (σ e : Q) (s1 : ratO.le ratR.one σ) (e0 : ratO.le ratR.zero e)

theorem un_n : ∀ n, (∀ z, ratO.le ratR.zero (w z)) → I ratR w l (fun _ => ratR.one) = ratR.one → (∀ z, ratO.le ratR.zero (wn w n z)) ∧ I ratR (wn w n) (ln l n) (fun _ => ratR.one) = ratR.one
  | 0, _, _ => ⟨fun _ => LimLe.one_pos.1, by
    show ratR.add (ratR.mul ratR.one ratR.one) ratR.zero = ratR.one
    lib_ring⟩
  | n + 1, a, b => by
    obtain ⟨c, d⟩ := un_n n a b
    refine ⟨fun z => ratO.mul_nonneg _ _ (a z.1) (c z.2), ?_⟩
    show I ratR (ww ratR w (wn w n)) (px (ln l n) l) (fun _ => ratR.one) = ratR.one
    rw [I_pr, d]
    exact b

include w0' hK s1 e0 in
theorem En_nn : ∀ n, ratO.le ratR.zero (En σ K e n)
  | 0 => ratO.le_refl _
  | n + 1 => nn_add ratR ratO _ _ e0 (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ LimLe.one_pos.1 s1)
    (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ (I_nn ratR ratO w' l' w0' _ (fun _ => LimLe.one_pos.1)) hK) (En_nn n)))

include w0 w1 w0' hK s1 e0 in
/-- **n links** -/
theorem na_n : ∀ n (F : Cf ratR n → Q), Pn w l w' l' φ σ e n F → Na (wn w n) (ln l n) (wB w' n) (lB l' n) (fB φ n) (MeasLoss.sp σ n) (En σ K e n) F
  | 0, F, _ => by
    have z : ∀ x : Q, ratO.le x (ratR.add x ratR.zero) := fun x => R2aAbs.leq ratR ratO _ _ (by lib_ring)
    have y : ∀ x : Q, ratO.le x (ratR.add (ratR.mul ratR.one x) ratR.zero) := fun x => R2aAbs.leq ratR ratO _ _ (by lib_ring)
    exact ⟨z _, y _⟩
  | n + 1, F, h => by
    obtain ⟨c, d⟩ := un_n w l n w0 w1
    exact na_two w l w' l' φ (wn w n) (ln l n) (wB w' n) (lB l' n) (fB φ n) c w0' d K hK σ e _ _ s1 (En_nn w' l' w0' K hK σ e s1 e0 n) F h.1
      (fun x => na_n n (fun y => F (φ x, y)) (h.2 (φ x)))
end

end NaProd
#print axioms NaProd.I_k
#print axioms NaProd.na_two
#print axioms NaProd.un_n
#print axioms NaProd.En_nn
#print axioms NaProd.na_n
