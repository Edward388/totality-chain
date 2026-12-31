/-
  lib/EsymRec.lean — T46 shared library, cycle 707 (G578): first-element recursion for the elementary symmetric polynomials e_k.

    sel_cons     selL (n+1) (cons b g) = [0 | b] ++ map succ (selL n g)
    prod_app, prod_map   append and shift for prodL
    esym_zero, esym_empty, esym_succ   e₀ = 1, e_{k+1}() = 0, e_{k+1}(d₀, d') = e_{k+1}(d') + d₀ e_k(d')
  Lean 4 core only, no axioms.
-/
import lib.KronCoef

namespace LibEsymRec
open DetChain LibRing LibPrincMinor LibDegSubsets LibTriCoefAll

theorem app_assoc : ∀ (a b c : List Nat), appL (appL a b) c = appL a (appL b c)
  | [], _, _ => rfl
  | x :: a, b, c => by show x :: appL (appL a b) c = x :: appL a (appL b c); rw [app_assoc a b c]

theorem app_nil : ∀ (a : List Nat), appL a [] = a
  | [] => rfl
  | x :: a => by show x :: appL a [] = x :: a; rw [app_nil a]

theorem sel_cons (b : Bool) (g : Nat → Bool) : ∀ n,
    selL (n + 1) (cons b g) = appL (cond b [0] []) (mapL Nat.succ (selL n g))
  | 0 => by cases b <;> rfl
  | n + 1 => by
    show cond (g n) (appL (selL (n + 1) (cons b g)) [n + 1]) (selL (n + 1) (cons b g))
      = appL (cond b [0] []) (mapL Nat.succ (cond (g n) (appL (selL n g) [n]) (selL n g)))
    cases g n with
    | true =>
      show appL (selL (n + 1) (cons b g)) [n + 1] = appL _ (mapL Nat.succ (appL (selL n g) [n]))
      rw [sel_cons b g n, map_app, app_assoc]; rfl
    | false => exact sel_cons b g n

variable {R : Type} (K : CRing R)

theorem prod_app (d : Nat → R) : ∀ (a b : List Nat), prodL K d (appL a b) = K.mul (prodL K d a) (prodL K d b)
  | [], b => by show prodL K d b = K.mul K.one _; lib_ring
  | x :: a, b => by
    show K.mul (d x) (prodL K d (appL a b)) = K.mul (K.mul (d x) (prodL K d a)) (prodL K d b)
    rw [prod_app d a b]; generalize d x = u; generalize prodL K d a = v; generalize prodL K d b = w; lib_ring

theorem prod_map (d : Nat → R) : ∀ l, prodL K d (mapL Nat.succ l) = prodL K (fun i => d (i + 1)) l
  | [] => rfl
  | x :: l => by show K.mul (d (x + 1)) (prodL K d (mapL Nat.succ l)) = K.mul (d (x + 1)) _; rw [prod_map d l]

theorem sel_none : ∀ n, selL n (fun _ => false) = []
  | 0 => rfl
  | n + 1 => sel_none n

theorem esym_zero (n : Nat) (d : Nat → R) : esym K n 0 d = K.one := by
  unfold esym
  rw [SG_zero_deg K n _ (fun f g h => by rw [selL_congr n f g (fun i _ => h i)]), sel_none]; rfl

theorem esym_empty (k : Nat) (d : Nat → R) : esym K 0 (k + 1) d = K.zero := rfl

/-- **e_{k+1}(d₀, d') = e_{k+1}(d') + d₀ e_k(d').** -/
theorem esym_succ (n k : Nat) (d : Nat → R) :
    esym K (n + 1) (k + 1) d = K.add (esym K n (k + 1) (fun i => d (i + 1))) (K.mul (d 0) (esym K n k (fun i => d (i + 1)))) := by
  unfold esym
  show K.add (SG K n (k + 1) (fun g => prodL K d (selL (n + 1) (cons false g)))) (SG K n k (fun g => prodL K d (selL (n + 1) (cons true g)))) = _
  rw [SG_congr K n (k + 1) _ _ (fun g => by rw [sel_cons, prod_app, prod_map]),
    SG_congr K n k _ _ (fun g => by rw [sel_cons, prod_app, prod_map]), ← SG_mul]
  congr 1
  · apply SG_congr; intro g; show K.mul K.one _ = _; lib_ring
  · apply SG_congr; intro g; show K.mul (K.mul (d 0) K.one) _ = _; generalize d 0 = x; lib_ring

end LibEsymRec

#print axioms LibEsymRec.sel_cons
#print axioms LibEsymRec.esym_zero
#print axioms LibEsymRec.esym_succ

#print axioms LibEsymRec.app_assoc
#print axioms LibEsymRec.app_nil
#print axioms LibEsymRec.prod_app
#print axioms LibEsymRec.prod_map
#print axioms LibEsymRec.sel_none
#print axioms LibEsymRec.esym_empty
